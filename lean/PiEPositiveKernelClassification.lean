import PiEPositiveKernelCone

/-! Exact classification of the rational linear forms obtained with nonnegative Bernstein coefficients. -/

namespace PiEPositiveKernelClassification

open PiEBernsteinMoments PiEPositiveKernelMixture PiEPositiveKernelCone

theorem constant_generated {c : ℚ} (hc : 0≤c) : Generated (matching 0 c) := by
  obtain ⟨b,hb,hl,_⟩ := small_at_sign 1 (Or.inl rfl) (by norm_num : (0:ℝ)<1)
  obtain ⟨d,hd,hl',_⟩ := small_at_sign (-1) (Or.inr rfl) (by norm_num : (0:ℝ)<1)
  have hg := Generated.add hb hd
  rw [matching_add,add_neg_cancel] at hg
  rw [target_value] at hl hl'
  norm_num at hl hl'
  have hpos : 0<b+d := by exact_mod_cast (show (0:ℝ)<(b:ℝ)+d by linarith only [hl,hl'])
  have h := Generated.scale (c/(b+d)) (div_nonneg hc hpos.le) hg
  rwa [matching_scale,mul_zero,div_mul_cancel₀ _ hpos.ne'] at h

/-- Every positive rational linear form in π+e is the integral of a nonnegative
rational combination of Bernstein basis polynomials, with exactly those coefficients. -/
theorem all_positive_forms (a b : ℚ) (h : 0 < (a:ℝ)*(Real.pi+Real.exp 1)+b) :
    Generated (matching a b) := by
  by_cases ha : a=0
  · subst a
    simp only [Rat.cast_zero,zero_mul,zero_add] at h
    exact constant_generated (by exact_mod_cast h.le)
  let u : ℚ := if 0<a then 1 else -1
  let t := |a|
  have ht : 0<t := abs_pos.mpr ha
  have hu : u=1 ∨ u=-1 := by unfold u;split <;> simp
  have htu : t*u=a := by
    by_cases hp : 0<a
    · simp [t,u,hp,abs_of_pos hp]
    · simp [t,u,hp,abs_of_nonpos (le_of_not_gt hp)]
  have htR : (0:ℝ)<t := by exact_mod_cast ht
  obtain ⟨c,hg,_,huv⟩ := small_at_sign u hu (div_pos h htR)
  rw [target_value] at huv
  have hx := (lt_div_iff₀ htR).mp huv
  have htu' : (t:ℝ)*(u:ℝ)=a := by exact_mod_cast htu
  have relax : 0≤b-t*c := by
    apply sub_nonneg.mpr
    exact_mod_cast (show (t:ℝ)*c≤(b:ℝ) by
      nlinarith only [hx,congrArg (fun x : ℝ => x*(Real.pi+Real.exp 1)) htu'])
  have hgen := Generated.add (Generated.scale t ht.le hg) (constant_generated relax)
  rw [matching_scale,htu,matching_add,add_zero,add_sub_cancel] at hgen
  exact hgen

noncomputable def realValue (p : Polynomial ℚ) (x : ℝ) :=
  (p.map (Rat.castHom ℝ)).eval x

/-- Every generated vector is realized by an actual rational polynomial on [0,1]. -/
theorem polynomial_integral {v : Form} (hv : Generated v) :
    ∃ p : Polynomial ℚ, (∀ x ∈ Set.Icc (0:ℝ) 1, 0≤realValue p x) ∧
      (∫ x in (0:ℝ)..1, realValue p x*density x)=evaluate v := by
  have hc : Continuous density :=
    Real.continuous_exp.add (continuous_const.div (by fun_prop) (fun x => by positivity))
  have hpoly (p : Polynomial ℚ) : Continuous (realValue p) := (p.map _).continuous
  induction hv with
  | basis j h =>
    refine ⟨Polynomial.X^j*(1-Polynomial.X)^h,?_,?_⟩
    · intro x hx
      simp only [realValue,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one,
        Polynomial.map_X,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X]
      exact mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
    · simpa [realValue] using bernstein_moment j h
  | add hv hw ihv ihw =>
    obtain ⟨p,hp,he⟩ := ihv
    obtain ⟨q,hq,hf⟩ := ihw
    have ha (x : ℝ) : realValue (p+q) x=realValue p x+realValue q x := by simp [realValue]
    refine ⟨p+q,(fun x hx => (ha x).symm ▸ add_nonneg (hp x hx) (hq x hx)),?_⟩
    simp_rw [ha,add_mul]
    rw [intervalIntegral.integral_add (f := fun x => realValue p x*density x)
      (g := fun x => realValue q x*density x) (((hpoly p).mul hc).intervalIntegrable ..)
      (((hpoly q).mul hc).intervalIntegrable ..),he,hf,map_add]
  | scale t ht hv ih =>
    obtain ⟨p,hp,he⟩ := ih
    have hm (x : ℝ) : realValue (Polynomial.C t*p) x=(t:ℝ)*realValue p x := by simp [realValue]
    refine ⟨Polynomial.C t*p,(fun x hx => (hm x).symm ▸ mul_nonneg (Rat.cast_nonneg.mpr ht) (hp x hx)),?_⟩
    simp_rw [hm,mul_assoc]
    rw [intervalIntegral.integral_const_mul,he,map_smul]
    rfl

theorem generated_zero_or_positive {v : Form} (hv : Generated v) : v=0 ∨ 0<evaluate v := by
  induction hv with
  | basis j h => exact Or.inr (basis_bounds j h).1
  | add hv hw ihv ihw =>
    rcases ihv with he | hp
    · subst_vars
      simpa using ihw
    · rcases ihw with he | hq
      · subst_vars
        simpa using Or.inr hp
      · exact Or.inr (by rw [map_add]; exact add_pos hp hq)
  | scale t ht hv ih =>
    rcases eq_or_lt_of_le ht with he | hpos
    · subst t
      exact Or.inl (zero_smul ..)
    · rcases ih with he | hp
      · subst_vars
        exact Or.inl (smul_zero _)
      · exact Or.inr (by rw [map_smul,Rat.smul_def]; exact mul_pos (by exact_mod_cast hpos) hp)

theorem matching_iff (a b : ℚ) : Generated (matching a b) ↔
    (a=0 ∧ b=0) ∨ 0 < (a:ℝ)*(Real.pi+Real.exp 1)+b := by
  constructor
  · intro h
    rcases generated_zero_or_positive h with hz | hp
    · left
      exact ⟨congrFun hz 0,congrFun hz 3⟩
    · exact Or.inr (target_value a b ▸ hp)
  · rintro (⟨rfl,rfl⟩ | hp)
    · exact constant_generated le_rfl
    · exact all_positive_forms a b hp

end PiEPositiveKernelClassification
