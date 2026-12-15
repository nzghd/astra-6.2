import PiEBernsteinResidues
import PiEBernsteinCorrection

/-! Which rational linear forms in π+e arise from positive Bernstein mixtures? -/

namespace PiEPositiveKernelCone

open PiEBernsteinMoments PiEBernsteinResidues PiEBernsteinCorrection PiEPositiveKernelMixture

/-- Finite nonnegative rational combinations of Bernstein basis polynomials,
represented by their four exact integral coefficients. -/
inductive Generated : Form → Prop
  | basis (j h : ℕ) : Generated (bernsteinForm j h)
  | add {v w : Form} : Generated v → Generated w → Generated (v+w)
  | scale {v : Form} (t : ℚ) : 0≤t → Generated v → Generated (t • v)

def matching (a b : ℚ) : Form := ![a,a,0,b]

theorem target_value (a b : ℚ) : evaluate (matching a b) = (a:ℝ)*(Real.pi+Real.exp 1)+b := by
  simp [matching,evaluate]
  ring

theorem basis_bounds (j h : ℕ) : 0 < evaluate (bernsteinForm j h) ∧ evaluate (bernsteinForm j h) ≤ 7 := by
  rw [← bernstein_moment]
  have hc : Continuous density :=
    Real.continuous_exp.add (continuous_const.div (by fun_prop) (fun x => by positivity))
  have hc' : Continuous (fun x : ℝ => (x^j*(1-x)^h)*density x) := by fun_prop
  constructor
  · apply intervalIntegral.intervalIntegral_pos_of_pos_on (hc'.intervalIntegrable ..) _ zero_lt_one
    intro x hx
    exact mul_pos (mul_pos (pow_pos hx.1 _) (pow_pos (sub_pos.mpr hx.2) _))
      (by unfold density; positivity)
  · calc
      _ ≤ ∫ _ in (0:ℝ)..1, (7:ℝ) := by
        apply intervalIntegral.integral_mono_on zero_le_one (hc'.intervalIntegrable ..)
          (continuous_const.intervalIntegrable ..)
        intro x hx
        have hp : x^j≤1 := pow_le_one₀ hx.1 hx.2
        have hq : (1-x)^h≤1 := pow_le_one₀ (sub_nonneg.mpr hx.2) (by linarith only [hx.1])
        have hf : x^j*(1-x)^h≤1 := mul_le_one₀ hp (pow_nonneg (sub_nonneg.mpr hx.2) _) hq
        have hd : density x ≤ 7 := by
          unfold density
          have he := (Real.exp_le_exp.mpr hx.2).trans Real.exp_one_lt_three.le
          have ha : 4/(1+x^2) ≤ 4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg x])
          linarith only [he,ha]
        exact (mul_le_of_le_one_left (by unfold density; positivity) hf).trans hd
      _ = _ := by norm_num

theorem power_basis (n : ℕ) : bernsteinForm n 0=powerForm n := by simp [bernsteinForm]

theorem repair_integral (n : ℕ) : Generated (repair n) ∧ 0 < evaluate (repair n) ∧ evaluate (repair n) ≤ 14 := by
  unfold repair
  rw [← power_basis n,← power_basis (n+2),map_add]
  exact ⟨.add (.basis _ _) (.basis _ _),add_pos (basis_bounds ..).1 (basis_bounds ..).1,
    by linarith only [(basis_bounds n 0).2,(basis_bounds (n+2) 0).2]⟩

/-- A positive matching form of each prescribed alternating sign has a geometrically small value.
The rational constant carries the outstanding denominator. -/
theorem small_matching (m : ℕ) :
    ∃ b : ℚ, Generated (matching ((-1)^m) b) ∧
      0 < evaluate (matching ((-1)^m) b) ∧ evaluate (matching ((-1)^m) b) ≤ 21*(1/4:ℝ)^m := by
  let a := (-1:ℚ)^m
  let ε := (1:ℚ)/4^m
  have hε : 0<ε := by dsimp [ε]; positivity
  obtain ⟨N,t,ht,htε,hmatch⟩ := choose_correction (a-seed m 0) hε
  let v := seed m+t • repair N
  have h₀ : v 0=a := by change seed m 0+t*repair N 0=a; linarith only [hmatch]
  have hr : residue v=(a:ℂ) := by
    change residue (seed m+t • repair N)=_
    rw [map_add,map_smul,show residue (repair N)=0 from paired_residue N,smul_zero,add_zero,seed_residue]
    simp [a]
  obtain ⟨h₁,h₂⟩ := rational_coordinates v a hr
  have hv : matching a (v 3)=v := by
    funext i
    fin_cases i <;> simp [matching,h₀,h₁,h₂]
  refine ⟨v 3,?_⟩
  change Generated (matching a (v 3)) ∧ _
  rw [hv]
  obtain ⟨hgen,hp,hu⟩ := repair_integral N
  have hseed := basis_bounds (4*m) (4*m)
  have hs : Generated (seed m) := .scale ε hε.le (.basis _ _)
  refine ⟨.add hs (.scale t ht hgen),?_⟩
  have hεr : (ε:ℝ)=(1/4:ℝ)^m := by simp [ε,one_div]
  have htr : (t:ℝ)≤(ε:ℝ) := by exact_mod_cast htε
  have htr₀ : 0≤(t:ℝ) := by exact_mod_cast ht
  have hεp : (0:ℝ)<ε := by exact_mod_cast hε
  change 0 < evaluate (ε • bernsteinForm (4*m) (4*m)+t • repair N) ∧ _
  simp only [v,seed,map_add,map_smul,Rat.smul_def]
  change 0 < (ε:ℝ)*evaluate (bernsteinForm (4*m) (4*m))+(t:ℝ)*evaluate (repair N) ∧
    (ε:ℝ)*evaluate (bernsteinForm (4*m) (4*m))+(t:ℝ)*evaluate (repair N) ≤ _
  constructor
  · exact add_pos_of_pos_of_nonneg (mul_pos hεp hseed.1) (mul_nonneg htr₀ hp.le)
  · rw [← hεr]
    nlinarith only [mul_le_mul_of_nonneg_left hseed.2 hεp.le,mul_le_mul htr hu hp.le hεp.le]

theorem small_at_sign (a : ℚ) (ha : a=1 ∨ a=-1) {ε : ℝ} (hε : 0<ε) :
    ∃ b : ℚ, Generated (matching a b) ∧ 0<evaluate (matching a b) ∧ evaluate (matching a b)<ε := by
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/4)
    (by norm_num : (1/4:ℝ)<1)).const_mul 21
  rw [mul_zero] at hp
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hp).2 ε hε)
  obtain ⟨m,hm,he⟩ : ∃ m : ℕ, N≤m ∧ (-1:ℚ)^m=a := by
    rcases ha with rfl | rfl
    · exact ⟨2*N,by omega,by rw [pow_mul];norm_num⟩
    · exact ⟨2*N+1,by omega,by rw [pow_succ,pow_mul];norm_num⟩
  obtain ⟨b,hg,hl,hu⟩ := small_matching m
  rw [he] at hg hl hu
  exact ⟨b,hg,hl,hu.trans_lt (hN m hm)⟩

theorem matching_add (a b c d : ℚ) :
    matching a b+matching c d=matching (a+c) (b+d) := by
  funext i
  fin_cases i <;> simp [matching]

theorem matching_scale (a b t : ℚ) : t • matching a b=matching (t*a) (t*b) := by
  funext i
  fin_cases i <;> simp [matching]

end PiEPositiveKernelCone
