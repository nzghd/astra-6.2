import PiEQuarticWitness
import PiEQuarticLattice

/-! The minimum over all interval-nonnegative matched rational quartics. -/

namespace PiEQuarticMinimum

open PiEQuarticWitness PiEQuarticLattice

noncomputable abbrev target := Real.pi+Real.exp 1

/-- Scaling precedes the integrality requirement. Hence the bounds apply after
clearing denominators and removing any common factor. -/
def Attainable (a b : ℤ) : Prop :=
  (a ≠ 0 ∨ b ≠ 0) ∧ ∃ (u v w : ℚ) (t : ℝ), 0<t ∧
    (∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ poly u v w x) ∧
    t*coeffA u v w=a ∧ t*coeffB u v w=b

theorem unique_lower_bound {a b : ℤ} (h : Attainable a b) :
    6-target ≤ (a:ℝ)*target+b ∧
      (6-target=(a:ℝ)*target+b ↔ (a,b)=(-1,6)) := by
  obtain ⟨hn,u,v,w,t,ht,hp,ha,hb⟩ := h
  have he := evaluations (u:ℝ) v w
  change 45*poly u v w 1+464*poly u v w (1/2)=614*coeffA u v w+105*coeffB u v w ∧
    116*poly u v w 0+61*poly u v w 1=3*(71*coeffA u v w+12*coeffB u v w) at he
  have hp₀ := hp 0 (by constructor <;> norm_num)
  have hp₁ := hp 1 (by constructor <;> norm_num)
  have hp₂ := hp (1/2) (by constructor <;> norm_num)
  have hu : 0 ≤ 614*coeffA u v w+105*coeffB u v w := by linarith only [he.1,hp₁,hp₂]
  have hv : 0 ≤ 71*coeffA u v w+12*coeffB u v w := by linarith only [he.2,hp₀,hp₁]
  have h₁ : (0:ℤ)≤614*a+105*b := by
    exact_mod_cast (show (0:ℝ)≤614*(a:ℝ)+105*(b:ℝ) by
      rw [← ha,← hb]; nlinarith only [mul_nonneg ht.le hu])
  have h₂ : (0:ℤ)≤71*a+12*b := by
    exact_mod_cast (show (0:ℝ)≤71*(a:ℝ)+12*(b:ℝ) by
      rw [← ha,← hb]; nlinarith only [mul_nonneg ht.le hv])
  by_cases hmin : (a,b)=(-1,6)
  · have ha' : a = -1 := congrArg Prod.fst hmin
    have hb' : b = 6 := congrArg Prod.snd hmin
    subst a; subst b
    simp [sub_eq_add_neg, add_comm]
  · have hs := strict_of_other a b h₁ h₂ hn hmin
    exact ⟨hs.le,⟨fun he => (hs.ne he).elim,fun he => (hmin he).elim⟩⟩

/-- The sharp lower bound is attained by a rational quartic whose two output
coefficients have greatest common divisor 116 before normalization. -/
theorem minimum : IsLeast {y : ℝ | ∃ a b : ℤ, Attainable a b ∧
    y=(a:ℝ)*target+b} (6-target) := by
  constructor
  · refine ⟨-1,6,?_,by push_cast; ring⟩
    refine ⟨Or.inl (by decide),3,-31,-30,1/116,by norm_num,?_,?_,?_⟩
    · intro x hx
      simpa using witness_nonneg hx
    · norm_num [coeffA]
    · norm_num [coeffB]
  · rintro y ⟨a,b,h,rfl⟩
    exact (unique_lower_bound h).1

/-- Polynomial input with the two original moment cancellation equations. Scaling
is imposed on the formal coefficients, independently of any arithmetic relations
among the constants in their real evaluations. -/
theorem of_polynomial (p : Polynomial ℚ) (hdeg : p.natDegree ≤ 4)
    (hc : Matches (fun i : Fin 5 => p.coeff i.val))
    (hp : ∀ x ∈ Set.Icc (0:ℝ) 1, 0≤p.eval₂ (Rat.castHom ℝ) x)
    (t : ℝ) (ht : 0<t) (a b : ℤ) (hn : a≠0 ∨ b≠0)
    (ha : t*((coordinates (fun i : Fin 5 => p.coeff i.val) 0:ℚ):ℝ)=a)
    (hb : t*((coordinates (fun i : Fin 5 => p.coeff i.val) 3:ℚ):ℝ)=b) :
    6-target ≤ (a:ℝ)*target+b ∧
      (6-target=(a:ℝ)*target+b ↔ (a,b)=(-1,6)) := by
  apply unique_lower_bound
  refine ⟨hn,p.coeff 0,p.coeff 1,p.coeff 4,t,ht,?_,?_,?_⟩
  · intro x hx
    rw [← parameterization p hdeg hc x]
    exact hp x hx
  · rw [(coordinates_matching _ hc).1] at ha
    simpa [coeffA] using ha
  · rw [(coordinates_matching _ hc).2] at hb
    simpa [coeffB] using hb

theorem primitive_minimum : IsLeast {y : ℝ | ∃ a b : ℤ, a.natAbs.Coprime b.natAbs ∧
    Attainable a b ∧ y=(a:ℝ)*target+b} (6-target) := by
  constructor
  · obtain ⟨a,b,h,he⟩ := minimum.1
    obtain hpair := (unique_lower_bound h).2.mp he
    have ha : a = -1 := congrArg Prod.fst hpair
    have hb : b = 6 := congrArg Prod.snd hpair
    exact ⟨a,b,by rw [ha,hb]; decide,h,he⟩
  · rintro y ⟨a,b,_,h,rfl⟩
    exact (unique_lower_bound h).1

end PiEQuarticMinimum
