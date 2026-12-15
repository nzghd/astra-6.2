import PiEKernelRationalMass
import PiEKernelExplicitRepair
import PiEKernelCostSamples

/-! A rational, independently computable cost for one explicit sequence of primitive forms. -/

namespace PiEKernelCostCriterion

open PiEBernsteinMoments PiEBernsteinCorrection PiEBernsteinResidues PiEKernelCostSamples

noncomputable abbrev target := Real.pi+Real.exp 1
noncomputable def integral (m : ℕ) :=
  evaluate (PiEKernelRationalMass.mixture m (depth m) (slope m))

theorem rational_mass (m : ℕ) :
    mass m = PiEKernelRationalMass.mass m (depth m) (slope m) := by
  have hzero (n : ℕ) : PiEKernelRationalMass.beta n 0=1/((n:ℚ)+1) := by
    simp [PiEKernelRationalMass.beta,Nat.factorial_succ]
    field_simp
  unfold mass PiEKernelRationalMass.mass
  rw [hzero,hzero]
  unfold PiEKernelRationalMass.beta
  rw [show 4*m+4*m+1=8*m+1 by omega]
  push_cast
  ring

/-- The rational cost captures the cleared integral up to absolute factors 3 and 7. -/
theorem comparison {m : ℕ} (hm : 0<m) :
    3*(cost m:ℝ) ≤ (denominator m:ℝ)*integral m ∧
      (denominator m:ℝ)*integral m ≤ 7*(cost m:ℝ) := by
  have hw := PiEKernelExplicitRepair.weight_bounds hm
  have ht : 0≤slope m := hw.1.le
  obtain ⟨hl,hu⟩ := PiEKernelRationalMass.mixture_sandwich m (depth m) (slope m) ht
  rw [← rational_mass] at hl hu
  have hd : 0≤(denominator m:ℝ) := by positivity
  simp only [cost,Rat.cast_mul,Rat.cast_natCast,integral]
  constructor
  · linarith only [show (denominator m:ℝ)*(3*(mass m:ℝ)) ≤ _ from mul_le_mul_of_nonneg_left hl hd,
      show (denominator m:ℝ)*(3*(mass m:ℝ))=3*((denominator m:ℝ)*mass m) by ring]
  · linarith only [show _ ≤ (denominator m:ℝ)*(7*(mass m:ℝ)) from mul_le_mul_of_nonneg_left hu hd,
      show (denominator m:ℝ)*(7*(mass m:ℝ))=7*((denominator m:ℝ)*mass m) by ring]

/-- Exact finite obstruction for the explicit, independently chosen sequence. -/
theorem first_ten_large (j : Fin 10) :
    300000 < (denominator (j.val+1):ℝ)*integral (j.val+1) := by
  have h : (100000:ℝ)<(cost (j.val+1):ℝ) := by exact_mod_cast first_ten j
  linarith only [h,(comparison (m := j.val+1) (by omega)).1]

theorem primitive_identity {m : ℕ} (hm : 0<m) :
    0<(denominator m:ℝ)*integral m ∧ (denominator m:ℝ)*integral m =
      (((-1:ℤ)^m*(denominator m:ℤ):ℤ):ℝ)*target+((constantTerm m).num:ℝ) := by
  have hw := PiEKernelExplicitRepair.weight_bounds hm
  have hmatch : slope m*repair (depth m) 0=(-1:ℚ)^m-seed m 0 := hw.2.2
  have he := congrArg evaluate (PiEKernelRationalMass.exact_form m (depth m) (slope m) hmatch)
  rw [PiEPositiveKernelCone.target_value] at he
  change integral m = _ + (constantTerm m:ℝ) at he
  have hb : (0:ℚ)<mass m := by
    have hs : 0<slope m := hw.1
    unfold mass
    positivity
  have hcost : (0:ℝ)<(cost m:ℝ) := by
    exact_mod_cast (show (0:ℚ)<cost m by
      unfold cost denominator
      exact mul_pos (by exact_mod_cast (constantTerm m).den_pos) hb)
  refine ⟨(by linarith only [(comparison hm).1,hcost]),?_⟩
  have hd : (denominator m:ℝ)≠0 := by exact_mod_cast (constantTerm m).den_nz
  have hq : (constantTerm m:ℝ) = ((constantTerm m).num:ℝ)/(denominator m:ℝ) :=
    Rat.cast_def _
  rw [he,hq]
  push_cast
  unfold target
  field_simp

/-- Arbitrarily small genuinely rational costs would prove the irrationality
of the target. The coefficients and the test use no digits of the target. -/
theorem irrational_of_small_cost
    (h : ∀ ε : ℚ, 0<ε → ∃ m : ℕ, 0<m ∧ cost m<ε) :
    Irrational target := by
  rintro ⟨r,hr⟩
  obtain ⟨m,hm,hsmall⟩ := h (1/(7*(r.den:ℚ))) (by positivity)
  obtain ⟨hpos,he⟩ := primitive_identity hm
  have hden : 0<(r.den:ℝ) := by exact_mod_cast r.den_pos
  let z : ℤ := ((-1:ℤ)^m*(denominator m:ℤ))*r.num+(constantTerm m).num*(r.den:ℤ)
  have hz : (z:ℝ) = ((denominator m:ℝ)*integral m)*(r.den:ℝ) := by
    rw [he,← hr,Rat.cast_def r]
    dsimp only [z]
    push_cast
    field_simp
  have h₁ : 0<z := by exact_mod_cast (show (0:ℝ)<z by rw [hz]; exact mul_pos hpos hden)
  have h₂ : (cost m:ℝ)<1/(7*(r.den:ℝ)) := by
    have hh := (Rat.cast_lt (K := ℝ)).mpr hsmall
    simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_one,Rat.cast_natCast,Rat.cast_ofNat] using hh
  have hlo := (lt_div_iff₀ (by positivity : 0<7*(r.den:ℝ))).mp h₂
  have hup := mul_le_mul_of_nonneg_right (comparison hm).2 hden.le
  have h₃ : z<1 := by exact_mod_cast (show (z:ℝ)<1 by rw [hz]; nlinarith only [hlo,hup])
  omega

end PiEKernelCostCriterion
