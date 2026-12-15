import PiERationalBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Exact certificates for positive combinations of Bernstein basis elements. -/

namespace PiEPositiveKernelMixture

noncomputable def density (x : ℝ) := Real.exp x+4/(1+x^2)
noncomputable def quartic (x : ℝ) := 1+9*x-15*x^2+9*x^3+6*x^4
noncomputable def primitive (x : ℝ) :=
  Real.exp x*(6*x^4-15*x^3+30*x^2-51*x+52)+
    (8*x^3+18*x^2-84*x)+88*Real.arctan x

theorem bernstein (x : ℝ) : quartic x =
    (1-x)^4+13*x*(1-x)^3+18*x^2*(1-x)^2+10*x^3*(1-x)+10*x^4 := by
  unfold quartic
  ring

theorem positive {x : ℝ} (hx : x ∈ Set.Icc 0 1) : 0 < quartic x := by
  rw [bernstein]
  have h₀ := hx.1
  have h₁ := sub_nonneg.mpr hx.2
  rcases eq_or_lt_of_le h₀ with he | hp
  · simp [← he]
  · positivity

theorem primitive_derivative (x : ℝ) : HasDerivAt primitive (quartic x*density x) x := by
  have hid := hasDerivAt_id x
  have hS := (((((hid.pow 4).const_mul 6).sub ((hid.pow 3).const_mul 15)).add
    ((hid.pow 2).const_mul 30)).sub (hid.const_mul 51)).add_const 52
  have hQ := (((hid.pow 3).const_mul 8).add ((hid.pow 2).const_mul 18)).sub (hid.const_mul 84)
  have h := (((Real.hasDerivAt_exp x).mul hS).add hQ).add ((Real.hasDerivAt_arctan x).const_mul 88)
  apply h.congr_deriv
  dsimp [quartic,density]
  field_simp
  ring

theorem integral_form : (∫ x in (0:ℝ)..1, quartic x*density x) =
    22*(Real.pi+Real.exp 1)-110 := by
  have hc : Continuous (fun x => quartic x*density x) := by
    unfold quartic density
    exact (by fun_prop : Continuous _).mul (Real.continuous_exp.add (continuous_const.div (by fun_prop) (fun x => by positivity)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive_derivative x) (hc.intervalIntegrable ..)]
  simp [primitive,Real.arctan_one]
  ring

/-- Positive mixtures of quartic basis functions already achieve a primitive form below one. -/
theorem primitive_below_one : (∫ x in (0:ℝ)..1, quartic x*density x)/22 =
    Real.pi+Real.exp 1-5 ∧ 0 < Real.pi+Real.exp 1-5 ∧ Real.pi+Real.exp 1-5 < 1 := by
  rw [integral_form]
  obtain ⟨hl,hu⟩ := PiERationalBounds.decimal_bounds
  constructor
  · ring
  · constructor <;> linarith

end PiEPositiveKernelMixture
