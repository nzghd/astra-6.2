import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PiERationalBounds

/-- Strict bounds from the 20-decimal certifications for π and exp(1). -/
theorem decimal_bounds :
    5.85987448204883847380 < Real.pi + Real.exp 1 ∧
    Real.pi + Real.exp 1 < 5.85987448204883847384 := by
  obtain ⟨eUpper, eLower⟩ := abs_sub_le_iff.mp Real.exp_one_near_20
  constructor
  · linarith only [Real.pi_gt_d20, eLower]
  · linarith only [Real.pi_lt_d20, eUpper]

/-- These fractions are Farey neighbors: their cross products differ by one. -/
theorem farey_bounds :
    (16687677659 : ℝ) / 2847787561 < Real.pi + Real.exp 1 ∧
    Real.pi + Real.exp 1 < (4617039282 : ℝ) / 787907539 := by
  exact ⟨lt_trans (by norm_num) decimal_bounds.1,
    lt_trans decimal_bounds.2 (by norm_num)⟩

/-- Every positive denominator in a rational representation of π + exp(1)
is at least 3635695100, even when the fraction has not been reduced. -/
theorem denominator_lower_bound (p : ℤ) (q : ℕ) (hq : 0 < q)
    (h : Real.pi + Real.exp 1 = (p : ℝ) / q) : 3635695100 ≤ q := by
  obtain ⟨lo, hi⟩ := farey_bounds
  rw [h] at lo hi
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have lo' := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2847787561) hq').mp lo
  have hi' := (div_lt_div_iff₀ hq' (by norm_num : (0 : ℝ) < 787907539)).mp hi
  have a : (16687677659 : ℤ) * q < p * 2847787561 := by exact_mod_cast lo'
  have b : p * 787907539 < (4617039282 : ℤ) * q := by exact_mod_cast hi'
  have left_gap : 1 ≤ p * 2847787561 - 16687677659 * (q : ℤ) := by omega
  have right_gap : 1 ≤ 4617039282 * (q : ℤ) - p * 787907539 := by omega
  -- 787907539 times the left gap plus 2847787561 times the right gap equals q.
  have bound : (3635695100 : ℤ) ≤ q := by linarith only [left_gap, right_gap]
  exact_mod_cast bound

/-- The decimal interval itself still admits a fraction of denominator 3635695100. -/
theorem witness_in_decimal_interval :
    (5.85987448204883847380 : ℝ) < 21304716941 / 3635695100 ∧
    (21304716941 : ℝ) / 3635695100 < 5.85987448204883847384 := by
  constructor <;> norm_num

end PiERationalBounds
