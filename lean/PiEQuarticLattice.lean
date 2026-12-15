import PiERationalBounds
import Mathlib.Tactic

/-! Lattice bounds from the two positive evaluation formulas for quartics. -/

namespace PiEQuarticLattice

/-- Every admissible nonzero integer pair except the minimizer lies strictly above it. -/
theorem strict_of_other (a b : ℤ) (h₁ : 0 ≤ 614*a+105*b) (h₂ : 0 ≤ 71*a+12*b)
    (hn : a ≠ 0 ∨ b ≠ 0) (hne : (a,b) ≠ (-1,6)) :
    6-(Real.pi+Real.exp 1) < (a:ℝ)*(Real.pi+Real.exp 1)+b := by
  let k : ℤ := 6*a+b
  let t : ℝ := 6-(Real.pi+Real.exp 1)
  have ht : 0 < t := by dsimp [t]; linarith only [PiERationalBounds.decimal_bounds.2]
  have hl : 1 < 11*t := by dsimp [t]; linarith only [PiERationalBounds.decimal_bounds.2]
  have hu : 7*t < 1 := by dsimp [t]; linarith only [PiERationalBounds.decimal_bounds.1]
  have he : (a:ℝ)*(Real.pi+Real.exp 1)+b = (k:ℝ)-(a:ℝ)*t := by
    dsimp [k,t]; push_cast; ring
  rw [he]
  change t < (k:ℝ)-(a:ℝ)*t
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have ha : a+1 ≤ 11*k := by dsimp [k] at *; omega
    have h : (a:ℝ)+1 ≤ 11*(k:ℝ) := by exact_mod_cast ha
    have hkr : (k:ℝ)<0 := by exact_mod_cast hk
    nlinarith only [mul_le_mul_of_nonneg_right h ht.le, mul_neg_of_neg_of_pos hkr (sub_pos.mpr hl)]
  · have ha : a ≤ -2 := by
      by_contra! hh
      have ht' : a = -1 ∧ b = 6 := by dsimp [k] at hk; omega
      exact hne (Prod.ext ht'.1 ht'.2)
    have h : (a:ℝ) ≤ -2 := by exact_mod_cast ha
    rw [hk, Int.cast_zero]
    nlinarith only [mul_le_mul_of_nonneg_right h ht.le, ht]
  · have ha : a+1 ≤ 7*k := by dsimp [k] at *; omega
    have h : (a:ℝ)+1 ≤ 7*(k:ℝ) := by exact_mod_cast ha
    have hkr : 0<(k:ℝ) := by exact_mod_cast hk
    nlinarith only [mul_le_mul_of_nonneg_right h ht.le, mul_pos hkr (sub_pos.mpr hu)]

/-- Evaluation at 0, 1/2 and 1 gives two supporting inequalities for the image. -/
theorem evaluations (u v w : ℝ) :
    let P := fun x : ℝ => u+v*(x+x^2+x^3)+w*(x^4-4*x^2)
    let A := u-v+5*w
    let B := -u+11*v-104*w/3
    45*P 1+464*P (1/2)=614*A+105*B ∧
      116*P 0+61*P 1=3*(71*A+12*B) := by
  dsimp
  constructor <;> ring

end PiEQuarticLattice
