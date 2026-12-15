import PiEPositiveKernelCone
import Mathlib.Data.Nat.Choose.Sum

/-! A signed Bernstein expansion rules out zero discrepancy for every positive seed index. -/

namespace PiEKernelSeedSlope

open PiEBernsteinCorrection PiEBernsteinResidues PiEBernsteinMoments Finset

theorem signed_term_lower (m k : ℕ) :
    2*(m:ℚ) ≤ (-1:ℚ)^k * powerForm (4*m+k) 0 := by
  simp only [powerForm, Pi.add_apply, arc_coefficient_zero, add_zero]
  obtain ⟨r, rfl | rfl⟩ : ∃ r : ℕ, k = 2*r ∨ k = 2*r+1 := by
    refine ⟨k/2, ?_⟩
    omega
  · rw [show 4*m+2*r=2*(2*m+r) by omega, pow_mul]
    norm_num
    have h := (alternating_growth (2*m+r)).1
    push_cast at h
    linarith only [h, Nat.cast_nonneg (α:=ℚ) r]
  · rw [show 4*m+(2*r+1)=2*(2*m+r)+1 by omega, pow_succ, pow_mul]
    norm_num
    have h := (alternating_growth (2*m+r)).2
    push_cast at h
    linarith only [h, Nat.cast_nonneg (α:=ℚ) r]

/-- The exponential coordinate of the seed grows at least as 2m·4^m. -/
theorem seed_lower (m : ℕ) : 2*(m:ℚ)*4^m ≤ seed m 0 := by
  let R := range (4*m+1)
  have hc : (∑ k ∈ R, ((4*m).choose k:ℚ)) = (2:ℚ)^(4*m) := by
    dsimp [R]
    exact_mod_cast Nat.sum_range_choose (4*m)
  have hs : (2*(m:ℚ))*(2:ℚ)^(4*m) ≤ bernsteinForm (4*m) (4*m) 0 := by
    rw [←hc, mul_sum]
    unfold bernsteinForm
    simp only [sum_apply, Pi.smul_apply, smul_eq_mul]
    apply sum_le_sum
    intro k _
    have hh := mul_le_mul_of_nonneg_right (signed_term_lower m k)
      (Nat.cast_nonneg (α:=ℚ) ((4*m).choose k))
    linarith only [show ((-1:ℚ)^k * powerForm (4*m+k) 0) * ((4*m).choose k:ℚ) =
      ((-1:ℚ)^k * ((4*m).choose k:ℚ))* powerForm (4*m+k) 0 by ring, hh]
  change _ ≤ ((1:ℚ)/4^m)*bernsteinForm (4*m) (4*m) 0
  calc
    _ = ((1:ℚ)/4^m)*(2*(m:ℚ)*2^(4*m)) := by
      rw [pow_mul, show (2:ℚ)^4=4*4 by norm_num, mul_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem seed_gt_one {m : ℕ} (hm : 0<m) : 1 < seed m 0 := by
  have h := seed_lower m
  have hm' : (1:ℚ) ≤ m := by exact_mod_cast hm
  have hp : (1:ℚ) ≤ 4^m := one_le_pow₀ (by norm_num)
  nlinarith only [h, hm', mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℚ) m)]

theorem discrepancy_negative {m : ℕ} (hm : 0<m) : (-1:ℚ)^m-seed m 0 < 0 := by
  have hs : (-1:ℚ)^m ≤ 1 := (abs_le.mp (by simp : |(-1:ℚ)^m| ≤ 1)).2
  exact sub_neg.mpr (hs.trans_lt (seed_gt_one hm))

end PiEKernelSeedSlope

