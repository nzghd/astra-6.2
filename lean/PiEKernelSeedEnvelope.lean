import PiEKernelExplicitRepair

/-! A degree-independent envelope for the raw exponential coefficient of the positive seed. -/

namespace PiEKernelSeedEnvelope

open PiEBernsteinMoments PiEBernsteinCorrection PiEBernsteinResidues PiEKernelExplicitRepair Finset

theorem term_bound {n k : ℕ} (hn : 4≤n) (hk : k≤n) :
    ((-1:ℚ)^k*(n.choose k:ℚ))*powerForm (n+k) 0 ≤
      magnitude (n+n)/(n-k).factorial := by
  have hf : (0:ℚ) < (n-k).factorial := by positivity
  have hc : (n.choose k:ℚ) ≤ (n:ℚ)^(n-k)/(n-k).factorial := by
    rw [← Nat.choose_symm hk]
    exact Nat.choose_le_pow_div (n-k) n
  have hg := weighted_growth (r:=n) (j:=n+k) hn (by omega) (n-k)
  rw [show n+k+(n-k)=n+n by omega] at hg
  have ha : (-1:ℚ)^k*expForm (n+k) 0 ≤ magnitude (n+k) := by
    simpa [abs_mul,abs_neg_one_pow,magnitude] using (le_abs_self ((-1:ℚ)^k*expForm (n+k) 0))
  simp only [powerForm, Pi.add_apply, arc_coefficient_zero, add_zero]
  calc
    _ = (n.choose k:ℚ)*((-1:ℚ)^k * expForm (n+k) 0) := by ring
    _ ≤ (n.choose k:ℚ)*magnitude (n+k) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ ≤ ((n:ℚ)^(n-k)/(n-k).factorial)*magnitude (n+k) :=
      mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ = ((n:ℚ)^(n-k)*magnitude (n+k))/(n-k).factorial := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hg hf.le

theorem reciprocal_factorials (n : ℕ) :
    (∑ k ∈ range (n+1), (1:ℚ)/(n-k).factorial) ≤ 3 := by
  have hr := sum_range_reflect (fun k : ℕ => (1:ℚ)/k.factorial) (n+1)
  simp only [Nat.add_sub_cancel] at hr
  rw [hr]
  have h := (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1) (n+1)).trans Real.exp_one_lt_three.le
  simp only [one_pow] at h
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact h


theorem raw_seed_upper_three {m : ℕ} (hm : 0<m) :
    (4:ℚ)^m * seed m 0 ≤ 3 * magnitude (8*m) := by
  let n := 4*m
  have hn : 4≤n := by dsimp [n]; omega
  have he : (4:ℚ)^m*seed m 0 =
      ∑ k ∈ range (n+1), ((-1:ℚ)^k*(n.choose k:ℚ))*powerForm (n+k) 0 := by
    simp [seed, bernsteinForm, n, Finset.sum_apply]
  rw [he]
  have hm' : n+n=8*m := by dsimp [n]; omega
  calc
    _ ≤ ∑ k ∈ range (n+1), magnitude (n+n)/(n-k).factorial := by
      apply sum_le_sum
      intro k hk
      exact term_bound hn (by simpa using hk)
    _ = (∑ k ∈ range (n+1), (1:ℚ)/(n-k).factorial)*magnitude (8*m) := by
      rw [sum_mul,hm']
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (reciprocal_factorials n) (abs_nonneg _)

/-- The last summand alone already contributes the terminal coefficient. -/
theorem raw_seed_lower {m : ℕ} (_hm : 0<m) :
    magnitude (8*m) ≤ (4:ℚ)^m * seed m 0 := by
  let n := 4*m
  let term (k : ℕ) : ℚ := ((-1:ℚ)^k*(n.choose k:ℚ))*powerForm (n+k) 0
  have he : (4:ℚ)^m*seed m 0 = ∑ k ∈ range (n+1), term k := by
    simp [seed, bernsteinForm, n, term, Finset.sum_apply]
  rw [he]
  have hpos (k : ℕ) : 0 ≤ term k := by
    have hs := PiEKernelSeedSlope.signed_term_lower m k
    have hh : 0 ≤ (-1:ℚ)^k*powerForm (n+k) 0 :=
      (by positivity : 0 ≤ 2*(m:ℚ)).trans hs
    dsimp [term]
    rw [mul_right_comm]
    exact mul_nonneg hh (by positivity)
  have hmag : 0 ≤ expForm (8*m) 0 := by
    have hg := (alternating_growth (4*m)).1
    rw [show 2*(4*m)=8*m by omega] at hg
    exact (Nat.cast_nonneg _).trans hg
  have hend : term n = magnitude (8*m) := by
    have hn : n+n=8*m := by dsimp [n]; omega
    simp only [term, hn, Nat.choose_self, Nat.cast_one, mul_one, powerForm,
      Pi.add_apply, arc_coefficient_zero, add_zero, magnitude, abs_of_nonneg hmag]
    dsimp [n]
    rw [pow_mul]
    norm_num
  rw [← hend]
  exact single_le_sum (fun k _ => hpos k) (by simp)

end PiEKernelSeedEnvelope

