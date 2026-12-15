
import PiEKernelSeedSlope
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds

/-! A linearly indexed, explicitly weighted repair of a Bernstein seed. -/
namespace PiEKernelExplicitRepair

open PiEBernsteinMoments PiEBernsteinCorrection PiEBernsteinResidues PiEPositiveKernelCone Finset

def magnitude (n : ℕ) : ℚ := |expForm n 0|

theorem step_lower (n : ℕ) : ((n:ℚ)+1)*magnitude n ≤ 1 + magnitude (n+1) := by
  have he : ((n:ℚ)+1)*expForm n 0 = 1-expForm (n+1) 0 := by rw [exp_coefficient_step];ring
  have ha := abs_sub_le (1:ℚ) 0 (expForm (n+1) 0)
  simp only [sub_zero, abs_one, zero_sub, abs_neg] at ha
  rw [← he,abs_mul,abs_of_pos (by positivity : 0<(n:ℚ)+1)] at ha
  exact ha


theorem growth {n : ℕ} (hn : 4≤n) : 1≤magnitude n ∧ 2*magnitude n≤magnitude (n+1) := by
  have hs (k : ℕ) (hk : 4≤k) (hp : 1≤magnitude k) : 2*magnitude k≤magnitude (k+1) := by
    have hk' : (4:ℚ)≤k := by exact_mod_cast hk
    have hm := mul_le_mul_of_nonneg_right hk' (by linarith only [hp] : 0≤magnitude k)
    linarith only [hm,step_lower k,hp]
  induction n, hn using Nat.le_induction with
  | base =>
    have h : 1≤magnitude 4 := by
      exact (by norm_num : (1:ℚ)≤2).trans (((alternating_growth 2).1).trans (le_abs_self _))
    exact ⟨h,hs 4 le_rfl h⟩
  | succ k hk ih =>
    have h : 1≤magnitude (k+1) := by linarith only [ih.1,ih.2]
    exact ⟨h,hs (k+1) (by omega) h⟩


theorem iterated_growth {n : ℕ} (hn : 4≤n) (k : ℕ) :
    (2:ℚ)^k*magnitude n ≤ magnitude (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.add_succ]
    have hg := (growth (show 4≤n+k by omega)).2
    linarith only [mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℚ)≤2),hg]

theorem fast_growth {n : ℕ} (hn : 4≤n) :
    (n:ℚ)*magnitude n ≤ magnitude (n+1) := by
  linarith only [step_lower n,(growth hn).1]


theorem weighted_growth {r j : ℕ} (hr : 4≤r) (hj : r≤j) (k : ℕ) :
    (r:ℚ)^k * magnitude j ≤ magnitude (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.add_succ]
    have hpos : 0≤magnitude (j+k) := abs_nonneg _
    have hle : (r:ℚ)≤(j+k:ℕ) := by exact_mod_cast (show r≤j+k by omega)
    have hstep := fast_growth (show 4≤j+k by omega)
    linarith only [mul_le_mul_of_nonneg_left ih (show (0:ℚ)≤r by positivity),
      mul_le_mul_of_nonneg_right hle hpos,hstep]


theorem raw_seed_upper {m : ℕ} (hm : 0<m) :
    (4:ℚ)^m * seed m 0 ≤ ((4*m:ℕ)+1:ℚ)*magnitude (8*m) := by
  let n := 4*m
  have hn : 4≤n := by dsimp [n];omega
  have hs (k : ℕ) (hk : k ∈ range (n+1)) :
      ((-1:ℚ)^k * (n.choose k:ℚ)) * powerForm (n+k) 0 ≤ magnitude (8*m) := by
    have hk' : k≤n := by simpa using hk
    have hbez : (n.choose k:ℚ) ≤ (n:ℚ)^(n-k) := by
      exact_mod_cast (show n.choose k ≤ n^(n-k) by rw [← Nat.choose_symm hk']; exact Nat.choose_le_pow ..)
    have hmag := weighted_growth (r := n) (j := n+k) hn (by omega) (n-k)
    rw [show n+k+(n-k)=8*m by dsimp [n] at *;omega] at hmag
    have hu : (-1:ℚ)^k*expForm (n+k) 0 ≤ magnitude (n+k) := by
      simpa [abs_mul,abs_neg_one_pow,magnitude] using (le_abs_self ((-1:ℚ)^k*expForm (n+k) 0))
    simp only [powerForm,Pi.add_apply,arc_coefficient_zero,add_zero]
    linarith only [mul_le_mul_of_nonneg_left hu (show 0≤(n.choose k:ℚ) by positivity),
      mul_le_mul_of_nonneg_right hbez (show 0≤magnitude (n+k) from abs_nonneg _),hmag]
  have hsum := sum_le_sum hs
  have he : (4:ℚ)^m*seed m 0 =
      ∑ k ∈ range (n+1), ((-1:ℚ)^k*(n.choose k:ℚ))*powerForm (n+k) 0 := by
    simp [seed,bernsteinForm,n,Finset.sum_apply]
  rw [he]
  simpa [n] using hsum

theorem repair_upper {m : ℕ} (hm : 0<m) : repair (8*m+1) 0 ≤ -((8*m:ℕ)*magnitude (8*m)) := by
  let n := 8*m+1
  have h₁ : expForm n 0 ≤ 0 := by
    have he := (alternating_growth (4*m)).2
    rw [show 2*(4*m)+1=n by dsimp [n];omega] at he
    exact he.trans (neg_nonpos.mpr (Nat.cast_nonneg _))
  have h₃ : expForm (n+2) 0 ≤ 0 := by
    have he := (alternating_growth (4*m+1)).2
    rw [show 2*(4*m+1)+1=n+2 by dsimp [n];omega] at he
    exact he.trans (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hg : (8*m:ℕ)*magnitude (8*m) ≤ magnitude n := fast_growth (by omega : 4≤8*m)
  change _ ≤ |expForm n 0| at hg
  rw [abs_of_nonpos h₁] at hg
  change repair n 0 ≤ _
  simp only [repair,powerForm,Pi.add_apply,arc_coefficient_zero,add_zero]
  linarith only [hg,h₃]

theorem sign_margin {m : ℕ} (hm : 0<m) : (4:ℚ)^m ≤ magnitude (8*m) := by
  have hg := iterated_growth (n := 6*m) (by omega) (2*m)
  rw [show 6*m+2*m=8*m by omega,pow_mul] at hg
  norm_num at hg
  exact (le_mul_of_one_le_right (by positivity) (growth (show 4≤6*m by omega)).1).trans hg

def weight (m : ℕ) : ℚ := (((-1:ℚ)^m)-seed m 0)/repair (8*m+1) 0

theorem weight_bounds {m : ℕ} (hm : 0<m) : 0<weight m ∧ weight m ≤ 1/(4:ℚ)^m ∧
    weight m * repair (8*m+1) 0 = (-1:ℚ)^m-seed m 0 := by
  have hs := PiEKernelSeedSlope.seed_gt_one hm
  have hδ := PiEKernelSeedSlope.discrepancy_negative hm
  have hg := (growth (show 4≤8*m by omega)).1
  have hr := repair_upper hm
  have hn : repair (8*m+1) 0<0 := by
    have hp' : 0<(8*m:ℕ) := by omega
    have hmul := mul_pos (show (0:ℚ)<(8*m:ℕ) by exact_mod_cast hp') (show 0<magnitude (8*m) by linarith only [hg])
    linarith only [hr,hmul]
  have hraw := raw_seed_upper hm
  have hp : 0<(4:ℚ)^m := by positivity
  have hneg : -(1:ℚ) ≤ (-1:ℚ)^m := by
    simpa only [abs_neg_one_pow] using neg_abs_le ((-1:ℚ)^m)
  have hmargin := sign_margin hm
  have hm' : (2:ℚ)≤4*(m:ℚ) := by
    have hm₁ : (1:ℚ)≤m := by exact_mod_cast (show 1≤m by omega)
    linarith
  have hdom := mul_le_mul_of_nonneg_right hm' (show 0≤magnitude (8*m) from abs_nonneg _)
  have hsign := mul_le_mul_of_nonneg_left hneg hp.le
  unfold weight
  refine ⟨div_pos_of_neg_of_neg hδ hn, (div_le_iff_of_neg hn).mpr ?_, div_mul_cancel₀ _ hn.ne⟩
  rw [div_mul_eq_mul_div,one_mul]
  apply (div_le_iff₀ hp).mpr
  push_cast at hr hraw
  linarith only [hr,hraw,hmargin,hsign,hdom]


end PiEKernelExplicitRepair
