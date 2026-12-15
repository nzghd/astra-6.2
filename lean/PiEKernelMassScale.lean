import PiEKernelCostCriterion
import PiEKernelWeightScale

/-! The unweighted mass at depth 8m+1 and its exact exponential and polynomial scale. -/

namespace PiEKernelMassScale

open PiEKernelCostSamples PiEKernelRationalMass

/-- The beta part is bounded by the maximum of the Bernstein monomial on [0,1]. -/
theorem beta_upper (m : ℕ) : beta (4*m) (4*m) ≤ (1/(4:ℚ)^m)^4 := by
  have h : (beta (4*m) (4*m):ℝ) ≤ (1/(4:ℝ)^m)^4 := by
    rw [← beta_value]
    have hb : (1/(4:ℝ)^m)^4 = ∫ _ in (0:ℝ)..1, (1/4:ℝ)^(4*m) := by
      simp only [intervalIntegral.integral_const,sub_zero,one_smul]
      rw [Nat.mul_comm 4 m,pow_mul]
      simp only [one_div,inv_pow]
    rw [hb]
    apply intervalIntegral.integral_mono_on zero_le_one
      (by apply Continuous.intervalIntegrable; fun_prop) (continuous_const.intervalIntegrable ..)
    intro x hx
    rw [← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
    nlinarith only [sq_nonneg (x-1/2)]
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using h

theorem scaled_beta (m : ℕ) : (m:ℚ)^4 * beta (4*m) (4*m) ≤ 1 := by
  have hm : (m:ℚ)≤4^m := by
    have hn : m≤4^m := by
      induction m with
      | zero => decide
      | succ k ih =>
        rw [pow_succ]
        have hp : 0<4^k := by positivity
        omega
    exact_mod_cast hn
  have hpow := pow_le_pow_left₀ (by positivity : 0≤(m:ℚ)) hm 4
  have he := mul_le_mul_of_nonneg_left (beta_upper m) (show 0≤(m:ℚ)^4 by positivity)
  apply he.trans
  rw [div_pow,one_pow,mul_one_div]
  exact (div_le_one (by positivity)).mpr hpow

theorem repair_mass_factor {m : ℕ} (hm : 0<m) :
    (1:ℚ)/10 ≤ (m:ℚ)*(1/((depth m:ℚ)+1)+1/((depth m:ℚ)+3)) ∧
    (m:ℚ)*(1/((depth m:ℚ)+1)+1/((depth m:ℚ)+3)) ≤ 1/4 := by
  have hp : (1:ℚ)≤m := by exact_mod_cast hm
  unfold depth
  push_cast
  constructor <;> field_simp <;> nlinarith only [hp,sq_nonneg ((m:ℚ)-1)]

def scale (m : ℕ) : ℚ := (4:ℚ)^m*(m:ℚ)^4

/-- After multiplication by 4^m m^4, the ordinary polynomial mass lies between
two positive absolute constants. -/
theorem scaled_mass {m : ℕ} (hm : 0<m) :
    (1:ℚ)/69120 ≤ scale m * PiEKernelCostSamples.mass m ∧
    scale m * PiEKernelCostSamples.mass m ≤ 2 := by
  have hw := PiEKernelWeightScale.weight_scale hm
  change (1:ℚ)/6912 ≤ slope m*(4^m*(m:ℚ)^3) ∧ slope m*(4^m*(m:ℚ)^3)≤1/128 at hw
  have hr := repair_mass_factor hm
  let R : ℚ := (m:ℚ)*(1/((depth m:ℚ)+1)+1/((depth m:ℚ)+3))
  let W : ℚ := slope m*(4^m*(m:ℚ)^3)
  change (1:ℚ)/10 ≤ R ∧ R ≤ 1/4 at hr
  change (1:ℚ)/6912 ≤ W ∧ W≤1/128 at hw
  have he : scale m * PiEKernelCostSamples.mass m =
      (m:ℚ)^4 * beta (4*m) (4*m) + W*R := by
    unfold PiEKernelCostSamples.mass scale W R beta
    rw [show 4*m+4*m+1=8*m+1 by omega]
    field_simp
  rw [he]
  have hb : 0≤(m:ℚ)^4 * beta (4*m) (4*m) := by unfold beta; positivity
  constructor
  · linarith only [hb,mul_le_mul hw.1 hr.1 (by norm_num) (by linarith only [hw.1] : 0≤W)]
  · linarith only [scaled_beta m,mul_le_mul hw.2 hr.2 (by linarith only [hr.1] : 0≤R) (by norm_num)]

end PiEKernelMassScale
