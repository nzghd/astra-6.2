import PiEPositiveKernelCone

/-! Rational beta masses give two-sided bounds for the actual positive kernel,
including the clearing denominator. -/

namespace PiEKernelRationalMass

open PiEBernsteinMoments PiEBernsteinResidues PiEBernsteinCorrection PiEPositiveKernelMixture

def beta (j h : ℕ) : ℚ := ((j.factorial:ℚ)*h.factorial)/(j+h+1).factorial

noncomputable def betaIntegral (j h : ℕ) := ∫ x in (0:ℝ)..1, x^j*(1-x)^h

theorem beta_step (j h : ℕ) :
    ((j:ℝ)+1)*betaIntegral j (h+1)=((h:ℝ)+1)*betaIntegral (j+1) h := by
  have hh (x : ℝ) : HasDerivAt (fun y : ℝ => y^(j+1)*(1-y)^(h+1))
      (((j:ℝ)+1)*(x^j*(1-x)^(h+1))-((h:ℝ)+1)*(x^(j+1)*(1-x)^h)) x := by
    have hy := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
    apply (((hasDerivAt_id x).pow (j+1)).mul (hy.pow (h+1))).congr_deriv
    push_cast
    dsimp
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun x _ => hh x) (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at he
  simpa [betaIntegral,sub_eq_zero] using he

theorem beta_value (j h : ℕ) : betaIntegral j h=(beta j h:ℝ) := by
  induction h generalizing j with
  | zero =>
    simp [betaIntegral,beta,integral_pow,Nat.factorial_succ]
    field_simp
  | succ h ih =>
    have he := beta_step j h
    rw [ih (j+1)] at he
    have hr : (j:ℝ)+1 ≠ 0 := by positivity
    apply mul_left_cancel₀ hr
    rw [he]
    unfold beta
    push_cast
    rw [show j+1+h+1 = j+(h+1)+1 by omega]
    rw [Nat.factorial_succ j,Nat.factorial_succ h]
    push_cast
    ring

/-- Uniform comparison between the joint integral and ordinary polynomial mass. -/
theorem basis_sandwich (j h : ℕ) :
    3*(beta j h:ℝ) ≤ evaluate (bernsteinForm j h) ∧
      evaluate (bernsteinForm j h) ≤ 7*(beta j h:ℝ) := by
  let f := fun x : ℝ => x^j*(1-x)^h
  have hf : Continuous f := by unfold f; fun_prop
  have hd : Continuous density := Real.continuous_exp.add (continuous_const.div
    (by fun_prop) (fun x => by positivity))
  have hb (q : ℝ) : (∫ x in (0:ℝ)..1, q*f x) = q*(beta j h:ℝ) := by
    rw [intervalIntegral.integral_const_mul,← beta_value]; rfl
  have hh (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) : 3≤density x ∧ density x≤7 := by
    have hp : (0:ℝ)<1+x^2 := by positivity
    have hE : 1 ≤ Real.exp x := Real.one_le_exp hx.1
    have hE' := (Real.exp_le_exp.mpr hx.2).trans Real.exp_one_lt_three.le
    have h₁ : (2:ℝ)≤4/(1+x^2) := by
      apply (le_div_iff₀ hp).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤1+x by linarith [hx.1])]
    have h₂ : 4/(1+x^2)≤4 := by apply (div_le_iff₀ hp).mpr; nlinarith only [sq_nonneg x]
    unfold density
    constructor <;> linarith
  rw [← hb 3,← hb 7,← bernstein_moment]
  constructor
  · apply intervalIntegral.integral_mono_on zero_le_one ((continuous_const.mul hf).intervalIntegrable ..)
      ((hf.mul hd).intervalIntegrable ..)
    intro x hx
    simpa [f,mul_comm] using mul_le_mul_of_nonneg_right (hh x hx).1
      (mul_nonneg (pow_nonneg hx.1 j) (pow_nonneg (sub_nonneg.mpr hx.2) h))
  · apply intervalIntegral.integral_mono_on zero_le_one ((hf.mul hd).intervalIntegrable ..)
      ((continuous_const.mul hf).intervalIntegrable ..)
    intro x hx
    simpa [f,mul_comm] using mul_le_mul_of_nonneg_right (hh x hx).2
      (mul_nonneg (pow_nonneg hx.1 j) (pow_nonneg (sub_nonneg.mpr hx.2) h))

def mass (m n : ℕ) (t : ℚ) : ℚ :=
  (1/4^m)*beta (4*m) (4*m)+t*(beta n 0+beta (n+2) 0)

def mixture (m n : ℕ) (t : ℚ) : Form := seed m+t • repair n

theorem mixture_sandwich (m n : ℕ) (t : ℚ) (ht : 0≤t) :
    3*(mass m n t:ℝ) ≤ evaluate (mixture m n t) ∧
      evaluate (mixture m n t) ≤ 7*(mass m n t:ℝ) := by
  obtain ⟨sl,su⟩ := basis_sandwich (4*m) (4*m)
  obtain ⟨al,au⟩ := basis_sandwich n 0
  obtain ⟨bl,bu⟩ := basis_sandwich (n+2) 0
  simp only [PiEPositiveKernelCone.power_basis] at al au bl bu
  have hp : (0:ℝ)≤1/4^m := by positivity
  have ht' : 0≤(t:ℝ) := by exact_mod_cast ht
  simp only [mass,mixture,seed,repair,map_add,map_smul,Rat.smul_def,Rat.cast_add,Rat.cast_mul,
    Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left sl hp,
      mul_le_mul_of_nonneg_left (add_le_add al bl) ht']
  · nlinarith only [mul_le_mul_of_nonneg_left su hp,
      mul_le_mul_of_nonneg_left (add_le_add au bu) ht']

theorem exact_form (m n : ℕ) (t : ℚ)
    (h : t*repair n 0=(-1:ℚ)^m-seed m 0) :
    mixture m n t = PiEPositiveKernelCone.matching ((-1)^m) (mixture m n t 3) := by
  have he : mixture m n t 0=(-1)^m := by
    change seed m 0+t*repair n 0=_
    rw [h]; ring
  have hr : residue (mixture m n t)=(Rat.castHom ℂ) ((-1:ℚ)^m) := by
    unfold mixture
    rw [map_add,map_smul,show residue (repair n)=0 from paired_residue n,smul_zero,add_zero,
      seed_residue]
    simp
  obtain ⟨ha,hb⟩ := rational_coordinates (mixture m n t) ((-1)^m) hr
  funext i
  fin_cases i <;> simp [PiEPositiveKernelCone.matching,he,ha,hb]

end PiEKernelRationalMass
