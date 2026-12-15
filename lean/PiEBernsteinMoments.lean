import PiEPositiveKernelMixture

/-! A four-coordinate rational calculation of every positive Bernstein kernel integral. -/

namespace PiEBernsteinMoments

open Finset PiEPositiveKernelMixture

noncomputable def expMoment (k : ℕ) := ∫ x in (0:ℝ)..1, x^k*Real.exp x
noncomputable def arcMoment (k : ℕ) := ∫ x in (0:ℝ)..1, x^k*(4/(1+x^2))

theorem exponential_step (k : ℕ) : expMoment (k+1) = Real.exp 1-((k:ℝ)+1)*expMoment k := by
  have h (x : ℝ) : HasDerivAt (fun y : ℝ => y^(k+1)*Real.exp y)
      (((k:ℝ)+1)*(x^k*Real.exp x)+x^(k+1)*Real.exp x) x := by
    apply (((hasDerivAt_id x).pow (k+1)).mul (Real.hasDerivAt_exp x)).congr_deriv
    simp [mul_assoc]
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun x _ => h x) (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul] at hd
  simp only [one_pow,one_mul,zero_pow (Nat.succ_ne_zero k),zero_mul,sub_zero] at hd
  unfold expMoment
  linarith only [hd]

theorem arctangent_step (k : ℕ) : arcMoment (k+2) = 4/((k:ℝ)+1)-arcMoment k := by
  have hc : Continuous (fun x : ℝ => 4/(1+x^2)) :=
    continuous_const.div (by fun_prop) (fun x => by positivity)
  have he (x : ℝ) : x^(k+2)*(4/(1+x^2)) = 4*x^k-x^k*(4/(1+x^2)) := by
    rw [pow_add]
    field_simp
    ring
  unfold arcMoment
  simp_rw [he]
  rw [intervalIntegral.integral_sub (f := fun x : ℝ => 4*x^k) (g := fun x : ℝ => x^k*(4/(1+x^2)))
    (by apply Continuous.intervalIntegrable; fun_prop)
    (((continuous_id.pow k).mul hc).intervalIntegrable ..),intervalIntegral.integral_const_mul,integral_pow]
  simp [div_eq_mul_inv]

abbrev Form := Fin 4 → ℚ

noncomputable def evaluate : Form →ₗ[ℚ] ℝ where
  toFun v := (v 0:ℝ)*Real.exp 1+(v 1:ℝ)*Real.pi+(v 2:ℝ)*arcMoment 1+(v 3:ℝ)
  map_add' v w := by simp; ring
  map_smul' r v := by simp [Rat.smul_def]; ring

def expForm : ℕ → Form
  | 0 => ![1,0,0,-1]
  | k+1 => ![1,0,0,0]-((k:ℚ)+1) • expForm k

def arcForm : ℕ → Form
  | 0 => ![0,1,0,0]
  | 1 => ![0,0,1,0]
  | k+2 => ![0,0,0,4/((k:ℚ)+1)]-arcForm k

theorem exponential_form (k : ℕ) : expMoment k = evaluate (expForm k) := by
  induction k with
  | zero => simp [expMoment,integral_exp,expForm,evaluate,sub_eq_add_neg]
  | succ k ih => rw [exponential_step,ih,expForm,map_sub,map_smul]; simp [evaluate,Rat.smul_def]; ring

theorem arctangent_form (k : ℕ) : arcMoment k = evaluate (arcForm k) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    have he (x : ℝ) : x^0*(4/(1+x^2))=4*(1/(1+x^2)) := by ring
    unfold arcMoment
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul,integral_one_div_one_add_sq]
    simp [arcForm,evaluate,Real.arctan_one]
    ring
  | one => simp [arcForm,evaluate]
  | more k ih _ => rw [arctangent_step,ih,arcForm,map_sub]; simp [evaluate]

def powerForm (j : ℕ) : Form := expForm j+arcForm j

theorem power_moment (j : ℕ) : (∫ x in (0:ℝ)..1, x^j*density x) = evaluate (powerForm j) := by
  have hc : Continuous (fun x : ℝ => 4/(1+x^2)) := continuous_const.div (by fun_prop) (fun x => by positivity)
  simp only [density,mul_add,powerForm,map_add]
  rw [intervalIntegral.integral_add (f := fun x : ℝ => x^j*Real.exp x) (g := fun x : ℝ => x^j*(4/(1+x^2)))
    (by apply Continuous.intervalIntegrable; fun_prop)
    (((continuous_id.pow j).mul hc).intervalIntegrable ..)]
  exact congrArg₂ (·+·) (exponential_form j) (arctangent_form j)

theorem bernstein_expansion (j h : ℕ) (x : ℝ) : x^j*(1-x)^h =
    ∑ k ∈ range (h+1), (((-1:ℚ)^k*(h.choose k:ℚ):ℚ):ℝ)*x^(j+k) := by
  rw [show 1-x=-x+1 by ring,add_pow,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [one_pow,mul_one,pow_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,
    Rat.cast_natCast,neg_eq_neg_one_mul x,mul_pow]
  ring

def bernsteinForm (j h : ℕ) : Form :=
  ∑ k ∈ range (h+1), ((-1:ℚ)^k*(h.choose k:ℚ)) • powerForm (j+k)

theorem bernstein_moment (j h : ℕ) :
    (∫ x in (0:ℝ)..1, (x^j*(1-x)^h)*density x) = evaluate (bernsteinForm j h) := by
  have hc : Continuous density :=
    Real.continuous_exp.add (continuous_const.div (by fun_prop) (fun x => by positivity))
  simp_rw [bernstein_expansion,Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum
    (f := fun k (x : ℝ) => (((-1:ℚ)^k*(h.choose k:ℚ):ℚ):ℝ)*x^(j+k)*density x)
    (fun k _ => (((continuous_const.mul (continuous_id.pow _)).mul hc).intervalIntegrable ..))]
  simp only [bernsteinForm,map_sum,map_smul]
  apply sum_congr rfl
  intro k _
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul,power_moment]
  simp [Rat.smul_def]

theorem mixture_moment {ι : Type*} [Fintype ι] (w : ι → ℚ) (j h : ι → ℕ) :
    (∫ x in (0:ℝ)..1, (∑ i, (w i:ℝ)*(x^(j i)*(1-x)^(h i)))*density x) =
      evaluate (∑ i, w i • bernsteinForm (j i) (h i)) := by
  have hc : Continuous density :=
    Real.continuous_exp.add (continuous_const.div (by fun_prop) (fun x => by positivity))
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum (f := fun i (x : ℝ) => ((w i:ℝ)*(x^(j i)*(1-x)^(h i)))*density x)
    (fun i _ => by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [map_sum,map_smul,Rat.smul_def]
  apply sum_congr rfl
  intro i _
  rw [← bernstein_moment,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  ring

end PiEBernsteinMoments
