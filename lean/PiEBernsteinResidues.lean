import PiEBernsteinMoments
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Evaluation at i reads off the two arctangent coordinates of a Bernstein moment. -/

namespace PiEBernsteinResidues

open PiEBernsteinMoments Complex Finset

noncomputable def residue : Form →ₗ[ℚ] ℂ where
  toFun v := (v 1:ℂ)+(v 2:ℂ)*I
  map_add' v w := by simp; ring
  map_smul' r v := by simp [Rat.smul_def]; ring

theorem exp_residue (n : ℕ) : residue (expForm n)=0 := by
  induction n with
  | zero => simp [expForm,residue]
  | succ k ih =>
    rw [expForm,map_sub,map_smul,ih,smul_zero,sub_zero]
    simp [residue]

theorem arc_residue (n : ℕ) : residue (arcForm n)=I^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [arcForm,residue]
  | one => simp [arcForm,residue]
  | more k ih _ =>
    rw [arcForm,map_sub,ih,pow_add,I_sq]
    simp [residue]

theorem power_residue (n : ℕ) : residue (powerForm n)=I^n := by
  rw [powerForm,map_add,exp_residue,arc_residue,zero_add]

theorem bernstein_residue (j h : ℕ) : residue (bernsteinForm j h)=I^j*(1-I)^h := by
  unfold bernsteinForm
  rw [map_sum]
  simp_rw [map_smul,power_residue,Rat.smul_def]
  rw [show (1-I:ℂ)=-I+1 by ring,add_pow,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [one_pow,mul_one,pow_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,
    Rat.cast_natCast,neg_eq_neg_one_mul I,mul_pow]
  ring

def seed (m : ℕ) : Form := ((1:ℚ)/4^m) • bernsteinForm (4*m) (4*m)

theorem seed_residue (m : ℕ) : residue (seed m)=(-1:ℂ)^m := by
  rw [seed,map_smul,bernstein_residue,← mul_pow,pow_mul]
  have he : (I*(1-I))^4=(-4:ℂ) := by
    apply Complex.ext <;> norm_num [pow_succ,Complex.mul_re,Complex.mul_im]
  rw [he,Rat.smul_def]
  push_cast
  rw [one_div,← inv_pow,← mul_pow]
  norm_num

theorem paired_residue (n : ℕ) : residue (powerForm n+powerForm (n+2))=0 := by
  rw [map_add,power_residue,power_residue,pow_add,I_sq]
  ring

theorem rational_coordinates (v : Form) (a : ℚ) (he : residue v=(a:ℂ)) :
    v 1=a ∧ v 2=0 := by
  have h₁ := congrArg Complex.re he
  have h₂ := congrArg Complex.im he
  simp [residue] at h₁ h₂
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

end PiEBernsteinResidues
