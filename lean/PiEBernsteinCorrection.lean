import PiEBernsteinMoments

/-! A nonnegative polynomial x^N(1+x²) corrects an exponential coefficient of either sign. -/

namespace PiEBernsteinCorrection

open PiEBernsteinMoments

theorem exp_coefficient_step (n : ℕ) : expForm (n+1) 0 = 1-((n:ℚ)+1)*expForm n 0 := by
  simp [expForm]

theorem alternating_growth (k : ℕ) :
    (k:ℚ) ≤ expForm (2*k) 0 ∧ expForm (2*k+1) 0 ≤ -(k:ℚ) := by
  induction k with
  | zero => norm_num [expForm]
  | succ k ih =>
    have ha : expForm (2*(k+1)) 0 = 1-((2*(k:ℚ)+2)*expForm (2*k+1) 0) := by
      rw [show 2*(k+1)=(2*k+1)+1 by omega,exp_coefficient_step]; push_cast; ring
    have hpos : (k:ℚ)+1 ≤ expForm (2*(k+1)) 0 := by
      rw [ha]
      nlinarith only [mul_le_mul_of_nonneg_left ih.2 (show 0≤2*(k:ℚ)+2 by positivity),sq_nonneg (k:ℚ),Nat.cast_nonneg (α := ℚ) k]
    refine ⟨by simpa using hpos,?_⟩
    rw [exp_coefficient_step]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hpos (show 0≤2*((k:ℚ)+1)+1 by positivity),
      sq_nonneg (k:ℚ),Nat.cast_nonneg (α := ℚ) k]

theorem arc_coefficient_zero (n : ℕ) : arcForm n 0=0 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih _ => simp [arcForm,ih]

def repair (n : ℕ) : Form := powerForm n+powerForm (n+2)

theorem repair_bounds (k : ℕ) :
    (k:ℚ)+1 ≤ repair (2*k) 0 ∧ repair (2*k+1) 0 ≤ -((k:ℚ)+1) := by
  have h₀ := alternating_growth k
  have h₁ := alternating_growth (k+1)
  have h₁a : (k:ℚ)+1≤expForm (2*k+2) 0 := by simpa [Nat.mul_succ] using h₁.1
  have h₁b : expForm (2*k+1+2) 0≤-((k:ℚ)+1) := by simpa [Nat.mul_succ,Nat.add_assoc] using h₁.2
  simp only [repair,powerForm,Pi.add_apply,arc_coefficient_zero,add_zero]
  constructor <;> linarith only [h₀.1,h₀.2,h₁a,h₁b,Nat.cast_nonneg (α := ℚ) k]

/-- Any rational mismatch has an exact nonnegative rational correction of arbitrarily small size. -/
theorem choose_correction (a : ℚ) {ε : ℚ} (hε : 0<ε) :
    ∃ N : ℕ, ∃ t : ℚ, 0≤t ∧ t≤ε ∧ t*repair N 0=a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (|a|/ε)
  have hka := (div_lt_iff₀ hε).mp hk
  by_cases ha : 0≤a
  · have hu := (repair_bounds k).1
    have hp : 0<repair (2*k) 0 := by linarith only [hu,Nat.cast_nonneg (α := ℚ) k]
    refine ⟨2*k,a/repair (2*k) 0,div_nonneg ha hp.le,(div_le_iff₀ hp).mpr ?_,div_mul_cancel₀ _ hp.ne'⟩
    rw [abs_of_nonneg ha] at hka
    nlinarith only [hka,mul_le_mul_of_nonneg_right hu hε.le,hε]
  · have hu := (repair_bounds k).2
    have hp : repair (2*k+1) 0<0 := by linarith only [hu,Nat.cast_nonneg (α := ℚ) k]
    refine ⟨2*k+1,a/repair (2*k+1) 0,(div_pos_of_neg_of_neg (lt_of_not_ge ha) hp).le,
      (div_le_iff_of_neg hp).mpr ?_,div_mul_cancel₀ _ hp.ne⟩
    rw [abs_of_neg (lt_of_not_ge ha)] at hka
    nlinarith only [hka,mul_le_mul_of_nonneg_right hu hε.le,hε]

end PiEBernsteinCorrection
