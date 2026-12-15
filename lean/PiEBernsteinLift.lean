import PiEKernelSeedSlope
import PiEKernelMassScale

/-! A degree-three lift preserves the residue and reverses the exponential slope. -/
namespace PiEBernsteinLift

open PiEBernsteinMoments PiEBernsteinResidues PiEBernsteinCorrection
  PiEPositiveKernelCone PiEPositiveKernelMixture Finset

theorem signed_power (n : ℕ) :
    ((n/2:ℕ):ℚ) ≤ (-1:ℚ)^n * powerForm n 0 := by
  simp only [powerForm, Pi.add_apply, arc_coefficient_zero, add_zero]
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℕ, n = 2*k ∨ n = 2*k+1 := by
    exact ⟨n/2,by omega⟩
  · rw [show 2*k/2=k by omega, pow_mul]
    simpa using (alternating_growth k).1
  · rw [show (2*k+1)/2=k by omega, pow_succ, pow_mul]
    norm_num
    linarith only [(alternating_growth k).2]


theorem signed_basis {j : ℕ} (hj : 4 ≤ j) (h : ℕ) :
    2 * (2:ℚ)^h ≤ (-1:ℚ)^j * bernsteinForm j h 0 := by
  have hc : (∑ k ∈ range (h+1), (h.choose k:ℚ)) = (2:ℚ)^h := by
    exact_mod_cast Nat.sum_range_choose h
  rw [← hc, mul_sum, bernsteinForm, sum_apply, mul_sum]
  apply sum_le_sum
  intro k _
  have hn : (2:ℚ) ≤ (((j+k)/2:ℕ):ℚ) := by
    exact_mod_cast (show 2 ≤ (j+k)/2 by omega)
  have hs := hn.trans (signed_power (j+k))
  rw [pow_add] at hs
  simp only [Pi.smul_apply, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℚ) (h.choose k))).trans_eq
    (by ring)


/-- A real residue can be matched using only two monomials, three degrees apart. -/
theorem lift {j h : ℕ} (hj : 4 ≤ j) (he : Even j) {a : ℚ}
    (ha : |a| ≤ 2^h) (hr : residue (bernsteinForm j h) = (a:ℂ)) :
    ∃ t b : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
      matching a b = t • bernsteinForm j h +
        ((1-t)/2) • bernsteinForm (j+1) (h+2) := by
  let u := bernsteinForm j h
  let v := bernsteinForm (j+1) (h+2)
  have hu : 2*(2:ℚ)^h ≤ u 0 := by
    simpa only [he.neg_one_pow, one_mul] using signed_basis hj h
  have hv : 2*(2:ℚ)^(h+2) ≤ -v 0 := by
    simpa only [pow_succ (-1:ℚ) j, he.neg_one_pow, one_mul, neg_one_mul]
      using signed_basis (show 4 ≤ j+1 by omega) (h+2)
  rw [pow_add] at hv
  have hp : (0:ℚ) < 2^h := by positivity
  obtain ⟨hl,hh⟩ := abs_le.mp ha
  have hd : 0 < u 0 - v 0/2 := by linarith
  let t := (a-v 0/2)/(u 0-v 0/2)
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht' : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  let z := t • u + ((1-t)/2) • v
  have hz : z 0 = a := by
    change t*u 0 + (1-t)/2*v 0 = a
    have hm : t*(u 0-v 0/2) = a-v 0/2 := div_mul_cancel₀ _ hd.ne'
    linarith only [hm]
  have hr' : residue v = 2*(a:ℂ) := by
    rw [← hr]
    unfold v
    rw [bernstein_residue, bernstein_residue, pow_succ, pow_add]
    have hi : Complex.I*(1-Complex.I)^2 = 2 := by
      apply Complex.ext <;> norm_num [pow_two,Complex.mul_re,Complex.mul_im]
    linear_combination (Complex.I^j*(1-Complex.I)^h)*hi
  have hres : residue z = (a:ℂ) := by
    unfold z u
    rw [map_add, map_smul, map_smul, hr, hr']
    simp only [Rat.smul_def]
    push_cast
    ring
  obtain ⟨h1,h2⟩ := rational_coordinates z a hres
  refine ⟨t,z 3,ht,ht',?_⟩
  change matching a (z 3) = z
  funext i
  fin_cases i <;> simp [matching,hz,h1,h2]


open PiEKernelRationalMass

theorem lift_bound (j h : ℕ) (a b t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : matching a b = t • bernsteinForm j h +
        ((1-t)/2) • bernsteinForm (j+1) (h+2)) :
    Generated (matching a b) ∧ 0 < evaluate (matching a b) ∧
      evaluate (matching a b) ≤ 7*(beta j h:ℝ) := by
  have hc : 0 ≤ (1-t)/2 := by linarith
  have hm : (beta (j+1) (h+2):ℝ) ≤ (beta j h:ℝ) := by
    rw [← beta_value, ← beta_value]
    unfold betaIntegral
    apply intervalIntegral.integral_mono_on zero_le_one
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro x hx
    have hn := sub_nonneg.mpr hx.2
    exact mul_le_mul (pow_le_pow_of_le_one hx.1 hx.2 (by omega))
      (pow_le_pow_of_le_one hn (by linarith only [hx.1]) (by omega))
      (pow_nonneg hn _) (pow_nonneg hx.1 _)
  rw [he]
  refine ⟨.add (.scale t ht (.basis _ _)) (.scale _ hc (.basis _ _)),?_⟩
  rw [map_add,map_smul,map_smul,Rat.smul_def,Rat.smul_def]
  have ht0 : (0:ℝ) ≤ t := by exact_mod_cast ht
  have hc0 : (0:ℝ) ≤ ((1-t)/2:ℚ) := by exact_mod_cast hc
  have hs : (t:ℝ) + (((1-t)/2:ℚ):ℝ) ≤ 1 := by
    exact_mod_cast (show t+(1-t)/2 ≤ 1 by linarith)
  have hu := (basis_bounds j h).1
  have hv := (basis_bounds (j+1) (h+2)).1
  constructor
  · rcases ht.eq_or_lt with h0|h0
    · subst t
      norm_num
      linarith only [hv]
    · exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast h0) hu) (mul_nonneg hc0 hv.le)
  · have h1 := (basis_sandwich j h).2
    have h2 := (basis_sandwich (j+1) (h+2)).2.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
    apply (add_le_add (mul_le_mul_of_nonneg_left h1 ht0)
      (mul_le_mul_of_nonneg_left h2 hc0)).trans
    rw [← add_mul]
    exact mul_le_of_le_one_left (hu.le.trans h1) hs


/-- Explicit degree 8m+3 witness, before clearing the remaining rational denominator. -/
theorem fast_matching {m : ℕ} (hm : 0 < m) :
    ∃ b t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
      matching ((-1)^m) b = (1/(4:ℚ)^m) •
        (t • bernsteinForm (4*m) (4*m) +
        ((1-t)/2) • bernsteinForm (4*m+1) (4*m+2)) ∧
      Generated (matching ((-1)^m) b) ∧
      0 < evaluate (matching ((-1)^m) b) ∧
      evaluate (matching ((-1)^m) b) ≤ 7/(1024:ℝ)^m := by
  have hr : residue (bernsteinForm (4*m) (4*m)) = Rat.cast ((-4:ℚ)^m) := by
    rw [bernstein_residue, ← mul_pow, pow_mul]
    have hi : (Complex.I*(1-Complex.I))^4=(-4:ℂ) := by
      apply Complex.ext <;> norm_num [pow_succ,Complex.mul_re,Complex.mul_im]
    rw [hi]
    push_cast
    rfl
  have ha : |(-4:ℚ)^m| ≤ 2^(4*m) := by
    rw [abs_pow,pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (by norm_num) _
  obtain ⟨t,b,ht,ht',he⟩ := lift (show 4 ≤ 4*m by omega)
    (show Even (4*m) from ⟨2*m,by omega⟩) ha hr
  obtain ⟨hg,hp,hu⟩ := lift_bound _ _ _ _ _ ht ht' he
  have hs : matching ((-1)^m) (1/4^m*b) = (1/(4:ℚ)^m) • matching ((-4)^m) b := by
    have hx : 1/(4:ℚ)^m * (-4)^m = (-1)^m := by
      rw [one_div, ← inv_pow, ← mul_pow]
      norm_num
    funext i
    rw [one_div] at hx
    fin_cases i <;> simp [matching,hx]
  refine ⟨1/4^m*b,t,ht,ht',hs.trans (by rw [he]),?_⟩
  rw [hs]
  refine ⟨.scale _ (by positivity) hg,?_⟩
  rw [map_smul,Rat.smul_def]
  push_cast
  refine ⟨mul_pos (by positivity) hp,?_⟩
  have hb : (beta (4*m) (4*m):ℝ) ≤ (1/(4:ℝ)^m)^4 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (PiEKernelMassScale.beta_upper m)
    push_cast at h
    exact h
  apply (mul_le_mul_of_nonneg_left (hu.trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))) (by positivity : (0:ℝ) ≤ 1/4^m)).trans
  apply le_of_eq
  rw [show (1024:ℝ) = 4*4^4 by norm_num, mul_pow, ← pow_mul, Nat.mul_comm 4 m, pow_mul]
  ring

end PiEBernsteinLift


#print axioms PiEBernsteinLift.signed_power
#print axioms PiEBernsteinLift.signed_basis
#print axioms PiEBernsteinLift.lift
#print axioms PiEBernsteinLift.lift_bound
#print axioms PiEBernsteinLift.fast_matching
