import PiEKernelRepairArithmetic
import PiEKernelCostSamples

/-! Cancellation between the seed constant and its explicitly reduced correction. -/

namespace PiEKernelDenominatorReduction

open PiEBernsteinCorrection PiEBernsteinResidues PiEKernelCostSamples

def discrepancy (m : ℕ) := (-1:ℚ)^m-seed m 0
def repairConstant (m : ℕ) := repair (depth m) 3
def part (m : ℕ) : ℚ := slope m*repairConstant m
def rawTop (m : ℕ) : ℤ := (discrepancy m).num*(repairConstant m).num
def rawBottom (m : ℕ) : ℤ :=
  ((discrepancy m).den:ℤ)*(repairConstant m).den*(repair (depth m) 0).num
def seedDen (m : ℕ) := (seed m 3).den
def overlap (m : ℕ) := (seedDen m).gcd (part m).den

theorem rational_product (x y : ℚ) (z : ℤ) :
    x/(z:ℚ)*y = Rat.divInt (x.num*y.num) ((x.den:ℤ)*y.den*z) := by
  rw [Rat.divInt_eq_div]
  push_cast
  calc
    _ = ((x.num:ℚ)/x.den)/(z:ℚ)*((y.num:ℚ)/y.den) := by rw [Rat.num_div_den,Rat.num_div_den]
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem fraction (m : ℕ) : part m = Rat.divInt (rawTop m) (rawBottom m) := by
  obtain ⟨z,hz⟩ := PiEKernelRepairArithmetic.repair_integer (depth m)
  change discrepancy m/repair (depth m) 0*repairConstant m = _
  unfold rawTop rawBottom
  rw [hz,Rat.num_intCast,rational_product]

/-- One integer gcd removes all internal factors of the repair quotient. -/
theorem reduced_part (m : ℕ) : (part m).den =
    (rawBottom m).natAbs / (rawBottom m).gcd (rawTop m) := by
  have hr : repair (depth m) 0 < 0 := by
    have hl := (repair_bounds (4*m)).2
    rw [show 2*(4*m)+1=depth m by unfold depth;omega] at hl
    exact hl.trans_lt (neg_neg_of_pos (by positivity))
  have hn := Rat.num_ne_zero.mpr hr.ne
  have hb : rawBottom m ≠ 0 := by
    unfold rawBottom
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (discrepancy m).den_nz)
      (by exact_mod_cast (repairConstant m).den_nz)) hn
  rw [fraction,Rat.den_divInt,if_neg hb]

/-- Only the shared prime powers of two reduced denominators may cancel in their sum. -/
theorem addition_bounds (x y : ℚ) :
    (x.den/x.den.gcd y.den)*(y.den/x.den.gcd y.den) ∣ (x+y).den ∧
    (x+y).den ∣ x.den.lcm y.den := by
  have hg := Nat.gcd_pos_of_pos_left y.den x.den_pos
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have h₁ : x.den ∣ (x+y).den*y.den := by simpa only [add_sub_cancel_right] using Rat.sub_den_dvd (x+y) y
  have h₂ : y.den ∣ (x+y).den*x.den := by simpa only [add_sub_cancel_left] using Rat.sub_den_dvd (x+y) x
  have h₃ : x.den/x.den.gcd y.den ∣ (x+y).den :=
    (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left ..) hg).mpr (by simpa only [Nat.mul_comm (x.den.gcd y.den)] using Nat.dvd_mul_gcd_iff_dvd_mul.mpr h₁)
  have h₄ : y.den/x.den.gcd y.den ∣ (x+y).den := by
    apply (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_right ..) hg).mpr
    rw [Nat.gcd_comm]
    simpa only [Nat.mul_comm (y.den.gcd x.den)] using Nat.dvd_mul_gcd_iff_dvd_mul.mpr h₂
  exact ⟨hc.mul_dvd_of_dvd_of_dvd h₃ h₄,Rat.add_den_dvd_lcm ..⟩

theorem denominator_bounds (m : ℕ) :
    (seedDen m/overlap m)*((part m).den/overlap m) ∣ denominator m ∧
      denominator m ∣ (seedDen m).lcm (part m).den :=
  addition_bounds (seed m 3) (part m)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem first_ten_attain_upper : ∀ j : Fin 10,
    denominator (j.val+1) = (seedDen (j.val+1)).lcm (part (j.val+1)).den := by
  decide +kernel

theorem bernstein_exp_int (j h : ℕ) : ∃ z : ℤ, PiEBernsteinMoments.bernsteinForm j h 0=(z:ℚ) := by
  choose z hz using PiEKernelRepairArithmetic.exp_integer
  refine ⟨∑ k ∈ Finset.range (h+1), (-1:ℤ)^k*(h.choose k:ℤ)*z (j+k),?_⟩
  simp [PiEBernsteinMoments.bernsteinForm,PiEBernsteinMoments.powerForm,
    Finset.sum_apply,arc_coefficient_zero,hz]

theorem discrepancy_den (m : ℕ) : (discrepancy m).den ∣ 4^m := by
  obtain ⟨z,hz⟩ := bernstein_exp_int (4*m) (4*m)
  have h : seed m 0 = Rat.divInt z ((4^m:ℕ):ℤ) := by
    simp [seed,hz,Rat.divInt_eq_div]
    ring
  have hd := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd z ((4^m:ℕ):ℤ))
  have e : (-1:ℚ)^m=(((-1:ℤ)^m:ℤ):ℚ) := by push_cast; rfl
  unfold discrepancy
  rw [e,Rat.intCast_sub_den,h]
  simpa only [Int.natAbs_natCast] using hd

/-- Away from 2, N+1 and the repair's exponential coefficient, the seed correction
is p-integral even if the reduced constant of the uncorrected seed is not. -/
theorem part_den_avoids {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (m : ℕ)
    (hN : ¬p ∣ 8*m+2) (hR : ¬p ∣ (repair (depth m) 0).num.natAbs) :
    ¬p ∣ (part m).den := by
  have h₂ : ¬p ∣ 2 := fun h => hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have h₄ : ¬p ∣ 4 := fun h => (hp.dvd_mul.mp (show p ∣ 2*2 from h)).elim h₂ h₂
  have hJ : (repairConstant m).den ∣ 8*m+2 := by
    rw [repairConstant,depth,PiEKernelRepairArithmetic.odd_repair_den]
    exact ⟨2,by ring⟩
  intro h
  rw [reduced_part] at h
  have h' := h.trans (Nat.div_dvd_of_dvd (Int.gcd_dvd_natAbs_left (rawBottom m) (rawTop m)))
  simp only [rawBottom,Int.natAbs_mul,Int.natAbs_natCast] at h'
  rcases hp.dvd_mul.mp h' with hd|he
  · rcases hp.dvd_mul.mp hd with hδ|hj
    · exact h₄ (hp.dvd_of_dvd_pow (hδ.trans (discrepancy_den m)))
    · exact hN (hj.trans hJ)
  · exact hR he

theorem prime_survival {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (m : ℕ)
    (hN : ¬p ∣ 8*m+2) (hR : ¬p ∣ (repair (depth m) 0).num.natAbs) :
    p ∣ denominator m ↔ p ∣ seedDen m := by
  have hn := part_den_avoids hp hp₂ m hN hR
  change p ∣ (seed m 3+part m).den ↔ p ∣ (seed m 3).den
  constructor
  · intro h
    exact (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd ..))).resolve_right hn
  · intro h
    have he : (seed m 3).den ∣ (seed m 3+part m).den*(part m).den := by
      simpa only [add_sub_cancel_right] using Rat.sub_den_dvd (seed m 3+part m) (part m)
    exact (hp.dvd_mul.mp (h.trans he)).resolve_right hn

theorem exp_constant_closed (n : ℕ) :
    PiEBernsteinMoments.expForm n 3 = -(-1:ℚ)^n*(n.factorial:ℚ) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have hz : (![1,0,0,0] : PiEBernsteinMoments.Form) 3 = 0 := rfl
    simp [PiEBernsteinMoments.expForm,ih,hz,pow_succ,Nat.factorial_succ]
    ring

/-- The reduced numerator of J is two plus a multiple of N!. -/
theorem repair_num (m : ℕ) : (repairConstant m).num =
    ((2+(4*m+1)*((depth m).factorial+(depth m+2).factorial):ℕ):ℤ) := by
  let n := depth m
  have ho (k : ℕ) : PiEBernsteinMoments.expForm (2*k+1) 3 = ((2*k+1).factorial:ℚ) := by
    rw [exp_constant_closed,pow_succ,pow_mul]
    norm_num
  have hA : PiEBernsteinMoments.expForm n 3=(n.factorial:ℚ) := by
    rw [show n=2*(4*m)+1 by dsimp [n,depth];omega]
    exact ho _
  have hB : PiEBernsteinMoments.expForm (n+2) 3=((n+2).factorial:ℚ) := by
    rw [show n+2=2*(4*m+1)+1 by dsimp [n,depth];omega]
    exact ho _
  have hv : (![0,0,0,4/((n:ℚ)+1)] : PiEBernsteinMoments.Form) 3=4/((n:ℚ)+1) := rfl
  have eqn : repairConstant m = 2/(4*(m:ℚ)+1)+(n.factorial:ℚ)+(n+2).factorial := by
    change repair n 3=_
    simp only [repair,PiEBernsteinMoments.powerForm,Pi.add_apply,hA,hB,
      PiEBernsteinMoments.arcForm,Pi.sub_apply,hv]
    dsimp [n,depth]
    push_cast
    field_simp
    ring
  have hd : (repairConstant m).den = 4*m+1 := PiEKernelRepairArithmetic.odd_repair_den m
  calc
    _ = ((2+(4*m+1)*(n.factorial+(n+2).factorial):ℕ):ℤ) := by
      apply Rat.intCast_injective
      have h' : ((repairConstant m).num:ℚ)/(4*(m:ℚ)+1) =
          2/(4*(m:ℚ)+1)+n.factorial+(n+2).factorial := by
        calc
          _ = repairConstant m := by simpa [hd] using Rat.num_div_den (repairConstant m)
          _ = _ := eqn
      field_simp at h'
      push_cast
      linarith only [h']

theorem small_prime_avoids_repair_num {p : ℕ} (hp : p.Prime) (hne : p≠2) (m : ℕ)
    (hpn : p≤depth m) : ¬p ∣ (repairConstant m).num.natAbs := by
  rw [repair_num,Int.natAbs_natCast]
  have hd₁ := Nat.dvd_factorial hp.pos hpn
  have hd₂ := Nat.dvd_factorial hp.pos (show p≤depth m+2 by omega)
  have hd := dvd_mul_of_dvd_right (dvd_add hd₁ hd₂) (4*m+1)
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((Nat.dvd_add_left hd).mp h))

end PiEKernelDenominatorReduction
