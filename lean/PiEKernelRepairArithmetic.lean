import PiEPositiveKernelCone

/-! Reduced denominators of the arctangent contribution to the common-kernel repair. -/

namespace PiEKernelRepairArithmetic

open PiEBernsteinMoments PiEBernsteinCorrection PiEBernsteinResidues

/-- The constant term of the exponential moment is always integral. -/
theorem exp_constant (n : ℕ) : ∃ z : ℤ, expForm n 3 = (z:ℚ) := by
  induction n with
  | zero => exact ⟨-1, rfl⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨-((n:ℤ)+1)*z,?_⟩
    have hzero : (![1,0,0,0] : Form) 3 = 0 := rfl
    simp [expForm,Pi.sub_apply,Pi.smul_apply,hzero,hz]
    ring

theorem repair_constant (n : ℕ) :
    ∃ z : ℤ, repair n 3 = 4/((n:ℚ)+1)+(z:ℚ) := by
  obtain ⟨z,hz⟩ := exp_constant n
  obtain ⟨w,hw⟩ := exp_constant (n+2)
  refine ⟨z+w,?_⟩
  have hav : (![0,0,0,4/((n:ℚ)+1)] : Form) 3 = 4/((n:ℚ)+1) := rfl
  simp only [repair,powerForm,Pi.add_apply,hz,hw,arcForm,Pi.sub_apply,hav,Int.cast_add]
  ring

/-- For N=8m+1 the repair carries exactly the reduced denominator 4m+1. -/
theorem odd_repair_den (m : ℕ) : (repair (8*m+1) 3).den = 4*m+1 := by
  obtain ⟨z,hz⟩ := repair_constant (8*m+1)
  let D := 4*m+1
  have hc : Nat.Coprime 2 D := Nat.coprime_two_left.mpr ⟨2*m,by dsimp [D];omega⟩
  have hd := Rat.den_div_eq_of_coprime (a := (2:ℤ)) (b := (D:ℤ))
    (by dsimp [D];positivity) (by simpa only [Int.natAbs_natCast] using hc)
  have h : (4:ℚ)/((8*m+1:ℕ)+1) = 2/(D:ℚ) := by
    dsimp [D]
    push_cast
    field_simp
    ring
  rw [hz,h,Rat.add_intCast_den]
  have he : (2 / (D:ℚ)).den = D := Int.ofNat_inj.mp (by simpa only [Int.cast_ofNat,Int.cast_natCast] using hd)
  exact he

theorem exp_integer (n : ℕ) : ∃ z : ℤ, expForm n 0=(z:ℚ) := by
  induction n with
  | zero => exact ⟨1,rfl⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨1-((n:ℤ)+1)*z,?_⟩
    rw [exp_coefficient_step,hz]
    push_cast
    ring

theorem repair_integer (n : ℕ) : ∃ z : ℤ, repair n 0=(z:ℚ) := by
  obtain ⟨z,hz⟩ := exp_integer n
  obtain ⟨w,hw⟩ := exp_integer (n+2)
  exact ⟨z+w, by simp [repair,powerForm,arc_coefficient_zero,hz,hw]⟩

theorem index_divides_den (n : ℕ) : n+1 ∣ 4*(repair n 3).den := by
  obtain ⟨z,hz⟩ := repair_constant n
  rw [hz,Rat.add_intCast_den]
  let q : ℚ := 4/((n:ℚ)+1)
  have h : (q.num:ℚ)/q.den=4/((n:ℚ)+1) := Rat.num_div_den q
  have hn : (n:ℚ)+1 ≠ 0 := by positivity
  have hd : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have he := (div_eq_div_iff hd hn).mp h
  have he' : q.num*(n+1:ℤ) = 4*(q.den:ℤ) := by exact_mod_cast he
  apply Int.natCast_dvd_natCast.mp
  refine ⟨q.num,?_⟩
  push_cast
  linarith only [he',mul_comm q.num ((n:ℤ)+1)]

/-- Every index bounds the reduced denominator of the corrected constant by data of
the original seed and discrepancy, independently of the correction multiplier. -/
theorem mixed_den_divisibility (m n : ℕ) (t : ℚ)
    (hmatch : t*repair n 0 = (-1:ℚ)^m-seed m 0) :
    n+1 ∣ 4*(((seed m+t • repair n) 3).den * (seed m 3).den *
      (((-1:ℚ)^m-seed m 0).num.natAbs)) := by
  let δ := (-1:ℚ)^m-seed m 0
  by_cases hδ : δ=0
  · change _ ∣ 4*(_*_ * δ.num.natAbs)
    simp [hδ]
  obtain ⟨z,hz⟩ := repair_integer n
  let v := seed m 3
  let b := v+t*repair n 3
  have hdt : t*(z:ℚ)=δ := hz ▸ hmatch
  have he : ((b-v)*(z:ℚ))*δ⁻¹=repair n 3 := by
    dsimp only [b]
    rw [add_sub_cancel_left]
    rw [mul_right_comm t, hdt, mul_comm δ, mul_assoc, mul_inv_cancel₀ hδ, mul_one]
  have h₁ : (repair n 3).den ∣ ((b-v)*(z:ℚ)).den*δ.num.natAbs := by
    simpa only [he,Rat.den_inv_of_ne_zero hδ] using Rat.mul_den_dvd ((b-v)*(z:ℚ)) δ⁻¹
  have h₂ : ((b-v)*(z:ℚ)).den ∣ (b-v).den := by
    simpa using Rat.mul_den_dvd (b-v) (z:ℚ)
  have h₃ := h₂.trans (Rat.sub_den_dvd b v)
  exact (index_divides_den n).trans (mul_dvd_mul_left 4
    (h₁.trans (mul_dvd_mul_right h₃ δ.num.natAbs)))

/-- At a fixed seed with nonzero discrepancy, increasing the repair degree forces
linear growth of the primitive integral after clearing its rational constant. -/
theorem primitive_lower (m n : ℕ) (t : ℚ) (ht : 0≤t)
    (hδ : (-1:ℚ)^m-seed m 0 ≠ 0) (hmatch : t*repair n 0 = (-1:ℚ)^m-seed m 0) :
    ((n:ℝ)+1)*evaluate (seed m) ≤
      ((4*(seed m 3).den*(((-1:ℚ)^m-seed m 0).num.natAbs):ℕ):ℝ)*
        (((seed m+t • repair n) 3).den:ℝ)*evaluate (seed m+t • repair n) := by
  let C := 4*(seed m 3).den*(((-1:ℚ)^m-seed m 0).num.natAbs)
  let q := ((seed m+t • repair n) 3).den
  have hx := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hδ)
  have hq := ((seed m+t • repair n) 3).den_pos
  have hv := (seed m 3).den_pos
  have h : n+1 ∣ C*q := by
    simpa only [C,q,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using mixed_den_divisibility m n t hmatch
  have hc : 0 < C := by dsimp only [C];positivity
  have hi : (n:ℝ)+1 ≤ (C:ℝ)*(q:ℝ) := by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hc hq) h
  have hs : 0 ≤ evaluate (seed m) := by
    have hbase := (PiEPositiveKernelCone.basis_bounds (4*m) (4*m)).1
    rw [seed,map_smul,Rat.smul_def]
    exact mul_nonneg (by exact_mod_cast (show 0 ≤ (1:ℚ)/4^m by positivity)) hbase.le
  have hm : evaluate (seed m) ≤ evaluate (seed m+t • repair n) := by
    rw [map_add,map_smul,Rat.smul_def]
    exact le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast ht)
      (PiEPositiveKernelCone.repair_integral n).2.1.le)
  exact (mul_le_mul_of_nonneg_right hi hs).trans (mul_le_mul_of_nonneg_left hm (by positivity))

end PiEKernelRepairArithmetic
