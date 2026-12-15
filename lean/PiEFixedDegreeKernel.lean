import PiEBernsteinMoments
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Positive polynomial integrals at a fixed degree have a positive lower bound
once a nonzero integer coefficient is required. -/

namespace PiEFixedDegreeKernel

open Finset PiEPositiveKernelMixture PiEBernsteinMoments

noncomputable def value {d : ℕ} (v : Fin d → ℝ) (x : ℝ) : ℝ :=
  ∑ i, v i*x^(i:ℕ)

noncomputable def mass {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ i, v i*(∫ x in (0:ℝ)..1, x^(i:ℕ)*density x)

theorem integral_eq_mass {d : ℕ} (v : Fin d → ℝ) :
    (∫ x in (0:ℝ)..1, value v x*density x) = mass v := by
  have hc : Continuous density := Real.continuous_exp.add
    (continuous_const.div (by fun_prop) (fun x => by positivity))
  simp_rw [value, sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finset_sum (s := univ) (f := fun (i : Fin d) (x : ℝ) =>
    v i * (x^(i:ℕ)*density x)) (fun i _ =>
    (continuous_const.mul ((continuous_id.pow (i:ℕ)).mul hc)).intervalIntegrable ..)]
  simp only [intervalIntegral.integral_const_mul, mass]

theorem mass_pos {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0)
    (hp : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ value v x) : 0 < mass v := by
  classical
  let p : Polynomial ℝ := ∑ i : Fin d, Polynomial.monomial (i:ℕ) (v i)
  have he (x : ℝ) : p.eval x = value v x := by
    simp [p, value, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
  have hx : ∃ x ∈ Set.Icc (0:ℝ) 1, 0 < value v x := by
    by_contra! h
    have hz : p = 0 := p.eq_zero_of_infinite_isRoot
      ((Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).mono (fun x hx =>
        (he x).trans (le_antisymm (h x ⟨hx.1.le,hx.2.le⟩) (hp x ⟨hx.1.le,hx.2.le⟩))))
    apply hv
    funext i
    have h := congrArg (fun q : Polynomial ℝ => q.coeff (i:ℕ)) hz
    simpa [p, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, ← Fin.ext_iff] using h
  have hc : Continuous density := Real.continuous_exp.add
    (continuous_const.div (by fun_prop) (fun x => by positivity))
  have hd (x : ℝ) : 0<density x := by unfold density; positivity
  rw [← integral_eq_mass]
  apply intervalIntegral.integral_pos (by norm_num)
    ((show Continuous (value v) by unfold value; fun_prop).mul hc).continuousOn
    (fun x hx => mul_nonneg (hp x ⟨hx.1.le,hx.2⟩) (hd x).le)
  obtain ⟨x,hx,ht⟩ := hx
  exact ⟨x,hx,mul_pos ht (hd x)⟩

/-- On the unit sphere the nonnegative polynomials have uniformly positive mass. -/
theorem unit_lower (d : ℕ) : ∃ c : ℝ, 0<c ∧ ∀ v : Fin d → ℝ, ‖v‖=1 →
    (∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ value v x) → c ≤ mass v := by
  let C : Set (Fin d → ℝ) := {v | ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ value v x}
  have hclosed : IsClosed C := by
    have he : C = ⋂ x ∈ Set.Icc (0:ℝ) 1, {v : Fin d → ℝ | 0 ≤ value v x} := by
      ext v; simp [C]
    rw [he]
    exact isClosed_biInter (fun x _ => isClosed_le continuous_const
      (by unfold value; fun_prop))
  let K := Metric.sphere (0 : Fin d → ℝ) 1 ∩ C
  have hk : IsCompact K := (isCompact_sphere _ _).inter_right hclosed
  have hm : Continuous (@mass d) := by unfold mass; fun_prop
  by_cases hne : K.Nonempty
  · obtain ⟨v,hv,hmin⟩ := hk.exists_isMinOn hne hm.continuousOn
    have hs : ‖v‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hv.1
    have hv' : v ≠ 0 := by rintro rfl; simp at hs
    refine ⟨mass v,mass_pos hv' hv.2,?_⟩
    exact fun w hw hp => hmin ⟨by simpa [Metric.mem_sphere,dist_zero_right] using hw,hp⟩
  · refine ⟨1,zero_lt_one,?_⟩
    exact fun w hw hp => (hne ⟨w,by simpa [Metric.mem_sphere,dist_zero_right] using hw,hp⟩).elim

theorem coercive (d : ℕ) : ∃ c : ℝ, 0<c ∧ ∀ v : Fin d → ℝ,
    (∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ value v x) → c*‖v‖ ≤ mass v := by
  obtain ⟨c,hc,h⟩ := unit_lower d
  refine ⟨c,hc,?_⟩
  intro v hp
  by_cases hv : v=0
  · subst v; simp [mass]
  have hr : 0<‖v‖ := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hn : ‖w‖=1 := by simp [w,norm_smul,hr.ne']
  have hs (x : ℝ) : value w x = ‖v‖⁻¹ * value v x := by
    simp only [w,value,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  have hm : mass w = ‖v‖⁻¹ * mass v := by
    simp only [w,mass,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  have hb := h w hn (fun x hx => by rw [hs]; exact mul_nonneg (inv_nonneg.mpr hr.le) (hp x hx))
  rw [hm,← div_eq_inv_mul] at hb
  exact (le_div_iff₀ hr).mp hb

/-- The coefficient of π in the moment expansion is controlled by the actual integral. -/
noncomputable def piCoefficient {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, v i*((powerForm i.val 1:ℚ):ℝ)

theorem controls_slope (d : ℕ) : ∃ c : ℝ, 0<c ∧ ∀ v : Fin d → ℝ,
    (∀ x ∈ Set.Icc (0:ℝ) 1, 0≤value v x) → c*|piCoefficient v| ≤ mass v := by
  obtain ⟨c,hc,hbound⟩ := coercive d
  let w : Fin d → ℝ := fun i => ((powerForm i.val 1:ℚ):ℝ)
  let K : ℝ := 1+∑ i, |w i|
  have hsum : 0 ≤ ∑ i, |w i| := sum_nonneg (fun _ _ => abs_nonneg _)
  have hK : 0<K := by dsimp only [K]; linarith only [hsum]
  refine ⟨c/K,div_pos hc hK,?_⟩
  intro v hp
  have h₂ : |piCoefficient v| ≤ ‖v‖*K := calc
    |∑ i, v i*w i| ≤ ∑ i, |v i*w i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i, ‖v‖*|w i| := sum_le_sum (fun i _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v i) (abs_nonneg _))
    _ ≤ ‖v‖*K := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (by dsimp [K]; linarith) (norm_nonneg _)
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  nlinarith only [mul_le_mul_of_nonneg_left h₂ hc.le,
    mul_le_mul_of_nonneg_right (hbound v hp) hK.le]

/-- A nonzero positive integer form of fixed degree cannot approach zero. -/
theorem fixed_degree_gap (d : ℕ) : ∃ ε : ℝ, 0<ε ∧
    ∀ (v : Fin d → ℝ) (a b : ℤ),
      (∀ x ∈ Set.Icc (0:ℝ) 1, 0≤value v x) →
      (a:ℝ)=piCoefficient v → mass v=(a:ℝ)*(Real.pi+Real.exp 1)+b →
      0 < mass v → ε ≤ mass v := by
  obtain ⟨c,hc,hbound⟩ := controls_slope d
  refine ⟨min 1 c,lt_min zero_lt_one hc,?_⟩
  intro v a b hp ha hb hm
  by_cases hz : a=0
  · subst a
    simp only [Int.cast_zero,zero_mul,zero_add] at hb
    rw [hb] at hm ⊢
    apply (min_le_left ..).trans
    have h : (0:ℤ)<b := by exact_mod_cast hm
    exact_mod_cast (show (1:ℤ)≤b by omega)
  · have h₁ : (1:ℝ)≤|(a:ℝ)| := by exact_mod_cast Int.one_le_abs hz
    have h₂ := hbound v hp
    rw [← ha] at h₂
    exact (min_le_right ..).trans ((le_mul_of_one_le_right hc.le h₁).trans h₂)

/-- A fixed degree can certify only bounded grid denominators, even when the
linear form itself is merely below the gcd gap and need not tend to zero. -/
theorem bounded_grid (d : ℕ) : ∃ Q : ℝ, ∀ (v : Fin d → ℝ) (a : ℤ) (q : ℕ),
    (∀ x ∈ Set.Icc (0:ℝ) 1, 0≤value v x) → (a:ℝ)=piCoefficient v →
    a≠0 → 0<q → mass v<(a.natAbs.gcd q:ℝ)/q → (q:ℝ)<Q := by
  obtain ⟨c,hc,hbound⟩ := controls_slope d
  refine ⟨1/c,?_⟩
  intro v a q hp ha hne hq hg
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hab : 0 < |(a:ℝ)| := abs_pos.mpr (by exact_mod_cast hne)
  have hd : a.natAbs.gcd q ≤ a.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Nat.gcd_dvd_left ..)
  have hd' : (a.natAbs.gcd q:ℝ) ≤ |(a:ℝ)| := by
    simpa using (show (a.natAbs.gcd q:ℝ) ≤ (a.natAbs:ℝ) by exact_mod_cast hd)
  have hm := hbound v hp
  rw [← ha] at hm
  have h := ((mul_le_mul_of_nonneg_right hm hq'.le).trans_lt
    ((lt_div_iff₀ hq').mp hg)).trans_le hd'
  apply (lt_div_iff₀ hc).mpr
  by_contra! hcq
  nlinarith only [h,mul_nonneg (sub_nonneg.mpr hcq) hab.le]

end PiEFixedDegreeKernel
