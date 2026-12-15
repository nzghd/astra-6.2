
import PiEKernelSeedEnvelope

/-! Uniform cubic bounds for the rational correction at the explicit odd repair index. -/
namespace PiEKernelWeightScale

open PiEKernelExplicitRepair PiEBernsteinMoments PiEBernsteinCorrection
open PiEBernsteinResidues PiEKernelSeedSlope

theorem step_upper {n : ℕ} (hn : 4≤n) :
    magnitude (n+1) ≤ ((n:ℚ)+2)*magnitude n := by
  have h := abs_sub_le (1:ℚ) 0 (((n:ℚ)+1)*expForm n 0)
  simp only [sub_zero, abs_one, zero_sub, abs_neg,abs_mul,abs_of_pos (by positivity : 0<(n:ℚ)+1)] at h
  rw [←exp_coefficient_step] at h
  change magnitude (n+1) ≤ 1+((n:ℚ)+1)*magnitude n at h
  linarith only [h,(growth hn).1]


theorem repair_scale {m : ℕ} (hm : 0<m) :
    (8*(m:ℚ))^3*magnitude (8*m) ≤ -repair (8*m+1) 0 ∧
    -repair (8*m+1) 0 ≤ 2*(12*(m:ℚ))^3*magnitude (8*m) := by
  let n := 8*m
  let R := 12*(m:ℚ)
  have hr : 0≤R := by dsimp [R];positivity
  have hstep (k : ℕ) (hk : k<3) : magnitude (n+k+1) ≤ R*magnitude (n+k) :=
    (step_upper (by dsimp [n];omega : 4≤n+k)).trans
      (mul_le_mul_of_nonneg_right (show ((n+k:ℕ):ℚ)+2 ≤ R by
        dsimp [R,n];exact_mod_cast (show 8*m+k+2 ≤ 12*m by omega)) (abs_nonneg _))
  have ho (k : ℕ) : magnitude (2*k+1) = -expForm (2*k+1) 0 :=
    abs_of_nonpos ((alternating_growth k).2.trans (neg_nonpos.mpr (Nat.cast_nonneg _)))
  have he : -repair (8*m+1) 0 = magnitude (n+1)+magnitude (n+3) := by
    simp only [repair,powerForm,Pi.add_apply,arc_coefficient_zero,add_zero]
    rw [show n+1=2*(4*m)+1 by dsimp [n];omega,show n+3=2*(4*m+1)+1 by dsimp [n];omega,ho,ho]
    rw [show 2*(4*m)+1=8*m+1 by omega,show 2*(4*m+1)+1=8*m+1+2 by omega]
    ring
  have h₁ : magnitude (n+1) ≤ R*magnitude n := by simpa using hstep 0 (by decide)
  have h₂ : magnitude (n+2) ≤ R*(R*magnitude n) :=
    (hstep 1 (by decide)).trans (mul_le_mul_of_nonneg_left h₁ hr)
  have h₃ := (hstep 2 (by decide)).trans (mul_le_mul_of_nonneg_left h₂ hr)
  have hpos : 0≤magnitude (n+1) := abs_nonneg _
  have hg := iterated_growth (n := n+1) (by dsimp [n];omega) 2
  have hlow := weighted_growth (r:=n) (j:=n) (by dsimp [n];omega) le_rfl 3
  change (n:ℚ)^3 * magnitude n ≤ magnitude (n+3) at hlow
  have hncast : (n:ℚ)=8*(m:ℚ) := by simp [n]
  rw [hncast] at hlow
  rw [he]
  change _ ≤ _ ∧ _ ≤ 2*R^3*magnitude n
  constructor <;> linarith only [hlow,hpos,hg,h₃]


theorem double_sign_margin {m : ℕ} (hm : 0<m) : 2*(4:ℚ)^m ≤ magnitude (8*m) := by
  have he : (2:ℚ) ≤ magnitude (6*m) := by
    have hg := (alternating_growth (3*m)).1
    rw [show 2*(3*m)=6*m by omega] at hg
    have h : (2:ℚ)≤(3*m:ℕ) := by exact_mod_cast (show 2≤3*m by omega)
    exact h.trans (hg.trans (le_abs_self _))
  have hg := iterated_growth (n := 6*m) (by omega) (2*m)
  rw [show 6*m+2*m=8*m by omega,pow_mul] at hg
  norm_num at hg
  linarith only [hg,mul_le_mul_of_nonneg_left he (show 0≤(4:ℚ)^m by positivity)]


/-- The exact rational repair weight has order 4⁻ᵐ/m³, with uniform rational constants. -/
theorem weight_scale {m : ℕ} (hm : 0<m) :
    (1:ℚ)/6912 ≤ weight m * ((4:ℚ)^m*(m:ℚ)^3) ∧
    weight m * ((4:ℚ)^m*(m:ℚ)^3) ≤ 1/128 := by
  let D := magnitude (8*m)
  let X := (4:ℚ)^m
  let H := -repair (8*m+1) 0
  let T := weight m
  let S := seed m 0
  let u := (-1:ℚ)^m
  let r := (m:ℚ)^3
  have hD : 0<D := lt_of_lt_of_le zero_lt_one (growth (show 4≤8*m by omega)).1
  have hX : 0≤X := by dsimp [X];positivity
  have hT : 0≤T := (weight_bounds hm).1.le
  have hscale := repair_scale hm
  have hl : 512*r*D ≤ H := by
    have h : (8*(m:ℚ))^3*D≤H := hscale.1
    dsimp only [r]
    linarith only [h]
  have hu : H ≤ 3456*r*D := by
    have h : H ≤ 2*(12*(m:ℚ))^3*D := hscale.2
    dsimp only [r]
    linarith only [h]
  have hlow : D≤X*S := PiEKernelSeedEnvelope.raw_seed_lower hm
  have hhigh : X*S≤3*D := PiEKernelSeedEnvelope.raw_seed_upper_three hm
  have hxD : 2*X≤D := double_sign_margin hm
  have huabs : |u|≤1 := (abs_neg_one_pow m).le
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp huabs).1 hX
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp huabs).2 hX
  have hmatch : T*H=S-u := by
    dsimp only [T,H,S,u]
    rw [mul_neg,(weight_bounds hm).2.2]
    ring
  have he := congrArg (fun z : ℚ => X*z) hmatch
  change X*(T*H) = X*(S-u) at he
  have hTX := mul_nonneg hT hX
  have hL := mul_le_mul_of_nonneg_left hl hTX
  have hU := mul_le_mul_of_nonneg_left hu hTX
  change 1/6912≤T*(X*r) ∧ T*(X*r)≤1/128
  constructor <;> apply (mul_le_mul_iff_left₀ hD).mp <;>
    linarith only [hL,hU,hlow,hhigh,he,hxD,h₁,h₂,hD]


/-- The denominator of the correction weight before adding it to the seed. -/
theorem weight_den_lower {m : ℕ} (hm : 0<m) :
    128*4^m*m^3 ≤ (weight m).den := by
  let t := weight m
  let X := (4:ℚ)^m*(m:ℚ)^3
  have hd : (0:ℚ)<t.den := by exact_mod_cast t.den_pos
  have he : (t.num:ℚ)=t*t.den := (div_eq_iff hd.ne').mp (Rat.num_div_den t)
  have hnum : 0<t.num := by
    exact_mod_cast (show (0:ℚ)<t.num by rw [he]; exact mul_pos (weight_bounds hm).1 hd)
  have hnum' : (1:ℚ)≤t.num := by exact_mod_cast (show (1:ℤ)≤t.num by omega)
  have hx : 0≤X := by dsimp [X];positivity
  have h := mul_le_mul_of_nonneg_right (show t*X≤1/128 from (weight_scale hm).2) hd.le
  have h1 := mul_le_mul_of_nonneg_right hnum' hx
  rw [he] at h1
  have hout : 128*X ≤ (t.den:ℚ) := by linarith only [h,h1]
  dsimp only [X] at hout
  rw [Nat.mul_assoc]
  exact_mod_cast hout


end PiEKernelWeightScale
