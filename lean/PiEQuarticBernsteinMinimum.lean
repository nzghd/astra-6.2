import PiEPositiveKernelCone

/-! The minimum primitive positive form in the cone of nonnegative degree-four
Bernstein coefficients. All matching constraints refer to the four exact moments. -/

namespace PiEQuarticBernsteinMinimum

open PiEBernsteinMoments PiEPositiveKernelCone

def coordinates (w : Fin 5 → ℚ) : Form :=
  ∑ i, w i • bernsteinForm i.val (4-i.val)

def Realizable (a b : ℚ) : Prop :=
  ∃ w : Fin 5 → ℚ, (∀ i, 0 ≤ w i) ∧ coordinates w = matching a b

def column : Fin 5 → Form := ![
  ![24,-4,0,-155/3], ![-18,2,-2,137/3], ![14,0,2,-122/3],
  ![-11,-1,-1,104/3], ![9,1,0,-80/3]]

theorem column_exact (j : Fin 5) : bernsteinForm j.val (4-j.val) = column j := by
  fin_cases j <;> funext i <;> fin_cases i <;> decide +kernel

/-- Supporting inequalities for the image of the cone. -/
theorem supporting_bounds {a b : ℚ} (h : Realizable a b) :
    0 ≤ 60*a+11*b ∧ 0 ≤ 739*a+120*b := by
  obtain ⟨w, hw, hm⟩ := h
  have he := congrFun hm 0
  have hp := congrFun hm 1
  have hl := congrFun hm 2
  have hc := congrFun hm 3
  have indexTwo (x y z t : ℚ) : ![x,y,z,t] (2:Fin 4) = z := rfl
  have indexThree (x y z t : ℚ) : ![x,y,z,t] (3:Fin 4) = t := rfl
  norm_num [indexTwo, indexThree, show (Fin.succ 2 : Fin 5) = 3 by decide,
    show ((Fin.succ 2).succ : Fin 5) = 4 by decide, coordinates, Fin.sum_univ_succ, column_exact, column, matching,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he hp hl hc
  constructor <;> linarith only [he, hp, hl, hc, hw 0, hw 1, hw 2, hw 3, hw 4]

/-- Every integer pair in the supporting wedge with positive value is bounded below by π+e−5. -/
theorem integer_lower_bound (a b : ℤ) (h₁ : 0 ≤ 60*a+11*b)
    (h₂ : 0 ≤ 739*a+120*b) (hpos : 0 < (a:ℝ)*(Real.pi+Real.exp 1)+b) :
    Real.pi+Real.exp 1-5 ≤ (a:ℝ)*(Real.pi+Real.exp 1)+b := by
  let s : ℝ := Real.pi+Real.exp 1
  change 0 < (a:ℝ)*s+b at hpos
  change s-5 ≤ (a:ℝ)*s+b
  obtain ⟨ls,us⟩ := PiERationalBounds.decimal_bounds
  change _ < s at ls
  change s < _ at us
  have lq : 0 ≤ 60*(a:ℝ)+11*(b:ℝ) := by exact_mod_cast h₁
  have uq : 0 ≤ 739*(a:ℝ)+120*(b:ℝ) := by exact_mod_cast h₂
  by_cases hp : 3 ≤ a
  · have ar : (3:ℝ) ≤ a := by exact_mod_cast hp
    have hs : (0:ℝ) ≤ s-60/11 := by linarith
    nlinarith only [lq, mul_nonneg (sub_nonneg.mpr ar) hs, ls]
  by_cases hn : a ≤ -3
  · have ar : (a:ℝ) ≤ -3 := by exact_mod_cast hn
    have hs : (0:ℝ) ≤ 739/120-s := by linarith
    nlinarith only [uq, mul_nonneg (sub_nonneg.mpr ar) hs, us]
  have al : -2 ≤ a := by omega
  have au : a ≤ 2 := by omega
  interval_cases a
  · have hb : 13 ≤ b := by omega
    have hr : (13:ℝ) ≤ b := by exact_mod_cast hb
    norm_num at *
    linarith
  · have hb : 7 ≤ b := by omega
    have hr : (7:ℝ) ≤ b := by exact_mod_cast hb
    norm_num at *
    linarith
  · have hbr : (0:ℝ) < b := by simpa using hpos
    have hbpos : 0 < b := by exact_mod_cast hbr
    have hb : 1 ≤ b := by omega
    have hr : (1:ℝ) ≤ b := by exact_mod_cast hb
    norm_num at *
    linarith
  · have hb : -5 ≤ b := by omega
    have hr : (-5:ℝ) ≤ b := by exact_mod_cast hb
    norm_num at *
    linarith
  · have hb : -10 ≤ b := by omega
    have hr : (-10:ℝ) ≤ b := by exact_mod_cast hb
    norm_num at *
    linarith

/-- Clearing denominators and reducing the pair amounts to scaling the rational weights. -/
theorem realizable_scale {a b c : ℚ} (h : Realizable a b) (hc : 0 ≤ c) :
    Realizable (c*a) (c*b) := by
  obtain ⟨w,hw,hm⟩ := h
  refine ⟨fun i => c*w i, fun i => mul_nonneg hc (hw i), ?_⟩
  have he : coordinates (fun i => c*w i) = c • coordinates w := by
    simp [coordinates, Finset.smul_sum, mul_smul]
  rw [he, hm, matching_scale]

theorem attaining_pair : Realizable 1 (-5) := by
  refine ⟨![(1:ℚ)/22,13/22,18/22,10/22,10/22], ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · funext i
    fin_cases i <;> decide +kernel

/-- The matching coordinates determine the integral for these same weights. -/
theorem integral_of_matching {w : Fin 5 → ℚ} {a b : ℚ} (h : coordinates w = matching a b) :
    (∫ x in (0:ℝ)..1, (∑ i : Fin 5, (w i:ℝ)*(x^i.val*(1-x)^(4-i.val)))*
      PiEPositiveKernelMixture.density x) = (a:ℝ)*(Real.pi+Real.exp 1)+b := by
  rw [mixture_moment]
  exact (congrArg evaluate h).trans (target_value a b)

/-- Primitive positive integer outputs attainable with nonnegative rational weights. -/
noncomputable def primitiveValues : Set ℝ :=
  {x | ∃ a b : ℤ, a.natAbs.Coprime b.natAbs ∧ Realizable a b ∧
    0 < x ∧ x = (a:ℝ)*(Real.pi+Real.exp 1)+b}

theorem minimum : IsLeast primitiveValues (Real.pi+Real.exp 1-5) := by
  constructor
  · refine ⟨1,-5,by decide,by simpa using attaining_pair,
      PiEPositiveKernelMixture.primitive_below_one.2.1,?_⟩
    norm_num
    ring
  · rintro x ⟨a,b,_,hw,hpos,rfl⟩
    obtain ⟨h₁,h₂⟩ := supporting_bounds hw
    exact integer_lower_bound a b (by exact_mod_cast h₁) (by exact_mod_cast h₂) hpos

end PiEQuarticBernsteinMinimum

