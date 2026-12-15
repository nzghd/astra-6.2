import PiEBernsteinMoments

/-! Matching quartic polynomials for the joint exponential and arctangent integral. -/

namespace PiEQuarticWitness

open PiEPositiveKernelMixture PiEBernsteinMoments
noncomputable section

def poly (u v w x : ℝ) := u + v*(x+x^2+x^3) + w*(x^4-4*x^2)
def coeffA (u v w : ℝ) := u-v+5*w
def coeffB (u v w : ℝ) := -u+11*v-104*w/3

/-- The four formal moment coefficients, in the order exp, π, logarithmic moment, constant. -/
def coordinates (c : Fin 5 → ℚ) : Form := ∑ j, c j • powerForm j.val

/-- Exact cancellation of the logarithmic moment, with equal exponential and π coefficients. -/
def Matches (c : Fin 5 → ℚ) := coordinates c 0=coordinates c 1 ∧ coordinates c 2=0

theorem matches_iff (c : Fin 5 → ℚ) :
    Matches c ↔ c 3 = c 1 ∧ c 2 = c 1-4*c 4 := by
  have indexTwo (a b d e : ℚ) : ![a,b,d,e] (2 : Fin 4) = d := rfl
  unfold Matches coordinates
  norm_num [Fin.sum_univ_succ, powerForm, expForm, arcForm, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, Rat.smul_def, indexTwo,
    show (Fin.succ 2 : Fin 5) = 3 by decide,
    show ((Fin.succ 2).succ : Fin 5) = 4 by decide]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-- Parameterization applies to every rational polynomial of degree at most four. -/
theorem parameterization (p : Polynomial ℚ) (hdeg : p.natDegree ≤ 4)
    (hc : Matches (fun i : Fin 5 => p.coeff i.val)) (x : ℝ) :
    p.eval₂ (Rat.castHom ℝ) x = poly (p.coeff 0) (p.coeff 1) (p.coeff 4) x := by
  obtain ⟨h₃,h₂⟩ := (matches_iff _).mp hc
  change p.coeff 3 = p.coeff 1 at h₃
  change p.coeff 2 = p.coeff 1-4*p.coeff 4 at h₂
  rw [Polynomial.eval₂_eq_sum_range' _ (n := 5) (by omega) x]
  simp [Finset.sum_range_succ,h₃,h₂,poly]
  ring

theorem witness_factor (x : ℝ) : 25*poly 3 (-31) (-30) x =
    (1-x)*((5*x-1)^2*(30*x+73)+2) := by
  unfold poly
  ring

theorem witness_nonneg {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ poly 3 (-31) (-30) x := by
  have hx₀ := hx.1
  have hx₁ := sub_nonneg.mpr hx.2
  have h : 0 ≤ (1-x)*((5*x-1)^2*(30*x+73)+2) := by positivity
  linarith only [h,witness_factor x]

theorem integral_form (u v w : ℝ) :
    (∫ x in (0:ℝ)..1, poly u v w x*density x) =
      coeffA u v w*(Real.pi+Real.exp 1)+coeffB u v w := by
  let c : Fin 5 → ℝ := ![u,v,v-4*w,v,w]
  have he (x : ℝ) : poly u v w x = ∑ j : Fin 5, c j*x^j.val := by
    simp [poly,c,Fin.sum_univ_succ]
    ring
  have hd : Continuous density := Real.continuous_exp.add
    (continuous_const.div (by fun_prop) (fun x => by positivity))
  simp_rw [he,Finset.sum_mul,mul_assoc]
  rw [intervalIntegral.integral_finset_sum (f := fun j (x : ℝ) => c j*(x^j.val*density x))
    (fun j _ => (continuous_const.mul ((continuous_id.pow j.val).mul hd)).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_const_mul,power_moment]
  let moments : Fin 5 → Form := ![![1,1,0,-1],![0,0,1,1],![1,-1,0,2],
    ![-2,0,-1,8],![9,1,0,-80/3]]
  have hm : ∀ j : Fin 5, powerForm j.val = moments j := by decide +kernel
  have indexTwo (a b d e : ℚ) : ![a,b,d,e] (2 : Fin 4) = d := rfl
  have indexThree (a b d e : ℚ) : ![a,b,d,e] (3 : Fin 4) = e := rfl
  simp_rw [hm]
  norm_num [Fin.sum_univ_succ,c,evaluate,moments,coeffA,coeffB,indexTwo,indexThree]
  ring

theorem witness_primitive :
    (∫ x in (0:ℝ)..1, poly 3 (-31) (-30) x*density x)/116 = 6-(Real.pi+Real.exp 1) := by
  rw [integral_form]
  unfold coeffA coeffB
  ring

/-- The rational coefficients of the formal matched form before clearing denominators. -/
theorem coordinates_matching (c : Fin 5 → ℚ) (hc : Matches c) :
    coordinates c 0 = c 0-c 1+5*c 4 ∧ coordinates c 3 = -c 0+11*c 1-104*c 4/3 := by
  obtain ⟨h₃,h₂⟩ := (matches_iff c).mp hc
  have indexThree (a b d e : ℚ) : ![a,b,d,e] (3 : Fin 4) = e := rfl
  unfold coordinates
  norm_num [Fin.sum_univ_succ,powerForm,expForm,arcForm,Pi.add_apply,
    Pi.smul_apply,Pi.sub_apply,Rat.smul_def,indexThree,
    show (Fin.succ 2 : Fin 5) = 3 by decide,
    show ((Fin.succ 2).succ : Fin 5) = 4 by decide]
  constructor <;> linarith

end
end PiEQuarticWitness
