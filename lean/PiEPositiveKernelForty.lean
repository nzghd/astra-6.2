import PiEBernsteinMoments

/-! Six positive integral coefficients certify a degree-40 Bernstein mixture after primitive reduction. -/

namespace PiEPositiveKernelForty

open Finset PiEBernsteinMoments PiEPositiveKernelMixture

def exponents : Fin 6 → ℕ := ![16,19,21,15,17,20]
def weights : Fin 6 → ℕ := ![1175778152938543059559144662666483926541750770236304584458888462615928936946672673121266557182038745,
  436695289888287883690007116344063919669369764035474008021680004192007800961135471507872169319202510,
  873390579776575767380014232688127839338739528070948016043360008384015601922270943015744338638405020,
  1274558263526743936480836421753715061692158400902664595707250318931457036502988918334107566561856248,
  2549116527053487872961672843507430123384316801805329191414500637862914073005977836668215133123712496,
  4192361599226511456629669499552112348379044857400963986121874367945184645699568044334724474829310016]
def commonFactor : ℕ := 866338868158297020891663474986005791022732547353952283540634077250307047412151468469681090560000

def coordinates : Form := ∑ i : Fin 6, (weights i:ℚ) • bernsteinForm (exponents i) (40-exponents i)
noncomputable def polynomial (x : ℝ) :=
  ∑ i : Fin 6, (weights i:ℝ)*(x^(exponents i)*(1-x)^(40-exponents i))

theorem positive {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < polynomial x := by
  have h (i : Fin 6) : 0 < weights i := by fin_cases i <;> decide
  apply Finset.sum_pos
  · intro i _
    exact mul_pos (by exact_mod_cast h i) (mul_pos (pow_pos hx.1 _) (pow_pos (sub_pos.mpr hx.2) _))
  · exact univ_nonempty

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem coordinates_exact : coordinates =
    ![-10416040*(commonFactor:ℚ),-10416040*(commonFactor:ℚ),0,61036687*(commonFactor:ℚ)] := by
  funext i
  fin_cases i <;> decide +kernel

theorem primitive_integral : (∫ x in (0:ℝ)..1, polynomial x*density x)/(commonFactor:ℝ) =
    61036687-10416040*(Real.pi+Real.exp 1) := by
  have h := mixture_moment (fun i => (weights i:ℚ)) exponents (fun i => 40-exponents i)
  change _ = evaluate coordinates at h
  push_cast at h
  unfold polynomial
  rw [h,coordinates_exact]
  have hf : (commonFactor:ℝ)≠0 := by norm_num [commonFactor]
  simp [evaluate]
  field_simp
  ring

theorem primitive_bounds : Nat.Coprime 10416040 61036687 ∧
    (164:ℝ)/10^10 < (∫ x in (0:ℝ)..1, polynomial x*density x)/(commonFactor:ℝ) ∧
    (∫ x in (0:ℝ)..1, polynomial x*density x)/(commonFactor:ℝ) < (166:ℝ)/10^10 := by
  rw [primitive_integral]
  refine ⟨by decide,?_⟩
  obtain ⟨hl,hu⟩ := PiERationalBounds.decimal_bounds
  constructor <;> linarith only [hl,hu]

end PiEPositiveKernelForty
