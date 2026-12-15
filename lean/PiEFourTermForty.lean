import PiEBernsteinMoments

namespace PiEFourTermForty
open PiEBernsteinMoments

def indices : Fin 4 → ℕ := ![13,14,15,20]
def coeff : Fin 4 → ℕ := ![108596568682719943365868602107545401139681488880542058,
  1293866596271593526846925974980080897398296724393880441,
  2370540055177747166962114745745070992517230471026676766,
  1312421150841234181385834898480930580984799088601629400]
def scale : ℕ := 975805414900541321035894768659804664166299238400000
def output : Form := ∑ k : Fin 4, (coeff k:ℚ) • bernsteinForm (indices k) (40-indices k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem four_terms : 0 < scale ∧ (∀ k, 0 < coeff k) ∧
    output = ![-10416040*(scale:ℚ),-10416040*(scale:ℚ),0,61036687*(scale:ℚ)] := by
  refine ⟨by decide,by decide,?_⟩
  funext k
  fin_cases k <;> decide +kernel

end PiEFourTermForty

#print axioms PiEFourTermForty.four_terms
