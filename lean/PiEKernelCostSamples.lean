import PiEKernelSeedSlope

/-! Exact costs after clearing the matched rational constant at depth 8m+1. -/

namespace PiEKernelCostSamples

open PiEBernsteinResidues PiEBernsteinCorrection

def depth (m : ℕ) := 8*m+1

def slope (m : ℕ) : ℚ := ((-1:ℚ)^m-seed m 0)/repair (depth m) 0

def constantTerm (m : ℕ) : ℚ := (seed m+slope m • repair (depth m)) 3

def denominator (m : ℕ) := (constantTerm m).den

/-- Integral of the seed and its repair without the positive density. -/
def mass (m : ℕ) : ℚ :=
  (((4*m).factorial:ℚ)^2)/(4^m*((8*m+1).factorial:ℚ))+
    slope m*(1/((depth m:ℚ)+1)+1/((depth m:ℚ)+3))

def cost (m : ℕ) : ℚ := (denominator m:ℚ)*mass m

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem sample_one : denominator 1 = 259316155 ∧
    cost 1 = 4398325/36 := by decide +kernel

theorem sample_two : denominator 2 = 202169084551095126465 ∧
    cost 2 = 1174345976377003563/2720 := by decide +kernel

theorem sample_three : denominator 3 = 3579745928690475857675633584710437040 ∧
    cost 3 = 31034450731815810971799351771417/80 := by decide +kernel

/-- The first ten primitive masses each exceed one hundred thousand. -/
theorem first_ten : ∀ j : Fin 10, 100000 < cost (j.val+1) := by decide +kernel

end PiEKernelCostSamples
