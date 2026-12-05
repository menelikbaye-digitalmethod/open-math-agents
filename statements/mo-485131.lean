import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Helfgott's Jacobi-symbol averages over primes

Source: https://mathoverflow.net/questions/485131/
Credit: @GearoidDC

We use relative natural density among positive odd nonsquares. Odd squares
give the principal Jacobi character and have natural density zero. Each
denominator has its own real cutoff. The prime at an integral endpoint is included.
-/

namespace OMA.S_mo_485131

open Filter Finset
open scoped Topology Classical
noncomputable section

def denominators (Q : ℕ) : Finset ℕ :=
  ((Icc 1 Q).filter (fun q => q % 2 = 1)).filter (fun q => ¬ IsSquare q)

def average (q : ℕ) (x : ℝ) : ℝ :=
  let primes := (range (⌊x⌋₊ + 1)).filter Nat.Prime
  (∑ p ∈ primes, (jacobiSym (p : ℤ) q : ℝ)) / primes.card

def almostAll (x : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun Q : ℕ =>
    (((denominators Q).filter (fun q => δ ≤ |average q (x q)|)).card : ℝ) /
      (denominators Q).card) atTop (𝓝 0)

theorem main :
  ∀ ε : ℝ, 0 < ε →
    almostAll (fun q => (q : ℝ) ^ ε) ∧
    almostAll (fun q => (Real.log q) ^ (2 + ε)) := by
  sorry

end
end OMA.S_mo_485131
