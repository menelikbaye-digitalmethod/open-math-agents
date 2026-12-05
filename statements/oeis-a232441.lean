import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Jeffery's half-trace conjecture for the path graph
Source: https://oeis.org/A232441 and https://oeis.org/A198632
Credit: @NOELOO6

The graph has n−1 vertices. The second array counts every walk of
length 2k whose last vertex equals its first, with its starting vertex
specified. Natural division by two takes the floor in the conjecture.
-/
namespace OMA.S_oeis_a232441
open Finset SimpleGraph Real
noncomputable section

def cosineSum (n k : ℕ) : ℝ := 2^(2*k)*
  ∑ i∈range (n-n/2-1),cos (((i:ℝ)+1)*π/n)^(2*k)

def closedCount (d k : ℕ) := ∑ i : Fin d,
  Nat.card {w : (pathGraph d).Walk i i // w.length=2*k}

theorem main : ∀ n k : ℕ,3≤n → cosineSum n k=((closedCount (n-1) k/2:ℕ):ℝ) := by
  sorry

end
end OMA.S_oeis_a232441
