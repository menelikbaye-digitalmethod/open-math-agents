import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# A Poisson law for adjacent transpositions in involutions

Source: https://oeis.org/A217876 (David Callan, October 2012)
Credit: @NOELOO6

For a uniform involution on n points, count the cycles of the form
(i,i+1). The finite population is given by all permutations squaring
to the identity. Every point probability converges to the Poisson(1)
mass at that nonnegative integer.
-/
namespace OMA.S_oeis_a217876
open Finset Filter
open scoped Topology Classical
noncomputable section

abbrev Inv (n : ℕ) := {σ : Equiv.Perm (Fin n) // Function.Involutive σ}
def marks {n : ℕ} (σ : Inv n) : Finset ℕ := (range n).filter fun i =>
  ∃ x : Fin n, x.val=i ∧ (σ.1 x).val=i+1
def freq (n r : ℕ) := ((univ : Finset (Inv n)).filter fun σ => (marks σ).card=r).card

theorem main : ∀ r : ℕ, Tendsto (fun n : ℕ => (freq n r:ℝ)/(Nat.card (Inv n):ℝ))
    atTop (𝓝 (Real.exp (-1)/(r.factorial:ℝ))) := by
  sorry

end
end OMA.S_oeis_a217876
