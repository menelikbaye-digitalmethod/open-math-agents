import Mathlib

/-!
# The probability that a random subposet contains a maximal chain

Source: https://mathoverflow.net/questions/283300
Credit: @marcusbuffett

The law w gives the probability of each subset. For independent inclusion with probability p, the probability of containing every element of a specified finite set S is p to the power |S|, including S empty. The formula sums over nonempty families of maximal chains.
-/

namespace OMA.S_mo_283300

open Finset

def containsAll {P : Type*} [Fintype P] [DecidableEq P] (s : Finset P) : Finset (Finset P) :=
  univ.filter (fun q => s ⊆ q)

noncomputable def chains (P : Type*) [PartialOrder P] [Fintype P] : Finset (Finset P) := by
  classical
  exact univ.filter (fun s : Finset P => IsMaxChain (· ≤ ·) (s : Set P))

theorem main : ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P],
    ∀ p : ℝ, 0 < p → p < 1 → ∀ w : Finset P → ℝ, (∀ q, 0 ≤ w q) →
    (∀ s : Finset P, (∑ q ∈ containsAll s, w q) = p ^ s.card) →
    (∑ q ∈ (chains P).biUnion containsAll, w q) =
      ∑ t : (chains P).powerset.filter (·.Nonempty),
        (-1 : ℝ) ^ (t.val.card + 1) * p ^ (t.val.biUnion id).card := by sorry

end OMA.S_mo_283300
