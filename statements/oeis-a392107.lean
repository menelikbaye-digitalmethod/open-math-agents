import Mathlib

/-!
# A392107: First occurrences of binary words in the prime residues modulo 3

Source: https://oeis.org/A392107
The entry asks: Conjecture: every positive integer occurs infinitely many times.
The list of example indices following the conjecture is left out.
Both positions and word indices start at one. Dropping the leading bit of n+1
lists binary words by length and then lexicographically, with digits relabelled 1 and 2.
The fiber at k consists exactly of the indices whose first match is at k.
The source had no accepted answer on 2026-11-29 UTC. The answer and proof are this
submission's own.
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a392107

def word (n : ℕ) : List ℕ :=
  ((Nat.digits 2 (n + 1)).reverse.drop 1).map (fun d => d + 1)

def occursAt (n s : ℕ) : Prop :=
  0 < s ∧ word n ≠ [] ∧ ∀ i : Fin (word n).length,
    (word n).get i = Nat.nth Nat.Prime (s - 1 + i.val) % 3

def firstAt (n s : ℕ) : Prop :=
  occursAt n s ∧ ∀ t < s, ¬ occursAt n t

theorem main : ∀ k : ℕ, 0 < k → Set.Infinite {n : ℕ | 0 < n ∧ firstAt n k} := by
  sorry

end OMA.S_oeis_a392107
