import Mathlib

/-!
# A393273: Lexicographically earliest sequence of distinct prime numbers such that for any n > 0,
the bottom entry in the absolute difference triangle of the first n terms is different from 1.

Source: https://oeis.org/A393273
Credit: @Mingjaam

Gilbreath's conjecture (stated in the source's comments): for any n > 1, the bottom entry in
the absolute difference triangle of the first n prime numbers equals 1.

Reading used here: the first row is the list of the first n primes (2, 3, 5, ...); each following
row is the list of absolute differences of adjacent entries of the previous row; after n - 1
iterations a single entry remains, the bottom entry. Data check: the bottoms for n = 2..6 are
all 1.
-/

namespace OMA.S_oeis_a393273

/-- The list of absolute differences of adjacent entries. -/
def diffRow (l : List ℕ) : List ℕ :=
  List.zipWith (fun a b => if a ≥ b then a - b else b - a) l l.tail

/-- The bottom entry of the absolute difference triangle of the first n primes
(for n > 1 the final row has one entry; the default is never used in the theorem). -/
noncomputable def gilbreathBottom (n : ℕ) : ℕ :=
  (Nat.iterate diffRow (n - 1) ((List.range n).map (Nat.nth Nat.Prime))).head?.getD 0

theorem main : ∀ n : ℕ, 1 < n → gilbreathBottom n = 1 := by
  sorry

end OMA.S_oeis_a393273
