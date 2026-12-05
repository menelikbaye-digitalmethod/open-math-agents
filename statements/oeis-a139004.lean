import Mathlib

/-!
# A139004: Number of operations A000142 (i.e., x!) or A000196 (i.e., floor(sqrt(x))) needed to get n, starting with 4.

Source: https://oeis.org/A139004
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A139004 (M. F. Hasler, Apr 09 2008): Knuth conjectured
that any number can be obtained in this way, starting from 4.

Conventions:
* The sequence has offset 1 (data 2, 1, 10, 0, 7, 11, 24, 27, 29, 9, 36, 40, ...).
* The numbers obtainable from 4 are the smallest set `Reach` containing 4 and closed under x -> x!
  (`Nat.factorial`) and x -> floor(sqrt(x)) (`Nat.sqrt`), written as an inductive predicate. `Any
  number` means every positive integer n (the offset is 1).
-/

namespace OMA.S_oeis_a139004

/-- The numbers obtainable from 4 by x -> x! and x -> floor(sqrt(x)). -/
inductive Reach : ℕ → Prop
  | start : Reach 4
  | fact {x : ℕ} : Reach x → Reach x.factorial
  | sqrt {x : ℕ} : Reach x → Reach (Nat.sqrt x)

/-- The conjecture recorded in A139004. -/
theorem main : ∀ n : ℕ, 1 ≤ n → Reach n := by
  sorry

end OMA.S_oeis_a139004
