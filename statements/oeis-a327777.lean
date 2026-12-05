import Mathlib

/-!
# A327777: Prime numbers whose binary indices have integer mean and integer geometric mean.

Source: https://oeis.org/A327777
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A327777 (Gus Wiseman, Sep 27 2019): Conjecture: This
sequence is infinite.

Conventions:
* The sequence has offset 1 (data 2, 257, 8519971, 36574494881, 140739702949921, 140773995710729,
  140774004099109, ...).
* A binary index of n is a position of a 1 in its reversed binary expansion, positions starting at
  1: the binary indices of n are the numbers i + 1 with `n.testBit i` (helper finset `B n`, taken
  among i < `Nat.size n`).
* The mean of the binary indices is an integer when their number divides their sum, and their
  geometric mean is an integer when their product is the k-th power of a natural number, k being
  their number.
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a327777

/-- The set of binary indices of n. -/
def B (n : ℕ) : Finset ℕ := ((Finset.range (Nat.size n)).filter (fun i => n.testBit i)).image (· + 1)

/-- p is a term of A327777. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ (B p).card ∣ ∑ b ∈ B p, b ∧ ∃ g : ℕ, g ^ (B p).card = ∏ b ∈ B p, b

/-- The conjecture recorded in A327777. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a327777
