import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Multiplicative partitions in terms of ordinary partition numbers

Source: https://mathoverflow.net/questions/459063
Credit: @davidNbreslauer

For each positive integer m, group divisors by their primitive base b, so that a
factor in that group has the form b^j. The formula sums over the possible total
exponents at these bases. The ordinary partition of the exponent at b specifies
the multiset of powers of b occurring in the factorization.

The corresponding primitive-monomial regrouping appears in the proof of
Proposition 3.4 in F. Vaccarino, The ring of multisymmetric functions (2005).
Kim and Hahn (1999) identify unordered factorizations with partitions of the
prime-exponent vector.
-/

namespace OMA.S_mo_459063

/-- A multiplicative partition is an unordered factorization with all factors at least two. -/
abbrev Factorizations (m : ℕ) :=
  {s : Multiset ℕ // (∀ d ∈ s, 2 ≤ d) ∧ s.prod = m}

/-- A primitive base is an integer at least two which is not a proper integer power. -/
def IsPrimitiveBase (b : ℕ) : Prop :=
  2 ≤ b ∧ ∀ a k : ℕ, 2 ≤ a → 2 ≤ k → a ^ k ≠ b

abbrev Base (m : ℕ) := {b : Fin (m + 1) // IsPrimitiveBase b.val}

open scoped Classical in
/-- Possible total exponents at the primitive bases in an unordered factorization of m. -/
abbrev Profiles (m : ℕ) :=
  {e : Base m → Fin (m + 1) // (∏ b : Base m, b.val.val ^ (e b).val) = m}

open scoped Classical in
theorem main : ∀ (m : ℕ), 1 ≤ m →
    Nat.card (Factorizations m) =
      ∑ e : Profiles m, ∏ b : Base m, Fintype.card (Nat.Partition (e.val b).val) := by
  sorry

end OMA.S_mo_459063
