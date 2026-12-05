import Mathlib

/-!
# A090469: least (distinct) composite k with k + n, ..., k + n*n all composite

Source: https://oeis.org/A090469
Credit: @trnorga

The entry (offset 1) defines a greedy sequence: a(n) is the least composite number k which is not
used by an earlier term, such that the n numbers k + n, k + 2n, ..., k + n*n are all composite.
Distinctness is essential to the data: a(4) = 10 and not 6, because 4 and 6 are already taken by
a(2) and a(3), although 6 + 4j is composite for j = 1..4.

David Wasserman's comment (Nov 08 2005) carries two conjectures.

1. For n > 1, a(n) is the least composite k not already used such that gcd(n, k) > 1. This says
   that for the greedy sequence the composite-progression condition can be replaced by a
   coprimality condition, which would give a much cheaper description of the sequence.
2. For any prime p > 5, a(p) = 2p.

Conjecture 2 is the sharp single claim stated as `main` below; conjecture 1 is recorded here as a
remark instead of being folded in, so that the target stays one claim. Note that a(p) <= 2p holds
immediately, since 2p is composite and 2p + jp = (2 + j)p is composite for every j >= 1, so `main`
says exactly that no smaller composite k with the same property avoids the earlier terms.
-/

namespace OMA.S_oeis_a090469

/-- `k` is composite: at least 2 and not prime. -/
abbrev IsComposite (k : ℕ) : Prop := 2 ≤ k ∧ ¬ k.Prime

/-- The admissibility condition on a candidate term: `k` is composite and each of the `n` numbers
`k + j * n` with `1 <= j <= n` is composite. -/
abbrev Good (n k : ℕ) : Prop :=
  IsComposite k ∧ ∀ j ∈ Finset.Icc 1 n, IsComposite (k + j * n)

/-- The next term: the least admissible `k` that is not already used. The set is nonempty, so `sInf`
is its least element. -/
noncomputable def nextTerm (n : ℕ) (previous : List ℕ) : ℕ :=
  sInf {k : ℕ | Good n k ∧ k ∉ previous}

/-- The first `n` terms of the sequence, the most recent one first. -/
noncomputable def history : ℕ → List ℕ
  | 0 => []
  | n + 1 => nextTerm (n + 1) (history n) :: history n

/-- The sequence, where `a n` is the term of index `n` for `n >= 1` (the offset is 1; `a 0 = 0` is
padding). -/
noncomputable def a (n : ℕ) : ℕ := (history n).headD 0

/-- Conjecture (David Wasserman, Nov 08 2005): for every prime `p > 5`, `a p = 2 * p`. -/
theorem main : ∀ p : ℕ, p.Prime → 5 < p → a p = 2 * p := by
  sorry

end OMA.S_oeis_a090469
