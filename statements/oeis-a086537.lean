import Mathlib

/-!
A086537: Beginning with 1, the smallest number not yet seen such that every partial sum has a distinct prime signature.

Source: https://oeis.org/A086537
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Conjecture: this is a rearrangement of natural numbers (i.e., every natural number is a term).
-/

namespace OMA.S_oeis_a086537

noncomputable def primeSignature (n : ℕ) : Multiset ℕ :=
  n.factorization.support.val.map n.factorization

noncomputable def seqPair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
    let prevSum := (seqPair n).2
    let nextA := sInf {m : ℕ | 1 ≤ m ∧
      (∀ i : Fin (n + 1), (seqPair i.val).1 ≠ m) ∧
      (∀ i : Fin (n + 1), primeSignature (prevSum + m) ≠ primeSignature (seqPair i.val).2)}
    (nextA, prevSum + nextA)

noncomputable def a (n : ℕ) : ℕ := (seqPair n).1

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a086537
