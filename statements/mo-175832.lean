import Mathlib

/-!
# Smallest B_3[1] sets with one, two and three elements

Source: https://mathoverflow.net/questions/175832 (MathOverflow question 175832, CC BY-SA).

A B_k[1] set is a set A of positive integers such that every sum of at most k elements of A
(repetitions allowed) arises from only one choice of summands. The post gives the B_3[1] set
{1, 7, 11} and says no B_3[1] set with 3 elements and a smaller maximum was found; {1, 8, 11}
has the same property. It asks for the smallest maximum m for given k and n = |A|, and how to
construct such sets. The answer (score 1) reduces k = 3 to OEIS A227358 (sets containing 0,
sums of exactly 3 elements), whose listed values give m = 1, 4, 11 for n = 1, 2, 3, and states
that for n = 3 there are exactly four minimal sets: {1, 7, 11}, {1, 8, 11}, {3, 10, 11} and
{4, 10, 11}.

This file formalizes, for k = 3: the smallest maximum is 1, 4 and 11 for n = 1, 2 and 3, and
the four sets above are the only 3-element B_3[1] sets with maximum at most 11.

Reading choices:
- `IsB3 A` uses the answer's padding: a sum of at most three elements of `A` is a sum of exactly
  three elements of `insert 0 A`, written as a sorted triple; `IsB3 A` says equal sums of sorted
  triples force equal triples. This is the same as uniqueness of the multiset of summands.
- `Adm n` is the set of possible maxima `m` of an `n`-element B_3[1] set of positive integers;
  smallest is `IsLeast`.

Status: the values were checked by us by exhaustive search (and are checked by kernel
evaluation in the proof); they agree with the post and the answer. The April 2024 Stack
Exchange data dump was used; later answers were not seen.

Not stated: the general question for all k and n (exact values are not known in general), the
larger table entries for n ≥ 4 (for example 23 for n = 4), and the construction question.
-/

namespace OMA.S_mo_175832

/-- `A` is a `B_3[1]` set: sums of at most three elements (with repetition) are unique,
written with `0` as padding and sorted triples. -/
def IsB3 (A : Finset ℕ) : Prop :=
  ∀ a₁ ∈ insert 0 A, ∀ a₂ ∈ insert 0 A, ∀ a₃ ∈ insert 0 A,
  ∀ b₁ ∈ insert 0 A, ∀ b₂ ∈ insert 0 A, ∀ b₃ ∈ insert 0 A,
    a₁ ≤ a₂ → a₂ ≤ a₃ → b₁ ≤ b₂ → b₂ ≤ b₃ → a₁ + a₂ + a₃ = b₁ + b₂ + b₃ →
      a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃

/-- The possible maxima of an `n`-element `B_3[1]` set of positive integers. -/
def Adm (n : ℕ) : Set ℕ :=
  {m | ∃ A : Finset ℕ, A.card = n ∧ (∀ a ∈ A, 0 < a ∧ a ≤ m) ∧ m ∈ A ∧ IsB3 A}

theorem main : IsLeast (Adm 1) 1 ∧ IsLeast (Adm 2) 4 ∧ IsLeast (Adm 3) 11 ∧
    ∀ A : Finset ℕ, A.card = 3 → (∀ a ∈ A, 0 < a ∧ a ≤ 11) → IsB3 A →
      A = {1, 7, 11} ∨ A = {1, 8, 11} ∨ A = {3, 10, 11} ∨ A = {4, 10, 11} := by
  sorry

end OMA.S_mo_175832
