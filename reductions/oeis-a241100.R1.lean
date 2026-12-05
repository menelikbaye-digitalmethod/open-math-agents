import OMAStatements.S_oeis_a241100
import Mathlib

/-! # Reduction oeis-a241100.R1 - least n-digit prime with n-1 equal digits

The conjecture (C. Wu): whenever `p` is the least prime with `n` decimal digits
and at least `n - 1` identical digits, the digit `1` occurs at least `n - 1`
times in `p`. The statement quantifies over every `p` that is a least element
of the candidate set; a least element of a set of naturals is unique, so the
claim is pinned on one element. Split:

* `H1` : some least element of the candidate set already has at least `n - 1`
  digits `1` - the full content of the conjecture, existentially pinned (it
  also asserts the candidate set has a least element).
* `H2` : two least elements of the candidate set coincide - provable: each
  minimality clause forbids strict inequality in both directions. -/

namespace OMA.R_oeis_a241100_R1

/-- A least candidate exists and is `1`-heavy. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ,
    IsLeast {q : ℕ | OMA.S_oeis_a241100.IsCandidate n q} p ∧
      n - 1 ≤ (Nat.digits 10 p).count 1

/-- The least element of the candidate set is unique. -/
def H2 : Prop :=
  ∀ n p q : ℕ, IsLeast {r : ℕ | OMA.S_oeis_a241100.IsCandidate n r} p →
    IsLeast {r : ℕ | OMA.S_oeis_a241100.IsCandidate n r} q → p = q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241100.main := by
  intro h1 h2 n p hn hp
  obtain ⟨q, hqL, hqc⟩ := h1 n hn
  rw [h2 n p q hp hqL]
  exact hqc

end OMA.R_oeis_a241100_R1
