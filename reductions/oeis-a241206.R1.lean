import OMAStatements.S_oeis_a241206
import Mathlib

/-! # Reduction oeis-a241206.R1 - greatest n-digit prime with n-1 equal digits

The conjecture (C. Wu): whenever `p` is the greatest prime with `n` decimal
digits and at least `n - 1` identical digits, the digit `9` occurs at least
`n - 1` times in `p` and the digit `0` does not occur. The statement quantifies
over every `p` that is a greatest element of the candidate set; a greatest
element of a set of naturals is unique, so the claim is pinned on one element.
Split:

* `H1` : some greatest element of the candidate set already has at least
  `n - 1` digits `9` and no digit `0` - the full content of the conjecture,
  existentially pinned (it also asserts the candidate set has a greatest
  element).
* `H2` : two greatest elements of the candidate set coincide - provable: each
  maximality clause gives `p ≤ q` and `q ≤ p`. -/

namespace OMA.R_oeis_a241206_R1

/-- A greatest candidate exists and is `9`-heavy with no `0` digit. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ,
    IsGreatest {q : ℕ | OMA.S_oeis_a241206.IsCandidate n q} p ∧
      n - 1 ≤ (Nat.digits 10 p).count 9 ∧ 0 ∉ Nat.digits 10 p

/-- The greatest element of the candidate set is unique. -/
def H2 : Prop :=
  ∀ n p q : ℕ, IsGreatest {r : ℕ | OMA.S_oeis_a241206.IsCandidate n r} p →
    IsGreatest {r : ℕ | OMA.S_oeis_a241206.IsCandidate n r} q → p = q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241206.main := by
  intro h1 h2 n p hn hp
  obtain ⟨q, hqG, hq9, hq0⟩ := h1 n hn
  rw [h2 n p q hp hqG]
  exact ⟨hq9, hq0⟩

end OMA.R_oeis_a241206_R1
