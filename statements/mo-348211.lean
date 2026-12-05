import Mathlib

/-!
# A conjecture on the cardinality of minimal mediated sequences

Source: https://mathoverflow.net/questions/348211
Credit: @JeremyDevs

Question (MathOverflow 348211, 2019). For a sequence of integers `A = {0, q_1, ..., q_m, p}`
(arranged from small to large), if every `q_i` is an average of two distinct numbers in `A`, then
`A` is called a mediated sequence (example: `{0, 2, 4, 5, 8, 11}`). For a fixed `p` and an
integer `0 < q < p`, a minimal mediated sequence containing `q` is a mediated sequence containing
`q` with the least number of elements; denote this number of elements by `N(q/p)`. One can show
`N(1/p) = ⌈log_2 p⌉ + 2`. Conjecture: if `(q, p) = 1`, then `N(q/p) = ⌈log_2 p⌉ + 2`.

`main` states the conjecture.

Conventions:
* A mediated sequence with endpoints `0` and `p` is a `Finset ℤ` containing `0` and `p`, with all
  elements in `[0, p]`, such that every element other than `0` and `p` is the average of two
  distinct elements (`y + z = 2 * x` with `y ≠ z`).
* `N(q/p)` being `⌈log_2 p⌉ + 2` is stated with `IsLeast` on the set of possible cardinalities;
  `⌈log_2 p⌉` is `Nat.clog 2 p`.
-/

namespace OMA.S_mo_348211

/-- `A` is a mediated sequence with endpoints `0` and `p`. -/
def Mediated (p : ℤ) (A : Finset ℤ) : Prop :=
  0 ∈ A ∧ p ∈ A ∧ (∀ x ∈ A, 0 ≤ x ∧ x ≤ p) ∧
    ∀ x ∈ A, x ≠ 0 → x ≠ p → ∃ y ∈ A, ∃ z ∈ A, y ≠ z ∧ y + z = 2 * x

/-- For coprime `0 < q < p`, the least number of elements of a mediated sequence with endpoints
`0` and `p` containing `q` is `⌈log_2 p⌉ + 2`. -/
theorem main : ∀ p q : ℕ, 0 < q → q < p → Nat.Coprime q p →
    IsLeast {c : ℕ | ∃ A : Finset ℤ, Mediated p A ∧ (q : ℤ) ∈ A ∧ A.card = c}
      (Nat.clog 2 p + 2) := by
  sorry

end OMA.S_mo_348211
