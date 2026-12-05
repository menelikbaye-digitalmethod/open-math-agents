import Mathlib

/-!
# OEIS A293273: smallest `k ≠ n` with `f(n) ∣ f(k)`, for Recamán's sequence `f`

Source: https://oeis.org/A293273
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the smallest positive `k ≠ n` such that `f(k)` is divisible by `f(n)`, where `f` is
Recamán's sequence A005132, or `0` if no such `k` exists (offset 1:
`2, 3, 8, 3, 9, 35, 43, 15, 20, 11, …`; e.g. `a(6) = 35`, since `f(35) = 78` is divisible by
`f(6) = 13`). The entry states the conjecture: `a(n) > 0` for all `n`.

Conventions:
* Recamán's sequence (A005132): `f(0) = 0` and, for `n ≥ 1`, `f(n) = f(n-1) - n` if that is
  nonnegative and not already in the sequence, otherwise `f(n) = f(n-1) + n`. Here `recamanRev n`
  is the list `[f(n), f(n-1), …, f(0)]`, built by this rule, and `recaman n` is its head.
* `a(n) > 0` means that such a `k` exists; the offset is 1, so `n ≥ 1`.
-/

namespace OMA.S_oeis_a293273

/-- The list `[f(n), f(n-1), …, f(0)]` of the first terms of Recamán's sequence, newest first. -/
def recamanRev : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let l := recamanRev n
    let p := l.headD 0
    if n + 1 ≤ p ∧ p - (n + 1) ∉ l then (p - (n + 1)) :: l else (p + (n + 1)) :: l

/-- Recamán's sequence A005132. -/
def recaman (n : ℕ) : ℕ :=
  (recamanRev n).headD 0

/-- The conjecture stated in the entry: for every `n ≥ 1` there is a positive `k ≠ n` with
`f(n) ∣ f(k)`, i.e. `a(n) > 0`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ k ≠ n ∧ recaman n ∣ recaman k := by
  sorry

end OMA.S_oeis_a293273
