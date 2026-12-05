import FormalConjectures.OEIS.«247824»

-- Reduction OeisA247824.conjecture_1.R1 of Least m such that m + n divides prime(m) + prime(n) — conjecture 1
-- Credit: @johnbeard
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The range that has been searched, and the tail

`a n` is the least `m` with `(m + n) ∣ prime m + prime n`, and part (i) of the
conjecture is that such an `m` exists for every `n > 0`.

The OEIS entry A247824 records the searches. Sun verified the conjecture for `n`
up to `10 ^ 5` and found the maximum there, `a 79276 = 3141281384`; Chang Zhang
(a student of Nanjing Univ.) verified it for `n` up to `4 * 10 ^ 5`. The second
part of the conjecture, a bound `a n < n (n - 1)`, is false: the entry records
`a 1322164 = 2636932401176 > 1322164 * 1322163` (Khai-Hoan Nguyen-Dang, Oct 2026).
Only part (i) is split here.

* `H1`: `a n` exists for `0 < n ≤ 400000`, the largest searched range in the
  entry. A finite check: one `m` per `n` and a divisibility test.
* `H2`: `a n` exists for `n > 400000`. The tail. The values already found are
  large (`3 * 10 ^ 9` at `n = 79276`, `2 * 10 ^ 13` at `n = 337647`), so `H2`
  cannot be settled by extending the search: it needs an argument for the
  existence of `m`, which is the content of the conjecture.

Neither hypothesis mentions the other, the target, or `main`; `main` is the case
split at `400000`.
-/

namespace OMA.R_OeisA247824_conjecture_1_R1

/-- The searched range: the conjecture holds for `n` up to `4 * 10 ^ 5`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 400000 →
    ({ m : ℕ | 0 < m ∧ (m + n) ∣ (Nat.nth Nat.Prime (m - 1) + Nat.nth Nat.Prime (n - 1)) }).Nonempty

/-- The open tail past the searched range. -/
def H2 : Prop :=
  ∀ n : ℕ, 400000 < n →
    ({ m : ℕ | 0 < m ∧ (m + n) ∣ (Nat.nth Nat.Prime (m - 1) + Nat.nth Nat.Prime (n - 1)) }).Nonempty

theorem main : H1 → H2 → type_of% @OeisA247824.conjecture_1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 400000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_OeisA247824_conjecture_1_R1
