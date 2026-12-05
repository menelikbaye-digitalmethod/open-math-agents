import Mathlib

/-!
# Coefficents of these partition-based polyomials are $0, \pm1$

Source: https://mathoverflow.net/questions/354819
Credit: @marcusbuffett

Question (T. Amdeberhan, MathOverflow 354819). For an integer partition
`λ = (λ_1, ..., λ_ℓ)` of `n`, append a zero, `λ~ = (λ_1, ..., λ_ℓ, 0)`, and put
`a(λ)_j = λ~_j - λ~_(j+1)` for `j = 1, ..., ℓ`. Is it true that the coefficients of
`A_n(q) = ∑_{λ ⊢ n} q^(n - λ_1) ∏_{a(λ)_j ≥ 1} (q^(2 a(λ)_j) - 1)(q - 1)/(q + 1)`
are all in `{-1, 0, 1, 2}`?

`main` states the affirmative answer, for every `n`, as the question asks.

Conventions:
* A partition of `n` is Mathlib's `Nat.Partition n`; its parts sorted in weakly decreasing
  order give the list `λ`, and `λ_1` is its first entry (`List.headI`; for `n = 0` the empty
  partition gives `λ_1 = 0` and `A_0 = 1`).
* `gaps λ` is the list `a(λ)` of the question: consecutive differences of `λ` with a `0`
  appended at the right end.
* Each factor `(q^(2a) - 1)(q - 1)/(q + 1)` is a polynomial (`q + 1` divides `q^(2a) - 1`);
  it is written with polynomial division in `ℚ[X]`, which is exact here.
-/

namespace OMA.S_mo_354819

open Polynomial

/-- The list `a(λ)`: consecutive differences of `l` after appending a `0` at the right end. -/
def gaps (l : List ℕ) : List ℕ := List.zipWith (fun x y => x - y) l (l.tail ++ [0])

/-- The factor `(q^(2a) - 1)(q - 1)/(q + 1)` of the question. -/
noncomputable def factor (a : ℕ) : ℚ[X] := (X ^ (2 * a) - 1) * (X - 1) / (X + 1)

/-- The summand of `A_n(q)` for the partition `p` of `n`. -/
noncomputable def term (n : ℕ) (p : n.Partition) : ℚ[X] :=
  X ^ (n - (p.parts.sort (· ≥ ·)).headI) *
    (((gaps (p.parts.sort (· ≥ ·))).filter (fun a => 1 ≤ a)).map factor).prod

/-- The polynomial `A_n(q)`. -/
noncomputable def A (n : ℕ) : ℚ[X] := ∑ p : n.Partition, term n p

/-- Every coefficient of every `A_n(q)` lies in `{-1, 0, 1, 2}`. -/
theorem main : ∀ n i : ℕ, (A n).coeff i ∈ ({-1, 0, 1, 2} : Set ℚ) := by
  sorry

end OMA.S_mo_354819
