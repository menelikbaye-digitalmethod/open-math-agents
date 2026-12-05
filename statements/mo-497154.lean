import Mathlib

/-!
# Prime factors of the powerful and squarefree parts (MathOverflow 497154)

Source: https://mathoverflow.net/questions/497154
Credit: Sudharsan Rajendiran

Every integer `n ≥ 2` factors as `n = s · q` with `s` its powerful part (the product of the
prime powers `p^a ∥ n` with `a ≥ 2`) and `q` its squarefree part (the product of the primes
`p ∥ n`). For almost all `n ≤ x` one has `q > s`. The asker asks whether also
`ω(s) < ω(q)` for almost all `n ≤ x`, where `ω` counts distinct prime factors. The statement
below asserts this: the proportion of `n ∈ [2, x]` with `ω(s) < ω(q)` tends to `1`.

Formalization: `pp n` and `sqf n` are the powerful and squarefree parts defined through
`Nat.factorization`; `ω m` is `m.primeFactors.card`; almost all means natural density one,
counted among the integers `2 ≤ n ≤ x` and divided by `x`.
-/

namespace OMA.S_mo_497154

/-- The powerful part of `n`: the product of `p ^ a` over primes `p` with `p ^ a ∥ n`, `a ≥ 2`. -/
def pp (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p), p ^ n.factorization p

/-- The squarefree part of `n`: the product of the primes `p` with `p ∥ n`. -/
def sqf (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p

/-- Number of `n` with `2 ≤ n ≤ x` and `ω(powerful part) < ω(squarefree part)`. -/
def cnt (x : ℕ) : ℕ :=
  ((Finset.Icc 2 x).filter (fun n => (pp n).primeFactors.card < (sqf n).primeFactors.card)).card

theorem main :
    Filter.Tendsto (fun x : ℕ => (cnt x : ℝ) / x) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_497154
