import Mathlib

/-!
# OEIS A351228: numbers k with arithmetic derivative at least the primorial base exp-function

Source: https://oeis.org/A351228
Credit: Sudharsan Rajendiran

A351228 lists the numbers k for which A003415(k) >= A276086(k), where A003415 is the arithmetic
derivative and A276086 is the primorial base exp-function. The entry conjectures that, apart from the
initial term 6, all terms satisfy the strict inequality A003415(k) > A276086(k); equivalently, k = 6 is
the only natural number with A003415(k) = A276086(k). We state this equivalent form.

Conventions: the arithmetic derivative is `ad n = ∑ p ∈ n.primeFactors, n.factorization p * (n / p)`,
which is `n * ∑ e_p / p` for `n ≥ 1` and gives `ad 0 = ad 1 = 0` as in A003415. The primorial base
exp-function follows the PARI program of the entry: repeatedly take the digit `n % p` for the
successive primes `p = 2, 3, 5, ...` (`Nat.nth Nat.Prime i`), use it as the exponent of `p`, and
replace `n` by `n / p`. The helper `pe fuel i n` carries a fuel argument; fuel `n` suffices because
`n` at least halves at every step, so `A276086 n = pe n 0 n` (and `A276086 0 = 1`).
-/

namespace OMA.S_oeis_a351228

/-- A003415: the arithmetic derivative of `n` (with `ad 0 = 0`). -/
def ad (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- Primorial base exp-function helper: `pe fuel i n` is the product of `q_j ^ d_j`, where the
`d_j` are the mixed-radix digits of `n` with respect to the primes `q_j = Nat.nth Nat.Prime j`,
`j ≥ i`. -/
noncomputable def pe : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, i, n =>
    if n = 0 then 1
    else Nat.nth Nat.Prime i ^ (n % Nat.nth Nat.Prime i) * pe f (i + 1) (n / Nat.nth Nat.Prime i)

/-- A276086: the primorial base exp-function. -/
noncomputable def A276086 (n : ℕ) : ℕ := pe n 0 n

theorem main : ∀ k : ℕ, ad k = A276086 k ↔ k = 6 := by
  sorry

end OMA.S_oeis_a351228
