import Mathlib

/-!
# Self-conjugate divisor characters: C(n) is multiplicative and C(p^a) is explicit

Source: https://mathoverflow.net/questions/458100
Credit: @t1c1

For `n ≥ 1` and divisors `a, b` of `n` the question sets
`K_n(a, b) = ∑_{p ∣ gcd(a, b)} v_p(a) v_p(b) / (v_p(n) + 1)`, the character
`χ^(n)_d(e) = exp(2π√-1 · K_n(d, e))`, `C(n) = {d ∣ n : χ_d = conj χ_d}` and
`U(n) = {d ∣ n : gcd(d, n/d) = 1}`. It asks two empirical questions: 1) whether
`C(d) · C(n/d) = C(n)` for every `d ∈ U(n)`, and 2) whether `C(p^a)` is `{1}` for even `a` and
`{1, p^((a+1)/2)}` for odd `a`. These are followed by consequences 3) to 5) and a meta-question
about odd perfect numbers. This file states 1) and 2) only; the consequences and the
meta-question are not stated.

Conventions: `n ≥ 1`; `v_p` is `padicValNat p`; the sum in `K` runs over the primes dividing
`gcd(a, b)`; `χ_d = conj χ_d` means equality at every divisor `e` of `n`; `C(d) · C(n/d)` is the
set of products `x * y` with `x ∈ C(d)` and `y ∈ C(n/d)` (pointwise product of sets).
-/

namespace OMA.S_mo_458100

open ComplexConjugate

/-- `K n a b` is the sum, over the primes `p` dividing `gcd(a, b)`, of
`v_p(a) * v_p(b) / (v_p(n) + 1)`. -/
noncomputable def K (n a b : ℕ) : ℝ :=
  ∑ p ∈ (Nat.gcd a b).primeFactors,
    (padicValNat p a * padicValNat p b : ℝ) / (padicValNat p n + 1)

/-- The character value `χ^(n)_d(e) = exp(2π√-1 · K n d e)`. -/
noncomputable def chi (n d e : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (K n d e : ℂ))

/-- `C n`: the divisors `d` of `n` with `χ^(n)_d(e) = conj (χ^(n)_d(e))` for every divisor `e`
of `n`. -/
def C (n : ℕ) : Set ℕ :=
  {d | d ∣ n ∧ ∀ e, e ∣ n → chi n d e = conj (chi n d e)}

/-- `U n`: the unitary divisors of `n`, that is the `d ∣ n` with `gcd(d, n / d) = 1`. -/
def U (n : ℕ) : Set ℕ :=
  {d | d ∣ n ∧ Nat.Coprime d (n / d)}

open scoped Pointwise in
theorem main : (∀ n : ℕ, 0 < n → ∀ d ∈ U n, C d * C (n / d) = C n) ∧
    (∀ p a : ℕ, p.Prime → C (p ^ a) = if Even a then {1} else {1, p ^ ((a + 1) / 2)}) := by
  sorry

end OMA.S_mo_458100
