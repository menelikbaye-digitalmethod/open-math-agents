import Mathlib

/-!
# Two identities for remainder sums twisted by the Möbius and Liouville functions

Status: known result (elementary; the identity behind it is given in the answer on the question,
2017). The post (user243301, Math.SE, May 2017) states the Claim below as something the asker
believes to be true, and then asks an open-ended question (how to set good conjectures for the
asymptotic behaviour of `R_1(n) = ∑_{k ≤ n} μ(k) ((n - 1) mod k)` and of
`R_2(n) = ∑_{k ≤ n} λ(k) ((n - 1) mod k)`), which is not a mathematical statement. `main`
formalizes the Claim, the precise mathematical content of the post.

Source: https://math.stackexchange.com/questions/2270159
Credit: @ivillar

Claim. A) For each `n ≥ 1`,
`φ⁻¹(n) + ∑_{1 ≤ k ≤ n, k ∤ n} μ(k) (n mod k) = M(n) + ∑_{1 ≤ k ≤ n} μ(k) ((n - 1) mod k)`,
where `φ⁻¹` is the Dirichlet inverse of Euler's totient function and `M` is the Mertens function.
B) For each `n ≥ 1`,
`f(n) + ∑_{1 ≤ k ≤ n, k ∤ n} λ(k) (n mod k) = L(n) + ∑_{1 ≤ k ≤ n} λ(k) ((n - 1) mod k)`,
where `f` is the sequence A061020 and `L(n) = ∑_{k ≤ n} λ(k)`.

Formalization notes:
* `μ` is `ArithmeticFunction.moebius`, `λ` is `ArithmeticFunction.liouville`, both `ℤ`-valued.
* `φ⁻¹`: any `g : ArithmeticFunction ℤ` with `phiZ * g = 1` (Dirichlet convolution), where
  `phiZ` is the totient as an integer-valued arithmetic function. Such a `g` exists and is
  unique, since `φ(1) = 1`.
* A061020 is defined as in the OEIS: negate the primes in the factorization of each divisor of
  `n`, then sum, i.e. `∑_{d ∣ n} (-1)^{Ω(d)} d`, with `Ω = ArithmeticFunction.cardFactors`.
* `n mod k` is `n % k`, and `n - 1` is natural subtraction (`n ≥ 1`).
-/

namespace OMA.S_mse_2270159

/-- Euler's totient as an integer-valued arithmetic function. -/
def phiZ : ArithmeticFunction ℤ := ⟨fun n => (Nat.totient n : ℤ), by simp⟩

/-- The Mertens function `M(n) = ∑_{k ≤ n} μ(k)`. -/
def mertens (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k

/-- `L(n) = ∑_{k ≤ n} λ(k)`. -/
def liouvilleSum (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.liouville k

/-- OEIS A061020: negate primes in factorizations of divisors of `n`, then sum. -/
def a061020 (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (-1) ^ ArithmeticFunction.cardFactors d * (d : ℤ)

theorem main : ∀ g : ArithmeticFunction ℤ, phiZ * g = 1 → ∀ n : ℕ, 1 ≤ n →
    (g n + ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k ∣ n),
        ArithmeticFunction.moebius k * ((n % k : ℕ) : ℤ) =
      mertens n + ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k * (((n - 1) % k : ℕ) : ℤ)) ∧
    (a061020 n + ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k ∣ n),
        ArithmeticFunction.liouville k * ((n % k : ℕ) : ℤ) =
      liouvilleSum n +
        ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.liouville k * (((n - 1) % k : ℕ) : ℤ)) := by
  sorry

end OMA.S_mse_2270159
