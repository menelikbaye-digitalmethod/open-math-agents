import Mathlib

/-!
# Erdős Problem 1143

Source: https://www.erdosproblems.com/1143
Credit: @jwiedeman

The source says: let `p₁ < ⋯ < p_u` be primes and let `k ≥ 1`. Let `F_k(p₁, …, p_u)` be such that
every interval of `k` positive integers contains at least `F_k(p₁, …, p_u)` multiples of at least
one of the `pᵢ`. Estimate `F_k(p₁, …, p_u)`, particularly in the range `k = α p_u` for a constant
`α > 2`. [Va99, 1.8]

## What is conjectured

The source page links (via its forum thread) to B. Green and I. Z. Ruzsa, *On the arithmetic
Kakeya conjecture of Katz and Tao* (arXiv:1712.02108), which identifies the Erdős–Selfridge
question [Er78, §6] behind this problem and states it precisely as their Conjecture 1.5:

> Fix a positive integer `k`. Then, uniformly for all `N`, all finite sets `p₁ < ⋯ < p_N` of
> primes and all intervals `I ⊂ ℕ` of length `k p_N`,
> `#(I ∩ ⋃ᵢ pᵢℤ) ≫_k N^(1 - γ_k)`, where `γ_k → 0` as `k → ∞`.

Erdős and Selfridge asked whether one may take `γ_k = 0`. Ruzsa (*Few multiples of many primes*,
1995) showed that one may not (`γ_k ≥ 1/k`), and Green–Ruzsa improve this to
`γ_k ≫ 1 / log log k`. So the `γ_k = 0` form is false, and Conjecture 1.5 is the surviving
estimate. Green and Ruzsa prove it equivalent to the arithmetic Kakeya conjecture (their
Theorem 1.6 and Proposition 4.1). It is open.

## Formalization notes

* `coveredCount P n k` is the number of integers in the interval `{n+1, …, n+k}` of `k` positive
  integers that are divisible by at least one prime in `P`. "Multiples of at least one of the
  `pᵢ`" is read as the size of the union `I ∩ ⋃ᵢ pᵢℤ`. This is the reading Green–Ruzsa use. The
  other reading raised on the forum (for some single `i`, the number of multiples of `pᵢ`) makes the
  problem trivial: it is always at least `⌊k / p₁⌋`.
* `F k P` is the largest valid `F_k`, namely the minimum of `coveredCount P n k` over all
  `n : ℕ`. It is defined as an infimum over `ℕ`, which is attained.
* The source's range `k = α p_u` with real constant `α > 2` is stated as interval length
  `⌊α · p_u⌋`. Green–Ruzsa use integer `k` and length `k p_N`. Since `F k P` is monotone in `k`,
  the real-`α` form with `γ_α → 0` as `α → ∞` is equivalent to theirs. The range `α > 2` is kept
  as in the source. Only `α → ∞` matters for the conjecture, since `γ` may be large for small
  `α`.
* The implied constant `c` depends only on `α`, and the bound is uniform over every nonempty finite
  set `P` of primes. Here `u = N = P.card` and `p_u = P.max' _`.
-/

namespace OMA.S_erdos_1143

open Filter
open scoped Topology

/-- The number of integers in `{n+1, …, n+k}` divisible by at least one element of `P`. -/
def coveredCount (P : Finset ℕ) (n k : ℕ) : ℕ :=
  ((Finset.Icc (n + 1) (n + k)).filter (fun x => ∃ p ∈ P, p ∣ x)).card

/-- `F_k(P)`: the least number of multiples of elements of `P` in an interval of `k` consecutive
positive integers. Every such interval contains at least `F k P` of them, and this is optimal. -/
noncomputable def F (k : ℕ) (P : Finset ℕ) : ℕ :=
  ⨅ n : ℕ, coveredCount P n k

/-- Erdős Problem 1143, in the form of Green–Ruzsa Conjecture 1.5 (Erdős–Selfridge). There is an
exponent loss `γ α → 0` as `α → ∞` such that, for each `α > 2`, every nonempty finite set `P` of
primes satisfies `F_{⌊α p_u⌋}(P) ≫_α |P|^(1 - γ α)`, where `p_u` is the largest prime in `P`. -/
theorem main :
    ∃ γ : ℝ → ℝ, Tendsto γ atTop (𝓝 0) ∧
      ∀ α : ℝ, 2 < α → ∃ c : ℝ, 0 < c ∧
        ∀ (P : Finset ℕ) (hP : P.Nonempty), (∀ p ∈ P, p.Prime) →
          c * (P.card : ℝ) ^ (1 - γ α) ≤ (F ⌊α * (P.max' hP : ℝ)⌋₊ P : ℝ) := by
  sorry

end OMA.S_erdos_1143
