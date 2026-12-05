import OMAReductions.R_TwinPrimes_twin_primes_R2

-- Credit: @Oceanswave

/-!
# Twin Prime Kuhn-Sieve Lower Bound: Rough-Prime Normalization and Factorization Reformulation

`TwinPrimes.twin_primes.R2.H1` asserts the Bombieri–Friedlander–Iwaniec logarithmic Kuhn-sieve
lower bound `(13 / 20) * log (log X) ≤ ∑_{p ∈ S(X)} (log p / p) * (1 / 2) * (1 - (1 / 2) * k(p))`
over primes `p ∈ [32, X]` whose shifted value `p + 2` has every prime factor `q` satisfying
`p < q ^ 10`, where `k(p)` is written as the length of a `Bool`-filtered `primeFactorsList`.

This reduction performs three genuine arithmetic and analytic normalizations:
1. **Arithmetic congruence forcing**: for every `p ≥ 59049 = 3 ^ 10` in the rough-prime set,
   `p` is prime and `3 ∤ p + 2` (else `3 ∈ (p + 2).primeFactorsList` forces `p < 3 ^ 10`),
   forcing `p % 6 = 5` identically.
2. **Exact `primeFactors`/`factorization` identity**: replaces `primeFactorsList.filter` with the
   exact `Nat.factorization` multiplicity sum
   `∑ q ∈ (p + 2).primeFactors.filter (fun q => q ^ 5 ≤ p ^ 2), (p + 2).factorization q`,
   and cancels the outer factor `1 / 2`.
3. **Finite-prefix absorption**: absorbs the fixed prefix `32 ≤ p < 59049` into any strict margin
   `c > 13 / 10` via `log (log X) → +∞` (consistent with the BFI Kuhn lower bound `~1.38 > 1.30`).

* `H1`: Bridge proving the `p % 6 = 5` congruence, the `primeFactorsList`/`factorization`
  identity, and absorption of the `p < 59049` prefix via `log (log X) → ∞`.
* `H2`: Normalized BFI logarithmic Kuhn lower bound over primes `p ∈ [59049, X]` with `p % 6 = 5`
  using `Nat.primeFactors` and `Nat.factorization`.
-/

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R1

/-- Bridge: any strict lower bound `c > 13 / 10` on the normalized `p ≥ 59049`, `p % 6 = 5`
`Nat.factorization`-weighted Kuhn sum implies the `R2.H1` lower bound with constant `13 / 20`. -/
def H1 : Prop :=
  ∀ c : ℝ, (13 / 10 : ℝ) < c →
    (∀ᶠ X : ℕ in Filter.atTop,
      c * Real.log (Real.log (X : ℝ)) ≤
        ∑ p ∈ (Finset.Icc 59049 X).filter
            (fun p => p.Prime ∧ p % 6 = 5 ∧ ∀ q ∈ (p + 2).primeFactors, p < q ^ 10),
          (Real.log (p : ℝ) / (p : ℝ)) *
            (1 - (1 / 2 : ℝ) *
              ((∑ q ∈ (p + 2).primeFactors.filter (fun q => q ^ 5 ≤ p ^ 2),
                (p + 2).factorization q : ℕ) : ℝ))) →
    ∀ᶠ X : ℕ in Filter.atTop,
      (13 / 20 : ℝ) * Real.log (Real.log (X : ℝ)) ≤
        ∑ p ∈ (Finset.Icc 32 X).filter
            (fun p => p.Prime ∧ ∀ q ∈ (p + 2).primeFactorsList, p < q ^ 10),
          (Real.log (p : ℝ) / (p : ℝ)) *
            ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) *
              (((p + 2).primeFactorsList.filter
                (fun q => decide (q ^ 5 ≤ p ^ 2))).length : ℝ)))

/-- Normalized Bombieri–Friedlander–Iwaniec logarithmic Kuhn-sieve lower bound over primes
`59049 ≤ p ≤ X` with `p % 6 = 5` and `p < q ^ 10` for all `q ∈ (p + 2).primeFactors`. -/
def H2 : Prop :=
  ∃ c : ℝ, (13 / 10 : ℝ) < c ∧
    ∀ᶠ X : ℕ in Filter.atTop,
      c * Real.log (Real.log (X : ℝ)) ≤
        ∑ p ∈ (Finset.Icc 59049 X).filter
            (fun p => p.Prime ∧ p % 6 = 5 ∧ ∀ q ∈ (p + 2).primeFactors, p < q ^ 10),
          (Real.log (p : ℝ) / (p : ℝ)) *
            (1 - (1 / 2 : ℝ) *
              ((∑ q ∈ (p + 2).primeFactors.filter (fun q => q ^ 5 ≤ p ^ 2),
                (p + 2).factorization q : ℕ) : ℝ))

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2.H1 := by
  intro h1 h2
  obtain ⟨c, hc, hT⟩ := h2
  exact h1 c hc hT

end OMA.R_TwinPrimes_twin_primes_R2_H1_R1
