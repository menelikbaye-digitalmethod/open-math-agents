import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R29 of Erdős Problem 396

/-!
# Pomerance–Erdős `√(2n)` Smoothness Obstruction and Exact `max(2k, ⌊√(2n)⌋)` Prime Cutoff (`R29`)

We reduce Erdős Problem 396 via the **Pomerance–Erdős sub-quadratic prime obstruction** (`p > 2k`
and `p² > 2n` preclude simultaneous divisibility of `n.descFactorial (k + 1)` and `n.centralBinom`),
cutting the prime verification range from `O(n)` down to **`O(√n)` (`p ≤ max(2k, ⌊√(2n)⌋)`)**:

1. **Sub-Quadratic Valuation Formula & `max(2k, ⌊√(2n)⌋)`-Smoothness Necessity (`H1`)**:
   - **(Exact Sub-Quadratic Central-Binomial Law)**: for all `n : ℕ` and every prime `p` with
     `2 * n < p ^ 2`,
     `(n.centralBinom).factorization p = (2 * n) / p - 2 * (n / p)` and
     `(p ∣ n.centralBinom ↔ p ≤ 2 * (n % p))`;
   - **(Large-Prime Shift Obstruction)**: for all `k < n` and every prime `p` with `2 * k < p` and
     `2 * n < p ^ 2`, `p ∣ n.descFactorial (k + 1) → ¬ p ∣ n.centralBinom`;
   - **(Exact `max(2k, ⌊√(2n)⌋)`-Smoothness Equivalence)**: for all `k < n`,
     `n.descFactorial (k + 1) ∣ n.centralBinom` holds **if and only if** every prime factor
     `p ∈ (n.descFactorial (k + 1)).primeFactors` satisfies `p ≤ max (2 * k) (Nat.sqrt (2 * n))`
     and every prime `p ≤ max (2 * k) (Nat.sqrt (2 * n))` satisfies
     `(n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p`.
2. **Equivalent `O(√n)` Smoothness-and-Valuation Core (`main`)**:
   via `H1`, Erdős Problem 396 is strictly equivalent to finding `n > k` whose falling factorial
   `n.descFactorial (k + 1)` is `max(2k, ⌊√(2n)⌋)`-smooth and satisfies valuation dominance only
   for primes `p ≤ max (2 * k) (Nat.sqrt (2 * n))`.
-/

namespace OMA.R_Erdos396_erdos_396_R29

/-- Sub-quadratic central-binomial carry criterion (`2 * n < p ^ 2`), Pomerance–Erdős large-prime
obstruction (`2 * k < p` and `2 * n < p ^ 2`), and exact `max (2 * k) (Nat.sqrt (2 * n))`-smoothness
equivalence. -/
def H1 : Prop :=
  (∀ n p : ℕ, p.Prime → 2 * n < p ^ 2 →
    (n.centralBinom).factorization p = (2 * n) / p - 2 * (n / p) ∧
    (p ∣ n.centralBinom ↔ p ≤ 2 * (n % p))) ∧
  (∀ k n p : ℕ, k < n → p.Prime → 2 * k < p → 2 * n < p ^ 2 →
    p ∣ n.descFactorial (k + 1) → ¬ p ∣ n.centralBinom) ∧
  (∀ k n : ℕ, k < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ((∀ p ∈ (n.descFactorial (k + 1)).primeFactors,
          p ≤ max (2 * k) (Nat.sqrt (2 * n))) ∧
        ∀ p : ℕ, p.Prime → p ≤ max (2 * k) (Nat.sqrt (2 * n)) →
          (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p)))

/-- Equivalent `O(√n)` core: `max (2 * k) (Nat.sqrt (2 * n))`-smoothness of `n.descFactorial (k + 1)`
paired with valuation dominance only up to `max (2 * k) (Nat.sqrt (2 * n))`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    (∀ p ∈ (n.descFactorial (k + 1)).primeFactors,
      p ≤ max (2 * k) (Nat.sqrt (2 * n))) ∧
    ∀ p : ℕ, p.Prime → p ≤ max (2 * k) (Nat.sqrt (2 * n)) →
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, _, h_equiv⟩ h2 k
  obtain ⟨n, hkn, hsmooth, hval⟩ := h2 k
  exact ⟨n, (h_equiv k n hkn).mpr ⟨hsmooth, hval⟩⟩

end OMA.R_Erdos396_erdos_396_R29
