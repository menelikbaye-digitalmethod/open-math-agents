import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R32 of Erdős Problem 396

/-!
# Erdős–Selfridge Second-Octave `(n / 3, n / 2]` Law, `(2n / 5, n / 2]` Exclusion, and `n / 3` Cutoff (`R32`)

We reduce Erdős Problem 396 via the **second-octave Kummer valuation law** on `(n / 3, n / 2]`,
discovering both the **second forbidden band** `[2n / 5, n / 2]` and the **second automatic carry
zone** `(n / 3, 2n / 5]`:

1. **Second-Octave `0–1` Valuation Law & Exact `n / 3` Cutoff Equivalence (`H1`)**:
   - **(Exact Second-Octave Kummer Law)**: for every prime `p > 6` with `2 * p ≤ n < 3 * p`,
     `(n.centralBinom).factorization p = if 5 * p ≤ 2 * n then 1 else 0`, and whenever `k < p`,
     `(n.descFactorial (k + 1)).factorization p ≤ 1`;
   - **(Two-Band Exclusion & `n / 3` Smoothness Equivalence)**: for all `k, n : ℕ` with
     `max k 6 < n`, `n.descFactorial (k + 1) ∣ n.centralBinom` holds if and only if
     1. `(n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p` for primes
        `p ≤ max (max k 6) (n / 3)` alone,
     2. no prime `p` in `2 * n < 3 * p` with `p ≤ n` divides `n.descFactorial (k + 1)`, and
     3. no prime `p > 6` in `2 * p ≤ n` with `2 * n < 5 * p` divides `n.descFactorial (k + 1)`.
2. **Unconditional Elimination of Both `(n / 3, 2n / 5]` and `(n / 2, 2n / 3]` (`main`)**:
   applying the two-band `n / 3` equivalence eliminates all primes in `(n / 3, 2n / 5] ∪ (n / 2, 2n / 3]`
   unconditionally, reducing Erdős Problem 396 to `p ≤ max (max k 6) (n / 3)` plus two-band avoidance.
-/

namespace OMA.R_Erdos396_erdos_396_R32

/-- Exact second-octave `0–1` valuation formula on `2 * p ≤ n < 3 * p` (`6 < p`), `≤ 1`
falling-factorial multiplicity, and exact two-band `max (max k 6) (n / 3)` divisibility equivalence. -/
def H1 : Prop :=
  (∀ k n p : ℕ, 6 < p → p.Prime → 2 * p ≤ n → n < 3 * p →
    (n.centralBinom).factorization p = (if 5 * p ≤ 2 * n then 1 else 0) ∧
    (k < p → (n.descFactorial (k + 1)).factorization p ≤ 1)) ∧
  (∀ k n : ℕ, max k 6 < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ((∀ p : ℕ, p.Prime → p ≤ max (max k 6) (n / 3) →
          (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
        (∀ p : ℕ, p.Prime → 2 * n < 3 * p → p ≤ n → ¬ p ∣ n.descFactorial (k + 1)) ∧
        ∀ p : ℕ, 6 < p → p.Prime → 2 * p ≤ n → 2 * n < 5 * p → ¬ p ∣ n.descFactorial (k + 1))))

/-- Existence of `n > max k 6` avoiding prime factors of `n.descFactorial (k + 1)` in both
`(2n / 3, n]` and `(2n / 5, n / 2]` while satisfying valuation dominance up to `max (max k 6) (n / 3)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    max k 6 < n ∧
    (∀ p : ℕ, p.Prime → p ≤ max (max k 6) (n / 3) →
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
    (∀ p : ℕ, p.Prime → 2 * n < 3 * p → p ≤ n → ¬ p ∣ n.descFactorial (k + 1)) ∧
    ∀ p : ℕ, 6 < p → p.Prime → 2 * p ≤ n → 2 * n < 5 * p → ¬ p ∣ n.descFactorial (k + 1)

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, h_iff⟩ h2 k
  obtain ⟨n, hgt, hlow, hgap1, hgap2⟩ := h2 k
  exact ⟨n, (h_iff k n hgt).mpr ⟨hlow, hgap1, hgap2⟩⟩

end OMA.R_Erdos396_erdos_396_R32
