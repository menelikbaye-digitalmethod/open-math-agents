import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R31 of Erdős Problem 396

/-!
# Ecklund–Eggleton–Erdős–Selfridge `(n / 2, 2n / 3]` Automatic Carry Zone and `n / 2` Cutoff (`R31`)

We reduce Erdős Problem 396 via the **upper-octave exact valuation law** on `(n / 2, n]` and the
**automatic carry payment** across the entire lower-sixth interval `(n / 2, 2n / 3]`:

1. **Upper-Octave Exact `0–1` Valuation Law & `(n / 2, 2n / 3]` Free-Pass Equivalence (`H1`)**:
   - **(Exact Upper-Octave Kummer Law)**: for every prime `p > 4` with `p ≤ n < 2 * p`,
     `(n.centralBinom).factorization p = if 3 * p ≤ 2 * n then 1 else 0`; in particular every prime
     `p > 4` in the interval `3 * p ≤ 2 * n < 4 * p` satisfies `(n.centralBinom).factorization p = 1`
     automatically for **all** `n`, while `(n.descFactorial (k + 1)).factorization p ≤ 1` whenever
     `k < p`;
   - **(Exact `n / 2` Prime Cutoff Equivalence)**: for all `k, n : ℕ` with `max k 4 < n`,
     `n.descFactorial (k + 1) ∣ n.centralBinom` holds if and only if
     1. `(n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p` for primes
        `p ≤ max (max k 4) (n / 2)` alone, and
     2. no prime `p` in `2 * n < 3 * p` with `p ≤ n` divides `n.descFactorial (k + 1)`.
2. **Unconditional Elimination of `(n / 2, 2n / 3]` (`main`)**:
   applying the exact `n / 2` cutoff equivalence eliminates the entire `(n / 2, 2n / 3]` prime band
   unconditionally, reducing Erdős Problem 396 to `(2n / 3, n]` avoidance plus `p ≤ max (max k 4) (n / 2)`.
-/

namespace OMA.R_Erdos396_erdos_396_R31

/-- Exact `0–1` valuation formula `(n.centralBinom).factorization p = if 3 * p ≤ 2 * n then 1 else 0`
on the upper octave `p ≤ n < 2 * p` (`4 < p`), automatic `≤ 1` falling-factorial multiplicity, and
exact `max (max k 4) (n / 2)` divisibility equivalence. -/
def H1 : Prop :=
  (∀ k n p : ℕ, 4 < p → p.Prime → p ≤ n → n < 2 * p →
    (n.centralBinom).factorization p = (if 3 * p ≤ 2 * n then 1 else 0) ∧
    (k < p → (n.descFactorial (k + 1)).factorization p ≤ 1)) ∧
  (∀ k n : ℕ, max k 4 < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ((∀ p : ℕ, p.Prime → p ≤ max (max k 4) (n / 2) →
          (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
        ∀ p : ℕ, p.Prime → 2 * n < 3 * p → p ≤ n → ¬ p ∣ n.descFactorial (k + 1))))

/-- Existence of `n > max k 4` avoiding `(2n / 3, n]` prime factors of `n.descFactorial (k + 1)` and
satisfying valuation dominance solely up to `max (max k 4) (n / 2)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    max k 4 < n ∧
    (∀ p : ℕ, p.Prime → p ≤ max (max k 4) (n / 2) →
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
    ∀ p : ℕ, p.Prime → 2 * n < 3 * p → p ≤ n → ¬ p ∣ n.descFactorial (k + 1)

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, h_iff⟩ h2 k
  obtain ⟨n, hgt, hlow, hgap⟩ := h2 k
  exact ⟨n, (h_iff k n hgt).mpr ⟨hlow, hgap⟩⟩

end OMA.R_Erdos396_erdos_396_R31
