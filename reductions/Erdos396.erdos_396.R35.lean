import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R35 of Erdős Problem 396

/-!
# Shifted-Window Off-Center Binomial Identity, Square Divisibility, and `p ^ 2` Powerful Forcing (`R35`)

We reduce Erdős Problem 396 via the **exact off-center binomial shift identity** relating
`n.centralBinom` to `(2 * n).choose (n + k + 1)` and the adjacent ascending window
`(n + k + 1).descFactorial (k + 1)`:

1. **Off-Center Binomial Identity, Square Divisibility, & `p ^ 2` Forcing (`H1`)**:
   for all `k < n`:
   - **(Exact Off-Center Shift Identity)**:
     `((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) = n.centralBinom * (n.descFactorial (k + 1))`;
   - **(Exact Square-Divisibility Equivalence)**:
     `n.descFactorial (k + 1) ∣ n.centralBinom ↔ (n.descFactorial (k + 1)) ^ 2 ∣ ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1))`;
   - **(Adjacent-Window Disjointness & `p ^ 2` Powerful Forcing Above `2k + 1`)**:
     no prime `p > 2 * k + 1` can divide both `n.descFactorial (k + 1)` and
     `(n + k + 1).descFactorial (k + 1)`, and whenever `n.descFactorial (k + 1) ∣ n.centralBinom`,
     every prime `p > 2 * k + 1` dividing `n.descFactorial (k + 1)` satisfies
     `p ^ 2 ∣ (2 * n).choose (n + k + 1)`.
2. **Reduction to Off-Center Square Divisibility (`main`)**:
   applying the exact square-divisibility equivalence reduces `Erdos396.erdos_396` to finding
   `n > k` such that `(n.descFactorial (k + 1)) ^ 2` divides
   `((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1))`.
-/

namespace OMA.R_Erdos396_erdos_396_R35

/-- Off-center binomial shift identity, exact `(n.descFactorial (k + 1)) ^ 2` divisibility
equivalence, and `p ^ 2 ∣ (2 * n).choose (n + k + 1)` forcing for primes `p > 2 * k + 1`. -/
def H1 : Prop :=
  ∀ k n : ℕ, k < n →
    ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) =
      n.centralBinom * (n.descFactorial (k + 1)) ∧
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      (n.descFactorial (k + 1)) ^ 2 ∣
        ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1))) ∧
    (∀ p : ℕ, p.Prime → 2 * k + 1 < p → p ∣ n.descFactorial (k + 1) →
      ¬ p ∣ (n + k + 1).descFactorial (k + 1) ∧
      (n.descFactorial (k + 1) ∣ n.centralBinom → p ^ 2 ∣ (2 * n).choose (n + k + 1)))

/-- Existence of `n > k` satisfying the off-center square-divisibility criterion and `p ^ 2`
powerful forcing above `2 * k + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    (n.descFactorial (k + 1)) ^ 2 ∣
      ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) ∧
    ∀ p : ℕ, p.Prime → 2 * k + 1 < p → p ∣ n.descFactorial (k + 1) →
      p ^ 2 ∣ (2 * n).choose (n + k + 1)

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  intro h1 h2 k
  obtain ⟨n, hkn, hsq, _⟩ := h2 k
  exact ⟨n, (h1 k n hkn).2.1.mpr hsq⟩

end OMA.R_Erdos396_erdos_396_R35
