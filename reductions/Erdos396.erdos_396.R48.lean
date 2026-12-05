import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R48 of Erdős Problem 396

/-!
# Chu–Vandermonde Square-Sum Law, Cauchy–Schwarz `4 ^ n / (n + 1)` Sandwich, and Cofactor Growth (`R48`)

We reduce Erdős Problem 396 via **Chu–Vandermonde's Pascal row square-sum identity**, the **sharp
Cauchy–Schwarz exponential sandwich `4 ^ n ≤ (n + 1) * C(2n, n) < (n + 1) * 4 ^ n`**, and the
**exponential cofactor growth floor**:

1. **Vandermonde Square-Sum, Exponential Sandwich, & Cofactor Growth (`H1`)**:
   - **(Chu–Vandermonde Identity & Cauchy–Schwarz Sandwich)**: for every `n : ℕ`,
     `∑ i ∈ Finset.range (n + 1), (n.choose i) ^ 2 = n.centralBinom`,
     `4 ^ n ≤ (n + 1) * n.centralBinom`, and `1 ≤ n → n.centralBinom < 4 ^ n`;
   - **(Falling-Factorial Power Sandwich)**: for every `k < n`,
     `(n - k) ^ (k + 1) ≤ n.descFactorial (k + 1)` and `n.descFactorial (k + 1) ≤ n ^ (k + 1)`;
   - **(Exact Cofactor Characterization & Exponential Growth Floor)**: for every `k < n`,
     `n.descFactorial (k + 1) ∣ n.centralBinom` holds **if and only if** there exists `q : ℕ` with
     `n.centralBinom = n.descFactorial (k + 1) * q` and `4 ^ n ≤ (n + 1) * n ^ (k + 1) * q`.
2. **Vandermonde–Cofactor Growth Core (`main`)**:
   via `H1`, `Erdos396.erdos_396` reduces directly to existence of `n > k` and cofactor `q`
   satisfying the exact factorization and `4 ^ n ≤ (n + 1) * n ^ (k + 1) * q` growth law.
-/

namespace OMA.R_Erdos396_erdos_396_R48

open Finset
open scoped BigOperators

/-- Chu–Vandermonde row square-sum identity, sharp Cauchy–Schwarz `4 ^ n / (n + 1)` central-binomial
sandwich, falling-factorial power bounds, and exponential cofactor growth equivalence. -/
def H1 : Prop :=
  (∀ n : ℕ,
    ∑ i ∈ Finset.range (n + 1), (n.choose i) ^ 2 = n.centralBinom ∧
    4 ^ n ≤ (n + 1) * n.centralBinom ∧
    (1 ≤ n → n.centralBinom < 4 ^ n)) ∧
  (∀ k n : ℕ, k < n →
    (n - k) ^ (k + 1) ≤ n.descFactorial (k + 1) ∧
    n.descFactorial (k + 1) ≤ n ^ (k + 1) ∧
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ∃ q : ℕ,
        n.centralBinom = n.descFactorial (k + 1) * q ∧
        4 ^ n ≤ (n + 1) * n ^ (k + 1) * q))

/-- Core: existence of `n > k` and exact central-binomial cofactor `q` obeying the Vandermonde–
Cauchy–Schwarz exponential growth floor `4 ^ n ≤ (n + 1) * n ^ (k + 1) * q`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n q : ℕ,
    k < n ∧
    n.centralBinom = n.descFactorial (k + 1) * q ∧
    4 ^ n ≤ (n + 1) * n ^ (k + 1) * q

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, h_cof⟩ h2 k
  obtain ⟨n, q, hkn, hmul, hfloor⟩ := h2 k
  exact ⟨n, ((h_cof k n hkn).2.2).mpr ⟨q, hmul, hfloor⟩⟩

end OMA.R_Erdos396_erdos_396_R48
