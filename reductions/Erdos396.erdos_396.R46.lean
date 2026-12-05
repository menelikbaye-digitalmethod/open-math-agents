import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R46 of Erdős Problem 396

/-!
# Legendre Three-Point Digit-Sum Divisibility Law and `(k + 2) / 3` Popcount Floor (`R46`)

We reduce Erdős Problem 396 via **Legendre's exact base-`p` digit-sum identity for falling
factorials**, **exact three-point digit-sum divisibility equivalence**, and the **universal
`k + 2 ≤ 3 * (p.digits n).sum` base-`p` digit-sum lower bound**:

1. **Falling-Factorial Digit-Sum Identity, Three-Sum Equivalence, & Popcount Floor (`H1`)**:
   for every prime `p` and all `k < n`:
   - **(Legendre Falling-Factorial & Central-Binomial Digit-Sum Identities)**:
     `(p - 1) * (n.descFactorial (k + 1)).factorization p + (p.digits n).sum = (k + 1) + (p.digits (n - (k + 1))).sum`
     and `(p - 1) * (n.centralBinom).factorization p + (p.digits (2 * n)).sum = 2 * (p.digits n).sum`;
   - **(Three-Point Digit-Sum Divisibility Equivalence)**:
     `n.descFactorial (k + 1) ∣ n.centralBinom` holds **if and only if** for every prime
     `p ∣ n.descFactorial (k + 1)`,
     `(k + 1) + (p.digits (n - (k + 1))).sum + (p.digits (2 * n)).sum ≤ 3 * (p.digits n).sum`;
   - **(Universal `(k + 2) / 3` Digit-Sum / Popcount Floor)**: whenever
     `n.descFactorial (k + 1) ∣ n.centralBinom` and `p ∣ n.descFactorial (k + 1)` (in particular for
     every prime `p ≤ k + 1`, including binary popcount `p = 2` for `k ≥ 1`), one has
     `k + 2 ≤ 3 * (p.digits n).sum`.
2. **Three-Point Digit-Sum Core (`main`)**:
   via `H1`, `Erdos396.erdos_396` reduces directly to the three-point base-`p` digit-sum criterion.
-/

namespace OMA.R_Erdos396_erdos_396_R46

/-- Legendre's exact falling-factorial and central-binomial digit-sum identities, three-point
digit-sum divisibility equivalence, and universal `k + 2 ≤ 3 * (p.digits n).sum` digit-sum floor. -/
def H1 : Prop :=
  (∀ p k n : ℕ, p.Prime → k < n →
    (p - 1) * (n.descFactorial (k + 1)).factorization p + (p.digits n).sum =
      (k + 1) + (p.digits (n - (k + 1))).sum ∧
    (p - 1) * (n.centralBinom).factorization p + (p.digits (2 * n)).sum =
      2 * (p.digits n).sum ∧
    ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p ↔
      (k + 1) + (p.digits (n - (k + 1))).sum + (p.digits (2 * n)).sum ≤
        3 * (p.digits n).sum) ∧
    ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p →
      k + 2 ≤ 3 * (p.digits n).sum)) ∧
  (∀ k n : ℕ, k < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
        (k + 1) + (p.digits (n - (k + 1))).sum + (p.digits (2 * n)).sum ≤
          3 * (p.digits n).sum))

/-- Core: existence of `n > k` satisfying Legendre's three-point digit-sum inequality
`(k + 1) + s_p(n - k - 1) + s_p(2n) ≤ 3 * s_p(n)` at every prime divisor of
`n.descFactorial (k + 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    ∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
      (k + 1) + (p.digits (n - (k + 1))).sum + (p.digits (2 * n)).sum ≤
        3 * (p.digits n).sum

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, h_iff⟩ h2 k
  obtain ⟨n, hkn, hcond⟩ := h2 k
  exact ⟨n, (h_iff k n hkn).mpr hcond⟩

end OMA.R_Erdos396_erdos_396_R46
