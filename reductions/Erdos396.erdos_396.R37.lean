import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R37 of Erdős Problem 396

/-!
# Arbitrary-Depth Harmonic Band Law and `n / (M + 1)` Linear-Fraction Cutoff (`R37`)

We reduce Erdős Problem 396 across **all harmonic octaves `(n / (m + 1), n / m]` simultaneously**
(`1 ≤ m ≤ M` for any chosen depth `M ≥ 1`), unifying every forbidden band `(2n / (2m + 1), n / m]`
and every automatic carry band `(n / (m + 1), 2n / (2m + 1)]` to cut full valuation verification
down to an arbitrarily small linear fraction **`p ≤ max (max k (2 * (M + 1))) (n / (M + 1))`**:

1. **Universal `m`-th Harmonic Band Law & `n / (M + 1)` Cutoff Equivalence (`H1`)**:
   - **(Exact `m`-th Harmonic Band Valuation Law)**: for every `m ≥ 1`, `k < n`, and prime `p` with
     `2 * (m + 1) ≤ p`, `k < p`, and `m * p ≤ n < (m + 1) * p`,
     `(n.centralBinom).factorization p = (if (2 * m + 1) * p ≤ 2 * n then 1 else 0)` and
     `(n.descFactorial (k + 1)).factorization p ≤ 1` (paying every prime in the lower half
     `(n / (m + 1), 2n / (2m + 1)]` automatically, even when `k ≥ p / 2`);
   - **(Arbitrary-Depth `n / (M + 1)` Equivalence)**: for every `M ≥ 1` and `k < n`, setting
     `B = max (max k (2 * (M + 1))) (n / (M + 1))`, `n.descFactorial (k + 1) ∣ n.centralBinom`
     holds **if and only if** no prime `p > B` in any of the `M` forbidden bands
     `m * p ≤ n ∧ 2 * n < (2 * m + 1) * p` (`1 ≤ m ≤ M`) divides `n.descFactorial (k + 1)`, and
     valuation dominance holds up to `p ≤ B`.
2. **Arbitrary-Depth Harmonic Core (`main`)**:
   via `H1`, it suffices for each `k` to exhibit some harmonic depth `M ≥ 1` and `n > k` avoiding
   the first `M` forbidden bands above `B` and satisfying valuation dominance up to `B`.
-/

namespace OMA.R_Erdos396_erdos_396_R37

/-- Exact `m`-th harmonic band `0–1` valuation law (`m * p ≤ n < (m + 1) * p`) and arbitrary-depth
`n / (M + 1)` linear-fraction divisibility equivalence across all `1 ≤ m ≤ M`. -/
def H1 : Prop :=
  (∀ m k n p : ℕ, 1 ≤ m → k < n → p.Prime → 2 * (m + 1) ≤ p → k < p →
    m * p ≤ n → n < (m + 1) * p →
    (n.centralBinom).factorization p = (if (2 * m + 1) * p ≤ 2 * n then 1 else 0) ∧
    (n.descFactorial (k + 1)).factorization p ≤ 1) ∧
  (∀ M k n : ℕ, 1 ≤ M → k < n →
    let B := max (max k (2 * (M + 1))) (n / (M + 1))
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ((∀ m : ℕ, 1 ≤ m → m ≤ M → ∀ p : ℕ, p.Prime → B < p →
          m * p ≤ n → 2 * n < (2 * m + 1) * p → ¬ p ∣ n.descFactorial (k + 1)) ∧
        ∀ p : ℕ, p.Prime → p ≤ B →
          (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p)))

/-- Arbitrary-depth harmonic core: existence of `M ≥ 1` and `n > k` avoiding the first `M`
harmonic forbidden bands above `max (max k (2 * (M + 1))) (n / (M + 1))` with valuation dominance
up to that cutoff. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ M n : ℕ,
    1 ≤ M ∧ k < n ∧
    let B := max (max k (2 * (M + 1))) (n / (M + 1))
    (∀ m : ℕ, 1 ≤ m → m ≤ M → ∀ p : ℕ, p.Prime → B < p →
      m * p ≤ n → 2 * n < (2 * m + 1) * p → ¬ p ∣ n.descFactorial (k + 1)) ∧
    ∀ p : ℕ, p.Prime → p ≤ B →
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, h_iff⟩ h2 k
  obtain ⟨M, n, hM, hkn, hforb, hlow⟩ := h2 k
  exact ⟨n, (h_iff M k n hM hkn).mpr ⟨hforb, hlow⟩⟩

end OMA.R_Erdos396_erdos_396_R37
