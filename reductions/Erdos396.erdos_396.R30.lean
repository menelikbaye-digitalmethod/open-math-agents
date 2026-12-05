import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R30 of Erdős Problem 396

/-!
# Lucas Digitwise Binomial Congruence and Fine–Lucas Half-Base Digit Criterion (`R30`)

We reduce Erdős Problem 396 via **Lucas's modulo-`p` digitwise binomial theorem** and the
**Fine–Lucas half-base digit threshold** (`p ∣ n.centralBinom ↔ ∃ i < a, p ≤ 2 * ((n / p ^ i) % p)`):

1. **Lucas Digitwise Product, Fine–Lucas Threshold, & Squarefree Cutoff (`H1`)**:
   - **(Lucas's Theorem & Fine–Lucas High-Digit Criterion)**: for every `n, a : ℕ` and prime `p`
     with `2 * n < p ^ a`,
     `n.centralBinom % p =
       (∏ i ∈ Finset.range a, (((2 * n) / p ^ i) % p).choose ((n / p ^ i) % p)) % p`
     and
     `p ∣ n.centralBinom ↔ ∃ i ∈ Finset.range a, p ≤ 2 * ((n / p ^ i) % p)`;
   - **(Squarefree Radical Split Above `max(k, ⌊√n⌋)`)**: for all `k < n` and every prime
     `p > max k (Nat.sqrt n)`, `(n.descFactorial (k + 1)).factorization p ≤ 1`; consequently,
     `n.descFactorial (k + 1) ∣ n.centralBinom` holds **if and only if**
     1. for every prime `p ≤ max k (Nat.sqrt n)`,
        `(n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p`, and
     2. for every prime `p > max k (Nat.sqrt n)` dividing `n.descFactorial (k + 1)`, `n` possesses
        at least one base-`p` digit at or above `⌈p / 2⌉`:
        `∃ i ∈ Finset.range (Nat.log p (2 * n) + 1), p ≤ 2 * ((n / p ^ i) % p)`.
2. **Equivalent Half-Base Digit-Threshold Core (`main`)**:
   via `H1`, Erdős Problem 396 reduces directly to sub-`max(k, ⌊√n⌋)` prime-power dominance paired
   with the pure Fine–Lucas base-`p` high-digit witness above `max k (Nat.sqrt n)`.
-/

namespace OMA.R_Erdos396_erdos_396_R30

open Finset
open scoped BigOperators

/-- Lucas's modulo-`p` digitwise central-binomial congruence, Fine–Lucas half-base digit divisibility
equivalence, and exact `max k (Nat.sqrt n)` radical-plus-high-digit characterization. -/
def H1 : Prop :=
  (∀ n p a : ℕ, p.Prime → 2 * n < p ^ a →
    n.centralBinom % p =
      (∏ i ∈ Finset.range a, (((2 * n) / p ^ i) % p).choose ((n / p ^ i) % p)) % p ∧
    (p ∣ n.centralBinom ↔ ∃ i ∈ Finset.range a, p ≤ 2 * ((n / p ^ i) % p))) ∧
  (∀ k n : ℕ, k < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ((∀ p : ℕ, p.Prime → p ≤ max k (Nat.sqrt n) →
          (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
        ∀ p : ℕ, p.Prime → max k (Nat.sqrt n) < p → p ∣ n.descFactorial (k + 1) →
          ∃ i ∈ Finset.range (Nat.log p (2 * n) + 1), p ≤ 2 * ((n / p ^ i) % p))))

/-- Equivalent Fine–Lucas high-digit core above `max k (Nat.sqrt n)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ max k (Nat.sqrt n) →
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
    ∀ p : ℕ, p.Prime → max k (Nat.sqrt n) < p → p ∣ n.descFactorial (k + 1) →
      ∃ i ∈ Finset.range (Nat.log p (2 * n) + 1), p ≤ 2 * ((n / p ^ i) % p)

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, h_equiv⟩ h2 k
  obtain ⟨n, hkn, hlow, hhigh⟩ := h2 k
  exact ⟨n, (h_equiv k n hkn).mpr ⟨hlow, hhigh⟩⟩

end OMA.R_Erdos396_erdos_396_R30
