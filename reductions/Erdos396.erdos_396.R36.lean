import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R36 of Erdős Problem 396

/-!
# Sub-Cubic `(2n)^(1/3)` Two-Carry Valuation Law, Squarefree Forcing, and `O(n^(1/3))` Cutoff (`R36`)

We reduce Erdős Problem 396 via the **Erdős–Graham–Ruzsa–Straus / Pomerance sub-cubic (`2 * n < p ^ 3`)
two-carry valuation law**, pushing the full-valuation cutoff all the way down from `O(n^(1/2))` to
**`O(n^(1/3))` (`p ≤ 2 * k ∨ p ^ 3 ≤ 2 * n`)**:

1. **Exact Sub-Cubic Two-Carry Formula, First-Carry Vanishing, & Squarefree Second-Carry Law (`H1`)**:
   - **(Exact Two-Carry Law for `2 * n < p ^ 3`)**: for all `n : ℕ` and every prime `p` with
     `2 * n < p ^ 3`,
     `(n.centralBinom).factorization p = (if p ≤ 2 * (n % p) then 1 else 0) + (if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0)`;
   - **(Automatic First-Carry Extinction & Squarefree Second-Carry Criterion)**: for all `k < n` and
     every prime `p` with `2 * k < p` and `2 * n < p ^ 3`, whenever `p ∣ n.descFactorial (k + 1)`
     the remainder `n % p ≤ k` satisfies `2 * (n % p) < p`, extinguishing the `j = 1` Kummer carry so
     `(n.centralBinom).factorization p = if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0`, and consequently
     `(n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p` holds **if and only if**
     `p ∣ n.descFactorial (k + 1) → ¬ p ^ 2 ∣ n.descFactorial (k + 1) ∧ p ^ 2 ≤ 2 * (n % p ^ 2)`;
   - **(Exact `O(n^(1/3))` Cutoff Equivalence)**: for all `k < n`, `n.descFactorial (k + 1) ∣ n.centralBinom`
     holds iff sub-cubic primes (`p ≤ 2 * k ∨ p ^ 3 ≤ 2 * n`) satisfy valuation dominance while
     super-cubic primes (`2 * k < p` and `2 * n < p ^ 3`) satisfy squarefreeness and the `p ^ 2` carry bound.
2. **Equivalent `O(n^(1/3))` Core (`main`)**:
   via `H1`, finding `n` with `n.descFactorial (k + 1) ∣ n.centralBinom` reduces to the `O(n^(1/3))`
   sub-cubic prime range paired with squarefree `p ^ 2`-carry control above `max (2 * k) ⌊(2n)^(1/3)⌋`.
-/

namespace OMA.R_Erdos396_erdos_396_R36

/-- Sub-cubic two-carry central-binomial formula (`2 * n < p ^ 3`), first-carry extinction and
squarefree `p ^ 2`-carry characterization (`2 * k < p` and `2 * n < p ^ 3`), and exact `O(n^(1/3))`
divisibility equivalence. -/
def H1 : Prop :=
  (∀ n p : ℕ, p.Prime → 2 * n < p ^ 3 →
    (n.centralBinom).factorization p =
      (if p ≤ 2 * (n % p) then 1 else 0) + (if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0)) ∧
  (∀ k n p : ℕ, k < n → p.Prime → 2 * k < p → 2 * n < p ^ 3 →
    (p ∣ n.descFactorial (k + 1) →
      (n.centralBinom).factorization p = if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0) ∧
    ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p ↔
      (p ∣ n.descFactorial (k + 1) →
        ¬ p ^ 2 ∣ n.descFactorial (k + 1) ∧ p ^ 2 ≤ 2 * (n % p ^ 2)))) ∧
  (∀ k n : ℕ, k < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ((∀ p : ℕ, p.Prime → (p ≤ 2 * k ∨ p ^ 3 ≤ 2 * n) →
          (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
        ∀ p : ℕ, p.Prime → 2 * k < p → 2 * n < p ^ 3 →
          p ∣ n.descFactorial (k + 1) →
            ¬ p ^ 2 ∣ n.descFactorial (k + 1) ∧ p ^ 2 ≤ 2 * (n % p ^ 2))))

/-- Equivalent `O(n^(1/3))` core: valuation dominance up to `p ≤ 2 * k ∨ p ^ 3 ≤ 2 * n` paired with
squarefreeness and single `p ^ 2`-carry dominance across `2 * k < p` and `2 * n < p ^ 3`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    (∀ p : ℕ, p.Prime → (p ≤ 2 * k ∨ p ^ 3 ≤ 2 * n) →
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
    ∀ p : ℕ, p.Prime → 2 * k < p → 2 * n < p ^ 3 →
      p ∣ n.descFactorial (k + 1) →
        ¬ p ^ 2 ∣ n.descFactorial (k + 1) ∧ p ^ 2 ≤ 2 * (n % p ^ 2)

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, _, h_iff⟩ h2 k
  obtain ⟨n, hkn, hsub, hsup⟩ := h2 k
  exact ⟨n, (h_iff k n hkn).mpr ⟨hsub, hsup⟩⟩

end OMA.R_Erdos396_erdos_396_R36
