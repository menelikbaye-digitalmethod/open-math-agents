import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R39 of Erdős Problem 396

/-!
# Smooth–Rough Shift Factorization, Pairwise Coprime Rough Kernels, and Factorwise Divisibility (`R39`)

We reduce Erdős Problem 396 by decomposing every consecutive shift `n - i` (`0 ≤ i ≤ k`) into its
**`k`-smooth part** `S_k(n - i) = ∏_{p ≤ k} p ^ v_p(n - i)` and its **`k`-rough kernel**
`R_k(n - i) = (n - i) / S_k(n - i)`:

1. **Exact Smooth–Rough Split, Pairwise Coprimality, & Factorwise Divisibility (`H1`)**:
   for all `k < n`, setting `S_k(m) = ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ m.factorization p`:
   - **(Exact `k`-Smooth / `k`-Rough Separation)**: for every `i ∈ Finset.range (k + 1)`,
     `S_k(n - i) ∣ n - i` and no prime `p ≤ k` divides `(n - i) / S_k(n - i)`;
   - **(Pairwise Coprimality of Rough Kernels)**: for all `i, j ∈ Finset.range (k + 1)` with `i ≠ j`,
     `Nat.Coprime ((n - i) / S_k(n - i)) ((n - j) / S_k(n - j))`;
   - **(Pure Divisibility Equivalence)**: `n.descFactorial (k + 1) ∣ n.centralBinom` holds **if and
     only if** `(∏ i ∈ Finset.range (k + 1), S_k(n - i)) ∣ n.centralBinom` and **each** `k`-rough
     kernel `(n - i) / S_k(n - i)` (`i ∈ Finset.range (k + 1)`) individually divides `n.centralBinom`.
2. **Smooth-Product + Individual Rough-Kernel Core (`main`)**:
   via `H1`, Erdős Problem 396 reduces purely in terms of integer divisibility `∣` to controlling
   the `k`-smooth product alongside the `k + 1` pairwise coprime `k`-rough kernels individually.
-/

namespace OMA.R_Erdos396_erdos_396_R39

open Finset
open scoped BigOperators

/-- Smooth–rough factorization of `n - i`, pairwise coprimality of the `k + 1` rough kernels
`(n - i) / S_k(n - i)`, and exact factorwise divisibility equivalence. -/
def H1 : Prop :=
  ∀ k n : ℕ, k < n →
    let P_le := (Finset.range (k + 1)).filter Nat.Prime
    (∀ i ∈ Finset.range (k + 1),
      (∏ p ∈ P_le, p ^ (n - i).factorization p) ∣ (n - i) ∧
      ∀ q : ℕ, q.Prime → q ≤ k →
        ¬ q ∣ (n - i) / (∏ p ∈ P_le, p ^ (n - i).factorization p)) ∧
    (∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1), i ≠ j →
      Nat.Coprime
        ((n - i) / (∏ p ∈ P_le, p ^ (n - i).factorization p))
        ((n - j) / (∏ p ∈ P_le, p ^ (n - j).factorization p))) ∧
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ((∏ i ∈ Finset.range (k + 1), ∏ p ∈ P_le, p ^ (n - i).factorization p) ∣ n.centralBinom ∧
        ∀ i ∈ Finset.range (k + 1),
          ((n - i) / (∏ p ∈ P_le, p ^ (n - i).factorization p)) ∣ n.centralBinom))

/-- Equivalent divisibility core: `k`-smooth product divisibility paired with individual
divisibility of each pairwise coprime `k`-rough shift kernel into `n.centralBinom`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    let P_le := (Finset.range (k + 1)).filter Nat.Prime
    (∏ i ∈ Finset.range (k + 1), ∏ p ∈ P_le, p ^ (n - i).factorization p) ∣ n.centralBinom ∧
    ∀ i ∈ Finset.range (k + 1),
      ((n - i) / (∏ p ∈ P_le, p ^ (n - i).factorization p)) ∣ n.centralBinom

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  intro h1 h2 k
  obtain ⟨n, hkn, hsm, hrgh⟩ := h2 k
  exact ⟨n, (h1 k n hkn).2.2.mpr ⟨hsm, hrgh⟩⟩

end OMA.R_Erdos396_erdos_396_R39
