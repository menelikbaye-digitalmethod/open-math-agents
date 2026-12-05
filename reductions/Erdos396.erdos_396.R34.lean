import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R34 of Erdős Problem 396

/-!
# Erdős–Chebyshev Prime-Power Ceiling (`p ^ v_p ≤ 2n`) and Above-`k` Ultrametric Termwise Split (`R34`)

We reduce Erdős Problem 396 via **Erdős's Bertrand-postulate prime-power ceiling** on central
binomial coefficients and the **exact above-`k` ultrametric maximum identity** on consecutive windows:

1. **Erdős Prime-Power Ceiling & Above-`k` Termwise Equivalence (`H1`)**:
   - **(Erdős–Chebyshev Prime-Power Ceiling)**: for every `n ≥ 1` and every prime `p`,
     `(n.centralBinom).factorization p ≤ Nat.log p (2 * n)` and
     `p ^ ((n.centralBinom).factorization p) ≤ 2 * n`;
   - **(Exact Above-`k` Ultrametric Law)**: for all `k < n` and every prime `p > k` (including
     `k < p ≤ ⌊√n⌋` with arbitrarily high prime powers), at most one shift `i ≤ k` is divisible by `p`,
     so `(n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p` holds iff
     `(n - i).factorization p ≤ (n.centralBinom).factorization p` for every `i ∈ Finset.range (k + 1)`
     individually;
   - **(Bounded-Prime `p ≤ k` vs Individual-Term `p > k` Equivalence)**: consequently, for all `k < n`,
     `n.descFactorial (k + 1) ∣ n.centralBinom` holds iff bounded primes `p ≤ k` satisfy full-product
     valuation dominance while primes `p > k` satisfy individual-term valuation dominance.
2. **Reduction to Bounded `p ≤ k` + Termwise `p > k` Dominance (`main`)**:
   applying the exact split reduces `Erdos396.erdos_396` to finding `n > k` with full-product control
   only on the fixed finite set of primes `p ≤ k` and single-factor control on `p > k`.
-/

namespace OMA.R_Erdos396_erdos_396_R34

/-- Erdős's prime-power ceiling `p ^ ((n.centralBinom).factorization p) ≤ 2 * n` (`1 ≤ n`) and exact
split of `n.descFactorial (k + 1) ∣ n.centralBinom` into `p ≤ k` product valuations plus `p > k`
individual-shift valuations. -/
def H1 : Prop :=
  (∀ n p : ℕ, 1 ≤ n → p.Prime →
    (n.centralBinom).factorization p ≤ Nat.log p (2 * n) ∧
    p ^ ((n.centralBinom).factorization p) ≤ 2 * n) ∧
  (∀ k n : ℕ, k < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ((∀ p : ℕ, p.Prime → p ≤ k →
          (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
        ∀ p : ℕ, p.Prime → k < p → ∀ i ∈ Finset.range (k + 1),
          (n - i).factorization p ≤ (n.centralBinom).factorization p)))

/-- Existence of `n > k` satisfying full-product valuation dominance on the fixed set `p ≤ k` and
individual-shift valuation dominance on `p > k`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k →
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
    ∀ p : ℕ, p.Prime → k < p → ∀ i ∈ Finset.range (k + 1),
      (n - i).factorization p ≤ (n.centralBinom).factorization p

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, h_iff⟩ h2 k
  obtain ⟨n, hkn, hlow, hhigh⟩ := h2 k
  exact ⟨n, (h_iff k n hkn).mpr ⟨hlow, hhigh⟩⟩

end OMA.R_Erdos396_erdos_396_R34
