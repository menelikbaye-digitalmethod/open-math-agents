import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R27 of Erdős Problem 396

/-!
# Erdős Middle-Third Prime Exclusion, Prime-Gap Window Forcing, and `2n / 3` Smoothness Cutoff (`R27`)

We reduce Erdős Problem 396 via **Erdős's middle-third prime exclusion theorem** on `(2n / 3, n]`
and the induced prime-free consecutive window `[n - k, n]`:

1. **Middle-Third Prime Exclusion & Prime-Gap Window Characterization (`H1`)**:
   - **(Middle-Third Exclusion)**: for every `n ≥ 3` and every prime `p` with `2 * n < 3 * p` and
     `p ≤ n`, `(n.centralBinom).factorization p = 0` and `¬ p ∣ n.centralBinom`;
   - **(Upper-Third Divisor Equivalence)**: for all `k < n` and every prime `p` with
     `2 * n < 3 * p`, `p ∣ n.descFactorial (k + 1) ↔ p ∈ Finset.Icc (n - k) n`;
   - **(Prime-Free Window Necessity)**: whenever `3 ≤ n`, `k < n`, `3 * k < n`, and
     `n.descFactorial (k + 1) ∣ n.centralBinom`, every integer `m ∈ Finset.Icc (n - k) n` is
     composite (`¬ m.Prime`).
2. **Unconditional Elimination of All Primes `p > 2n / 3` (`main`)**:
   coupling the necessary composite-window condition `∀ m ∈ Finset.Icc (n - k) n, ¬ m.Prime` with
   the upper-third divisor equivalence eliminates **every** prime `p` satisfying `2 * n < 3 * p`
   simultaneously (both `(2n / 3, n]` and `(n, ∞)`), reducing Erdős Problem 396 strictly to primes
   `3 * p ≤ 2 * n`.
-/

namespace OMA.R_Erdos396_erdos_396_R27

/-- Erdős's middle-third prime exclusion on `(2n / 3, n]`, exact `[n - k, n]` membership
characterization for primes `p > 2n / 3` dividing `n.descFactorial (k + 1)`, and composite-window
necessity when `3 * k < n`. -/
def H1 : Prop :=
  (∀ n p : ℕ, 3 ≤ n → p.Prime → 2 * n < 3 * p → p ≤ n →
    (n.centralBinom).factorization p = 0 ∧ ¬ p ∣ n.centralBinom) ∧
  (∀ k n p : ℕ, k < n → p.Prime → 2 * n < 3 * p →
    (p ∣ n.descFactorial (k + 1) ↔ p ∈ Finset.Icc (n - k) n)) ∧
  (∀ k n : ℕ, 3 ≤ n → k < n → 3 * k < n →
    n.descFactorial (k + 1) ∣ n.centralBinom →
    ∀ m ∈ Finset.Icc (n - k) n, ¬ m.Prime)

/-- Prime-gap window condition on `[n - k, n]` paired with valuation dominance restricted to primes
`3 * p ≤ 2 * n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    (∀ m ∈ Finset.Icc (n - k) n, ¬ m.Prime) ∧
    ∀ p : ℕ, p.Prime → 3 * p ≤ 2 * n →
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p

lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) : n.descFactorial m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ]
    exact mul_ne_zero (by omega) (ih (by omega))

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, h_iff, _⟩ h2 k
  obtain ⟨n, hkn, hcomp, hlow⟩ := h2 k
  refine ⟨n, ?_⟩
  have hdf_nz : n.descFactorial (k + 1) ≠ 0 := descFactorial_ne_zero_of_le (by omega)
  have hcb_nz : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hdf_nz hcb_nz]
  intro p
  by_cases hp : p.Prime
  · by_cases hle : 3 * p ≤ 2 * n
    · exact hlow p hp hle
    · push Not at hle
      have hnot_dvd : ¬ p ∣ n.descFactorial (k + 1) := by
        intro hd
        have hmem := (h_iff k n p hkn hp hle).mp hd
        exact hcomp p hmem hp
      rw [Nat.factorization_eq_zero_of_not_dvd hnot_dvd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R27
