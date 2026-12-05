import OMAReductions.R_Erdos396_erdos_396_R2
import Mathlib

/-!
# Legendre Quotient-Step & Quadratic Smoothness Reduction for Erdős 396 (`R2.H2.R3`)

When `B ≥ 2 * k + 2` and a prime `p > B` divides `n - i` (`i ≤ k`), `n % p = i ≤ k < p / 2`,
so the bottom base-`p` digit never carries; any carry in `n + n` must occur at scale `p ^ j`
with `j ≥ 2`, forcing `p ^ 2 ≤ 2 * n` and a strict Legendre quotient jump
`2 * (n / p ^ j) < (2 * n) / p ^ j`.

We reduce `OMA.R_Erdos396_erdos_396_R2.H2` into:
1. `H1` (Legendre quotient-jump divisibility criterion): if `1 ≤ j` and
   `2 * (n / p ^ j) < (2 * n) / p ^ j` for a prime `p`, then `p ∣ n.centralBinom`.
2. `H2` (Higher-scale Legendre jump & `√(2n)`-smoothness sieve): for every `k`, there exists
   `B ≥ 2 * k + 2` such that on a `B`-smooth progression `n = M * (t + 1) - 1`, enough
   endpoints satisfy `p ^ 2 ≤ 2 * n` and a `j ≥ 2` Legendre jump at every prime `p > B`
   dividing any `n - i` (`i ≤ k`).
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3

open Finset

/-- Legendre quotient-jump sufficiency for central binomial divisibility. -/
def H1 : Prop :=
  ∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom

/-- Higher-scale (`j ≥ 2`) Legendre quotient-jump and `p ^ 2 ≤ 2 * n` smoothness sieve. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        p ^ 2 ≤ 2 * (M * (t + 1) - 1) ∧
          ∃ j : ℕ, 2 ≤ j ∧
            2 * ((M * (t + 1) - 1) / p ^ j) < (2 * (M * (t + 1) - 1)) / p ^ j

lemma descFactorial_eq_prod_range (n m : ℕ) :
    n.descFactorial m = ∏ i ∈ range m, (n - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B, hkB, hBM⟩ := h2 k
  refine ⟨B, by omega, by omega, fun M hkM hsmooth => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := hBM M hkM hsmooth
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp => ?_⟩
  dsimp only
  intro hdvd
  rw [descFactorial_eq_prod_range] at hdvd
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
  obtain ⟨_, j, hj2, hjump⟩ :=
    hG t ht p hp hBp i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hpi
  exact h1 (M * (t + 1) - 1) p j hp (by omega) hjump

end OMA.R_Erdos396_erdos_396_R2_H2_R3
