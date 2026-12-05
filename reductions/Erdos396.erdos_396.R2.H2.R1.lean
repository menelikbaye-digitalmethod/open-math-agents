import OMAReductions.R_Erdos396_erdos_396_R2
import Mathlib

/-!
# Base-`p` Digit-Carry Sieve Reduction for Erdős 396 (`R2.H2.R1`)

We reduce `OMA.R_Erdos396_erdos_396_R2.H2` into:
1. `H1` (Kummer base-`p` digit-carry criterion): if some base-`p` digit `(n / p ^ r) % p`
   of `n` is at least `⌈p / 2⌉` (i.e. `p ≤ 2 * ((n / p ^ r) % p)`), then `p ∣ n.centralBinom`.
2. `H2` (Shifted linear-factor base-`p` digit sieve): for every `k`, there is a prime cutoff
   `B > k` (`2 ≤ B`) such that for every `B`-smooth modulus `M > k + 1`, quadratically/linearly
   many progression endpoints `n = M * (t + 1) - 1` have a base-`p` carry digit for every prime
   `p > B` dividing any individual factor `n - i` (`i ≤ k`).
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1

open Finset

/-- Kummer base-`p` digit-carry sufficiency for central binomial divisibility. -/
def H1 : Prop :=
  ∀ n p r : ℕ, p.Prime → p ≤ 2 * ((n / p ^ r) % p) → p ∣ n.centralBinom

/-- Base-`p` digit-carry sieve across shifted linear progression factors `M * (t + 1) - 1 - i`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)

lemma descFactorial_eq_prod_range (n m : ℕ) :
    n.descFactorial m = ∏ i ∈ range m, (n - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]

lemma exists_shift_dvd_of_prime_dvd_descFactorial {n k p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ n.descFactorial (k + 1)) :
    ∃ i ≤ k, p ∣ n - i := by
  rw [descFactorial_eq_prod_range] at hdvd
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
  exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), hpi⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B, h2B, hkB, hBM⟩ := h2 k
  refine ⟨B, h2B, hkB, fun M hkM hsmooth => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := hBM M hkM hsmooth
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp => ?_⟩
  dsimp only
  intro hdvd
  obtain ⟨i, hik, hpi⟩ := exists_shift_dvd_of_prime_dvd_descFactorial hp hdvd
  obtain ⟨r, hr⟩ := hG t ht p hp hBp i hik hpi
  exact h1 (M * (t + 1) - 1) p r hp hr

end OMA.R_Erdos396_erdos_396_R2_H2_R1
