import OMAReductions.R_Erdos396_erdos_396_R2
import Mathlib

-- Reduction Erdos396.erdos_396.R2.H2.R4 of step Erdos396.erdos_396.R2.H2

/-!
# Residue-Window & Odd-Multiple Scale Reduction for Erdős 396 (`R2.H2.R4`)

This reduction attacks `OMA.R_Erdos396_erdos_396_R2.H2` via the exact descending-factorial residue
characterization and odd-multiple prime-power windows:

1. **Unconditional descending-factorial residue iff**: For every prime `p > k` and `n ≥ k`,
   `p ∣ n.descFactorial (k + 1)` if and only if `n % p ≤ k` (and `i = n % p` is the unique shift
   in `{0, ..., k}` with `p ∣ n - i`).
2. **`H1` (Odd-multiple window sufficiency and square-root smoothness necessity)**:
   - If `2 * n` falls in an odd multiple window `[(2 * m + 1) * p ^ j, (2 * m + 2) * p ^ j)` at
     some prime-power scale `p ^ j` (`j ≥ 1`), then `p ∣ n.centralBinom`.
   - Conversely, whenever `p > 2 * k`, `k ≤ n`, `p ∣ n.descFactorial (k + 1)`, and `2 * n < p ^ 2`,
     we have `¬ (p ∣ n.centralBinom)`, proving that every witness must be `√(2n)`-smooth on its
     descending-factorial window.
3. **`H2` (Smooth-window odd-multiple progression sieve)**: For every `k`, there exists a prime
   cutoff `B ≥ 2 * k + 2` such that on any `B`-smooth progression `n = M * (t + 1) - 1`, enough
   endpoints `t ∈ G ⊆ range T` satisfy `p ^ 2 ≤ 2 * n` and land `2 * n` inside an odd-multiple
   window `[(2 * m + 1) * p ^ j, (2 * m + 2) * p ^ j)` (`j ≥ 2`) for every prime `p > B` with
   `n % p ≤ k`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R4

open Finset

/-- Unconditional residue characterization of prime divisibility of a descending factorial:
when `p > k` is prime and `k ≤ n`, `p ∣ n.descFactorial (k + 1)` iff `n % p ≤ k`. -/
theorem prime_dvd_descFactorial_iff_mod_le {n k p : ℕ} (hp : p.Prime) (hkp : k < p) (hkn : k ≤ n) :
    p ∣ n.descFactorial (k + 1) ↔ n % p ≤ k := by
  have hprod : n.descFactorial (k + 1) = ∏ i ∈ Finset.range (k + 1), (n - i) := by
    induction k with
    | zero => simp [Nat.descFactorial]
    | succ k ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih (by omega) (by omega), mul_comm]
  rw [hprod, hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨i, hi, hdvd⟩
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hni : n - i + i = n := Nat.sub_add_cancel (by omega)
    have hmod_eq : n % p = i % p := by
      calc
        n % p = (n - i + i) % p := by rw [hni]
        _ = ((n - i) % p + i % p) % p := Nat.add_mod _ _ _
        _ = (0 + i % p) % p := by rw [Nat.mod_eq_zero_of_dvd hdvd]
        _ = i % p := by simp
    rw [hmod_eq, Nat.mod_eq_of_lt (by omega)]
    exact hik
  · intro hmod
    refine ⟨n % p, Finset.mem_range.mpr (by omega), ?_⟩
    have hsub : n - n % p = p * (n / p) := by
      have hdiv := Nat.div_add_mod n p
      omega
    rw [hsub]
    exact dvd_mul_right p (n / p)

/-- Odd-multiple window sufficiency for `p ∣ C(2n, n)` together with the `2 * n < p ^ 2`
square-root smoothness obstruction for primes `p > 2 * k` dividing `n.descFactorial (k + 1)`. -/
def H1 : Prop :=
  (∀ n p j m : ℕ, p.Prime → 1 ≤ j →
      (2 * m + 1) * p ^ j ≤ 2 * n → 2 * n < (2 * m + 2) * p ^ j →
      p ∣ n.centralBinom) ∧
  (∀ k n p : ℕ, p.Prime → 2 * k < p → k ≤ n →
      p ∣ n.descFactorial (k + 1) → 2 * n < p ^ 2 →
      ¬ p ∣ n.centralBinom)

/-- Smooth odd-multiple progression sieve: for every `k`, there exists `B ≥ 2 * k + 2` such that
every `B`-smooth progression `n = M * (t + 1) - 1` admits a large set `G ⊆ range T` where every
prime `p > B` with `n % p ≤ k` satisfies `p ^ 2 ≤ 2 * n` and places `2 * n` in an odd-multiple
window at scale `p ^ j` (`j ≥ 2`). -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p →
        let n := M * (t + 1) - 1
        n % p ≤ k →
        p ^ 2 ≤ 2 * n ∧
          ∃ j m : ℕ, 2 ≤ j ∧ (2 * m + 1) * p ^ j ≤ 2 * n ∧ 2 * n < (2 * m + 2) * p ^ j

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2.H2 := by
  intro ⟨hodd, _⟩ h2 k
  obtain ⟨B, hB, hM⟩ := h2 k
  refine ⟨B, by omega, by omega, ?_⟩
  intro M hMk hsm
  obtain ⟨T, G, hGT, hcard, hG⟩ := hM M hMk hsm
  refine ⟨T, G, hGT, hcard, ?_⟩
  intro t ht p hp hBp n hdvd
  have hkn : k ≤ M * (t + 1) - 1 := by
    have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    omega
  have hmod : (M * (t + 1) - 1) % p ≤ k :=
    (prime_dvd_descFactorial_iff_mod_le hp (by omega) hkn).mp hdvd
  obtain ⟨_, j, m, hj2, hlo, hhi⟩ := hG t ht p hp hBp hmod
  exact hodd (M * (t + 1) - 1) p j m hp (by omega) hlo hhi

end OMA.R_Erdos396_erdos_396_R2_H2_R4
