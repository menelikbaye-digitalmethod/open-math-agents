import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1
import Mathlib.NumberTheory.Chebyshev

-- Reduction Erdos30.erdos_30.R2.H2.R1.H1.R1.H2.R1 of step Erdos30.erdos_30.R2.H2.R1.H1.R1.H2
-- Credit: @Lexovian

/-!
# Short-interval prime extraction on `1/2 < δ ≤ 1` via Chebyshev `ψ - θ` stripping and BHP

The target step `OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1.H2` asks whether for every `1/2 < δ ≤ 1`,
eventually every `n` admits a genuine prime `p ∈ [n - n^δ / 8, n]`.

Inside this reduction we prove unconditionally:
1. **Prime extraction from `Chebyshev.theta` strict growth** (`exists_prime_of_theta_lt`):
   whenever `0 ≤ y` and `Chebyshev.theta y < Chebyshev.theta n`, there exists a prime `p ≤ n`
   with `y < p`.
2. **Prime-power stripping on `δ > 1/2`** (`prime_of_psi_diff`): using
   `Chebyshev.psi_sub_theta_le_mul_sqrt` (`ψ x - θ x ≤ C √x`) and `Chebyshev.theta_le_psi`, any
   short-interval von Mangoldt lower bound `ψ(n) - ψ(n - n^δ / 8) ≥ n^δ / 16` with `δ > 1/2`
   automatically overwhelms higher prime powers `O(√n)` and yields a genuine prime
   `p ∈ [n - n^δ / 8, n]`.

We split the resulting Chebyshev `ψ` positivity at the Baker–Harman–Pintz (2001) exponent `21/40`:
- `H1`: Published Baker–Harman–Pintz short-interval Chebyshev `ψ` lower bound on `21/40 < δ ≤ 1`.
- `H2`: Sub-BHP / zero-density short-interval Chebyshev `ψ` lower bound on `1/2 < δ ≤ 21/40`.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1

open Filter

/-- Baker–Harman–Pintz short-interval Chebyshev `ψ` lower bound on `21/40 < δ ≤ 1`. -/
def H1 : Prop :=
  ∀ δ : ℝ, (21 : ℝ) / 40 < δ → δ ≤ 1 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    (n : ℝ) ^ δ / 16 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ δ / 8)

/-- Sub-BHP short-interval Chebyshev `ψ` lower bound on `1/2 < δ ≤ 21/40`. -/
def H2 : Prop :=
  ∀ δ : ℝ, (1 : ℝ) / 2 < δ → δ ≤ (21 : ℝ) / 40 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    (n : ℝ) ^ δ / 16 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ δ / 8)

section Proof

lemma exists_prime_of_theta_lt {y : ℝ} {n : ℕ} (hy : 0 ≤ y)
    (hlt : Chebyshev.theta y < Chebyshev.theta (n : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ y ≤ (p : ℝ) := by
  by_contra hnone
  push Not at hnone
  have hsub : (Finset.Ioc 0 ⌊(n : ℝ)⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    rw [Nat.floor_natCast] at hp
    have hpy : (p : ℝ) < y := hnone p hp.2 hp.1.2
    exact ⟨⟨hp.1.1, (Nat.le_floor_iff hy).mpr hpy.le⟩, hp.2⟩
  have hle : Chebyshev.theta (n : ℝ) ≤ Chebyshev.theta y := by
    unfold Chebyshev.theta
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => Real.log_natCast_nonneg p)
  linarith

lemma target_of_psi_bound {δ : ℝ} (hδ_lo : (1 : ℝ) / 2 < δ) (hδ_hi : δ ≤ 1)
    (hpsi : ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
      (n : ℝ) ^ δ / 16 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ δ / 8)) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
      ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n : ℝ) - (n : ℝ) ^ δ / 8 ≤ (p : ℝ) := by
  obtain ⟨K1, hK1⟩ := hpsi
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hη : 0 < δ - (1 : ℝ) / 2 := by linarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ - (1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_ge_atTop (16 * (max C 0 + 1)))
  refine ⟨max (max K1 K2) 1, fun n hn => ?_⟩
  have hn1 : K1 ≤ n := (le_max_left K1 K2).trans ((le_max_left _ _).trans hn)
  have hn2 : K2 ≤ n := (le_max_right K1 K2).trans ((le_max_left _ _).trans hn)
  have hn_pos_nat : 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
  set y : ℝ := (n : ℝ) - (n : ℝ) ^ δ / 8
  have hpow_le_n : (n : ℝ) ^ δ ≤ (n : ℝ) := by
    calc
      (n : ℝ) ^ δ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hδ_hi
      _ = (n : ℝ) := Real.rpow_one _
  have hy_nn : 0 ≤ y := by dsimp [y]; linarith
  have hpsi_n := hK1 n hn1
  have hstrip_n : Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) ≤ C * Real.sqrt (n : ℝ) :=
    hC (n : ℝ)
  have htheta_le_y : Chebyshev.theta y ≤ Chebyshev.psi y := Chebyshev.theta_le_psi y
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have hsqrt_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hstrip_max : Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) ≤
      max C 0 * Real.sqrt (n : ℝ) :=
    hstrip_n.trans (mul_le_mul_of_nonneg_right hC_le hsqrt_nn)
  have hbig := hK2 n hn2
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hpow_gt : 16 * (max C 0 + 1) * Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ δ := by
    rw [Real.sqrt_eq_rpow]
    calc
      16 * (max C 0 + 1) * (n : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (n : ℝ) ^ (δ - (1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ ((δ - (1 : ℝ) / 2) + (1 : ℝ) / 2) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ δ := by ring_nf
  have hstrict : max C 0 * Real.sqrt (n : ℝ) < (n : ℝ) ^ δ / 16 := by nlinarith
  have htheta_lt : Chebyshev.theta y < Chebyshev.theta (n : ℝ) := by
    dsimp [y] at htheta_le_y ⊢
    linarith
  exact exists_prime_of_theta_lt hy_nn htheta_lt

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 δ hδ_lo hδ_hi
  by_cases hbhp : (21 : ℝ) / 40 < δ
  · exact target_of_psi_bound hδ_lo hδ_hi (h1 δ hbhp hδ_hi)
  · push Not at hbhp
    exact target_of_psi_bound hδ_lo hδ_hi (h2 δ hδ_lo hbhp)

end Proof

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1
