import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3
import Mathlib

/-!
# Super-Polylogarithmic Dominance on Doubly-Exponential Condensed Intervals (`4^(2^m)`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3.H1` into:

1. `H1` (extremal contrapositive AP extraction): any `S ⊆ [1, N]` with `r k N < S.card`
   (`k ≥ 4`) contains a positive-step `k`-term progression.
2. `H2` (super-polylogarithmic interval saving): for each `k ≥ 4`, there exist `A > 1` and
   `c > 0` such that eventually `r k N ≤ N * exp(-c * (log log N)^A)`.

Along `N_m = 4 ^ (2 ^ m)`, `log (log N_m) ≥ m * log 2`, so `c * (log log N_m)^A` grows
super-linearly (`m^A`) and strictly dominates `log (2^m * (m + 1)^2) < 4 * m`, forcing
`r k N_m < S.card`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R3

open Erdos142 Filter Real
open scoped Topology

/-- Extremal contrapositive extraction of a positive-step `k`-AP from `r k N < S.card`. -/
def H1 : Prop :=
  ∀ k N : ℕ, 4 ≤ k → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → r k N < S.card →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

/-- Super-polylogarithmic upper bound on `r k N` for `k ≥ 4`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3.H1 := by
  intro h1 h2 k hk
  obtain ⟨A, c, hA, hc, hN_ev⟩ := h2 k hk
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hN_ev
  let η : ℝ := A - 1
  have hη : 0 < η := by dsimp [η]; linarith
  have hA_pos : 0 < A := by linarith
  let α : ℝ := Real.log 2
  have hα : 0 < α := Real.log_pos (by norm_num)
  have hcα : 0 < c * α ^ A := mul_pos hc (Real.rpow_pos_of_pos hα A)
  have htend : Tendsto (fun m : ℕ => (m : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max N₀ 4),
    htend.eventually_ge_atTop (4 / (c * α ^ A))] with m hm_ge hm_pow S hS hgt
  have hmN0 : N₀ ≤ m := (le_max_left N₀ 4).trans hm_ge
  have hm4 : 4 ≤ m := (le_max_right N₀ 4).trans hm_ge
  have hm_r4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by linarith
  let N : ℕ := 4 ^ (2 ^ m)
  have hN_ge_N0 : N₀ ≤ N := by
    have h1 : m < 2 ^ m := Nat.lt_pow_self (by norm_num)
    have h2 : 2 ^ m < 4 ^ (2 ^ m) := Nat.lt_pow_self (by norm_num)
    omega
  have hrN : (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) :=
    hN₀ N hN_ge_N0
  have hN_cast : (N : ℝ) = (4 : ℝ) ^ (2 ^ m) := by dsimp [N]; push_cast; rfl
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by rw [hN_cast]; positivity
  have hlog4_gt1 : 1 < Real.log 4 := by
    have h4 : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h4
  have hlogN_ge : (2 : ℝ) ^ m ≤ Real.log (N : ℝ) := by
    rw [hN_cast, Real.log_pow]
    push_cast
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    nlinarith
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hllN_ge : (m : ℝ) * α ≤ Real.log (Real.log (N : ℝ)) := by
    have hl := Real.log_le_log h2m_pos hlogN_ge
    rwa [Real.log_pow] at hl
  have hmα_pos : 0 < (m : ℝ) * α := mul_pos hm_rpos hα
  have hrpow_ge : ((m : ℝ) * α) ^ A ≤ Real.log (Real.log (N : ℝ)) ^ A :=
    Real.rpow_le_rpow hmα_pos.le hllN_ge hA_pos.le
  have hsplit_pow : ((m : ℝ) * α) ^ A = (m : ℝ) * (m : ℝ) ^ η * α ^ A := by
    rw [Real.mul_rpow hm_rpos.le hα.le]
    have hA_eq : A = 1 + η := by dsimp [η]; ring
    rw [hA_eq, Real.rpow_add hm_rpos, Real.rpow_one]
  have h4m_le : 4 * (m : ℝ) ≤ c * Real.log (Real.log (N : ℝ)) ^ A := by
    have h1 : 4 ≤ (m : ℝ) ^ η * (c * α ^ A) := (div_le_iff₀ hcα).mp hm_pow
    have h2 := mul_le_mul_of_nonneg_left hrpow_ge hc.le
    rw [hsplit_pow] at h2
    nlinarith
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2m_le_expm : (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
    calc
      (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2_le_exp1 m
      _ = Real.exp ((m : ℝ) * 1) := (Real.exp_nat_mul 1 m).symm
      _ = Real.exp (m : ℝ) := by ring_nf
  have hm1_sq_le : ((m : ℝ) + 1) ^ 2 ≤ Real.exp (2 * (m : ℝ)) := by
    have h1 : (m : ℝ) + 1 ≤ Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
    calc
      ((m : ℝ) + 1) ^ 2 ≤ (Real.exp (m : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (m : ℝ) * Real.exp (m : ℝ) := sq _
      _ = Real.exp (2 * (m : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hfac_lt : (2 : ℝ) ^ m * ((m : ℝ) + 1) ^ 2 < Real.exp (4 * (m : ℝ)) := by
    calc
      (2 : ℝ) ^ m * ((m : ℝ) + 1) ^ 2
        ≤ Real.exp (m : ℝ) * Real.exp (2 * (m : ℝ)) :=
          mul_le_mul h2m_le_expm hm1_sq_le (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (3 * (m : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ < Real.exp (4 * (m : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
  have hprod_lt_N : (2 : ℝ) ^ m * (r k N : ℝ) * ((m : ℝ) + 1) ^ 2 < (N : ℝ) := by
    have hexp_le : Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) ≤ Real.exp (-(4 * (m : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      (2 : ℝ) ^ m * (r k N : ℝ) * ((m : ℝ) + 1) ^ 2
        ≤ (2 : ℝ) ^ m * ((N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)) *
            ((m : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrN (by positivity)) (by positivity)
      _ ≤ (2 : ℝ) ^ m * ((N : ℝ) * Real.exp (-(4 * (m : ℝ)))) * ((m : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hN_rpos.le) (by positivity))
            (by positivity)
      _ = (N : ℝ) * (((2 : ℝ) ^ m * ((m : ℝ) + 1) ^ 2) * Real.exp (-(4 * (m : ℝ)))) := by ring
      _ < (N : ℝ) * (Real.exp (4 * (m : ℝ)) * Real.exp (-(4 * (m : ℝ)))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hfac_lt (Real.exp_pos _)) hN_rpos
      _ = (N : ℝ) := by rw [← Real.exp_add]; simp
  have hgt_r : (N : ℝ) < (2 : ℝ) ^ m * (S.card : ℝ) * ((m : ℝ) + 1) ^ 2 := by
    have hcast : ((2 ^ m * S.card * (m + 1) ^ 2 : ℕ) : ℝ) =
        (2 : ℝ) ^ m * (S.card : ℝ) * ((m : ℝ) + 1) ^ 2 := by push_cast; rfl
    rw [← hcast]
    exact_mod_cast hgt
  have hr_lt_S : r k N < S.card := by
    by_contra! hle
    have hle_r : (S.card : ℝ) ≤ (r k N : ℝ) := by exact_mod_cast hle
    have h2 : (2 : ℝ) ^ m * (S.card : ℝ) * ((m : ℝ) + 1) ^ 2 ≤
        (2 : ℝ) ^ m * (r k N : ℝ) * ((m : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle_r (by positivity))
        (by positivity)
    linarith
  exact h1 k N hk S hS hr_lt_S

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R3
