import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3
import Mathlib

/-!
# Dyadic-Scale Unwrap Reduction at the Convergent-Bertrand Threshold

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3.H2` (the prime-cyclic density bound
`C * p / (log p * (log log p) ^ 2)` for `k`-AP-free subsets `E ⊆ ZMod p`, `k ≥ 4`) into two
independent statements:

1. `H1` (cyclic-to-integer unwrap): every `k`-AP-free subset `E ⊆ ZMod p` (`k ≥ 4`) has size at
   most `r k p`.
2. `H2` (base-`4` dyadic convergent-Bertrand bound): for each `k ≥ 4`, there exists `K > 0` such
   that `r k (4 ^ m) ≤ K * 4 ^ m / (m * (log m) ^ 2)` for all sufficiently large `m`.

Inside `main`, setting `m = Nat.log 4 p` (`4 ^ m ≤ p < 4 ^ (m + 1)`), we combine doubling
subadditivity `r k p ≤ 4 * r k (4 ^ m)` with `log p ≤ 4 * m ≤ m ^ 2` (for `m ≥ 4`) and
`log (log p) ≤ 2 * log m` to establish the prime-cyclic bound with `C = 64 * K`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2

open Erdos142 Filter Real
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (maxCard_monotone maxCard_double_le)
open scoped Topology

/-- Cyclic-to-integer progression-free unwrap bound in `ZMod p` for `k ≥ 4`. -/
def H1 : Prop :=
  ∀ k p : ℕ, 4 ≤ k → p.Prime → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    E.card ≤ r k p

/-- Base-`4` dyadic density bound at the convergent-Bertrand scale `4 ^ m / (m * (log m) ^ 2)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℕ in atTop,
    (r k (4 ^ m) : ℝ) ≤ K * (4 : ℝ) ^ m / ((m : ℝ) * Real.log (m : ℝ) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3.H2 := by
  intro h1 h2 k hk
  obtain ⟨K, hK, hKm⟩ := h2 k hk
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hKm
  refine ⟨64 * K, by positivity,
    Filter.eventually_atTop.mpr ⟨max 256 (4 ^ (M₀ + 4)), fun p hp hprime E hfree => ?_⟩⟩
  have hp256_nat : 256 ≤ p := le_trans (le_max_left _ _) hp
  have hpM_nat : 4 ^ (M₀ + 4) ≤ p := le_trans (le_max_right _ _) hp
  set m : ℕ := Nat.log 4 p
  have hmM : M₀ + 4 ≤ m := Nat.le_log_of_pow_le (by norm_num : 1 < 4) hpM_nat
  have hpow_le : 4 ^ m ≤ p := Nat.pow_log_le_self 4 (by omega : p ≠ 0)
  have hlt_pow : p < 4 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) p
  have hp_le_mul : p ≤ 2 * (2 * 4 ^ m) := by
    have h4succ : 4 ^ (m + 1) = 2 * (2 * 4 ^ m) := by ring
    omega
  have hr_le : r k p ≤ 4 * r k (4 ^ m) := by
    have hA := maxCard_monotone k hp_le_mul
    have hB := maxCard_double_le k (2 * 4 ^ m)
    have hC := maxCard_double_le k (4 ^ m)
    change Set.IsAPOfLengthFree.maxCard k p ≤ 4 * Set.IsAPOfLengthFree.maxCard k (4 ^ m)
    omega
  have hE_nat : E.card ≤ 4 * r k (4 ^ m) := (h1 k p hk hprime E hfree).trans hr_le
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith : (1 : ℝ) < (m : ℝ))
  have hp256 : (256 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp256_nat
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlog4_gt : (1 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have hlog4_lt : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hlogp_gt_one : 1 < Real.log (p : ℝ) :=
    lt_of_lt_of_le hlog4_gt (Real.log_le_log (by norm_num) (by linarith : (4 : ℝ) ≤ (p : ℝ)))
  have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
  have hloglogp_pos : 0 < Real.log (Real.log (p : ℝ)) := Real.log_pos hlogp_gt_one
  have hlogp_le_4m : Real.log (p : ℝ) ≤ 4 * (m : ℝ) := by
    have h1' : (p : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by exact_mod_cast hlt_pow.le
    have h2' : Real.log (p : ℝ) ≤ Real.log ((4 : ℝ) ^ (m + 1)) := Real.log_le_log hp_pos h1'
    rw [Real.log_pow] at h2'
    have hm_cast : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      push_cast
      linarith
    nlinarith
  have hlogp_le_msq : Real.log (p : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hloglogp_le : Real.log (Real.log (p : ℝ)) ≤ 2 * Real.log (m : ℝ) := by
    have h := Real.log_le_log hlogp_pos hlogp_le_msq
    rw [Real.log_pow] at h
    simpa using h
  have hloglogp_sq_le : Real.log (Real.log (p : ℝ)) ^ 2 ≤ 4 * Real.log (m : ℝ) ^ 2 := by
    nlinarith
  let Dp : ℝ := Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2
  let Dm : ℝ := (m : ℝ) * Real.log (m : ℝ) ^ 2
  have hDp_pos : 0 < Dp := by positivity
  have hDm_pos : 0 < Dm := by positivity
  have hDp_le : Dp ≤ 16 * Dm := by
    have hmul := mul_le_mul hlogp_le_4m hloglogp_sq_le (by positivity) (by positivity)
    dsimp [Dp, Dm]
    linarith
  have hr_real : (r k (4 ^ m) : ℝ) * Dm ≤ K * (4 : ℝ) ^ m :=
    (le_div_iff₀ hDm_pos).mp (hM₀ m (by omega))
  have h4m_le : (4 : ℝ) ^ m ≤ (p : ℝ) := by exact_mod_cast hpow_le
  have hE_real : (E.card : ℝ) ≤ 4 * (r k (4 ^ m) : ℝ) := by exact_mod_cast hE_nat
  change (E.card : ℝ) ≤ 64 * K * (p : ℝ) / Dp
  refine (le_div_iff₀ hDp_pos).mpr ?_
  refine le_of_mul_le_mul_right ?_ hDm_pos
  calc
    (E.card : ℝ) * Dp * Dm
        ≤ (4 * (r k (4 ^ m) : ℝ)) * (16 * Dm) * Dm := by
          have hA : (E.card : ℝ) * Dp ≤ (4 * (r k (4 ^ m) : ℝ)) * (16 * Dm) :=
            mul_le_mul hE_real hDp_le hDp_pos.le (by positivity)
          exact mul_le_mul_of_nonneg_right hA hDm_pos.le
    _ = 64 * ((r k (4 ^ m) : ℝ) * Dm) * Dm := by ring
    _ ≤ 64 * (K * (p : ℝ)) * Dm := by
          have hB : (r k (4 ^ m) : ℝ) * Dm ≤ K * (p : ℝ) :=
            hr_real.trans (mul_le_mul_of_nonneg_left h4m_le hK.le)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hB (by norm_num)) hDm_pos.le
    _ = 64 * K * (p : ℝ) * Dm := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2
