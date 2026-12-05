import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3
import Mathlib

/-!
# Dyadic-Scale Unwrap Reduction for Prime-Cyclic 4-AP-Free Subsets

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3.H1` (the `o(p / log p)` upper bound on
`4`-AP-free subsets `E ⊆ ZMod p`) to two independent statements:

1. `H1` (cyclic-to-integer unwrap): every `4`-AP-free subset `E ⊆ ZMod p` has cardinality at most
   `r 4 p`.
2. `H2` (base-`4` dyadic Green–Tao bound): along powers `4 ^ m`, `r 4 (4 ^ m) ≤ η * 4 ^ m / m`
   for every `η > 0` and all sufficiently large `m`.

Inside `main`, we interpolate from `4 ^ m ≤ p < 4 ^ (m + 1)` at `m = Nat.log 4 p` using
monotonicity and submultiplicativity (`r_mono`, `r_mul_le`) from `R3` together with the
logarithmic comparison `log p ≤ 2 * m * log 4`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2

open Erdos142 Filter Real
open OMA.R_Erdos142_erdos_142_variants_lower_R3 (r_mono r_mul_le)
open scoped Topology

/-- Cyclic-to-integer progression-free unwrap bound in `ZMod p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
    E.card ≤ r 4 p

/-- Base-`4` dyadic logarithmic-saving bound for `4`-AP-free subsets of `[1, 4 ^ m]`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop,
    (r 4 (4 ^ m) : ℝ) ≤ η * (4 : ℝ) ^ m / (m : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3.H1 := by
  intro h1 h2 δ hδ
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let η : ℝ := δ / (8 * Real.log 4)
  have hη : 0 < η := by positivity
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (h2 η hη)
  refine Filter.eventually_atTop.mpr ⟨max 16 (4 ^ (M₀ + 1)), fun p hp hprime E hfree => ?_⟩
  have hp16 : 16 ≤ p := le_trans (le_max_left _ _) hp
  have hpM : 4 ^ (M₀ + 1) ≤ p := le_trans (le_max_right _ _) hp
  set m : ℕ := Nat.log 4 p
  have hmM : M₀ + 1 ≤ m := Nat.le_log_of_pow_le (by norm_num : 1 < 4) hpM
  have hpow_le : 4 ^ m ≤ p := Nat.pow_log_le_self 4 (by omega : p ≠ 0)
  have hlt_pow : p < 4 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) p
  have hp_le_mul : p ≤ 4 * 4 ^ m := by
    have h4succ : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
    omega
  have hr_le : r 4 p ≤ 4 * r 4 (4 ^ m) :=
    (r_mono (by norm_num : 1 < 4) hp_le_mul).trans (r_mul_le (by norm_num : 1 < 4) (4 ^ m) 4)
  have hE_nat : E.card ≤ 4 * r 4 (4 ^ m) := (h1 p hprime E hfree).trans hr_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hlogp_le : Real.log (p : ℝ) ≤ 2 * (m : ℝ) * Real.log 4 := by
    have h1' : (p : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by exact_mod_cast hlt_pow.le
    have h2' : Real.log (p : ℝ) ≤ Real.log ((4 : ℝ) ^ (m + 1)) := Real.log_le_log hp_pos h1'
    rw [Real.log_pow] at h2'
    have hm_cast : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      push_cast
      linarith
    exact h2'.trans (mul_le_mul_of_nonneg_right hm_cast hlog4.le)
  have hr_real : (r 4 (4 ^ m) : ℝ) * (m : ℝ) ≤ η * (4 : ℝ) ^ m :=
    (le_div_iff₀ hm_pos).mp (hM₀ m (by omega))
  have h4m_le : (4 : ℝ) ^ m ≤ (p : ℝ) := by exact_mod_cast hpow_le
  have hE_real : (E.card : ℝ) ≤ 4 * (r 4 (4 ^ m) : ℝ) := by exact_mod_cast hE_nat
  refine (le_div_iff₀ hlogp_pos).mpr ?_
  refine le_of_mul_le_mul_right ?_ hm_pos
  calc
    (E.card : ℝ) * Real.log (p : ℝ) * (m : ℝ)
        ≤ (4 * (r 4 (4 ^ m) : ℝ)) * (2 * (m : ℝ) * Real.log 4) * (m : ℝ) := by
          have hA : (E.card : ℝ) * Real.log (p : ℝ) ≤
              (4 * (r 4 (4 ^ m) : ℝ)) * (2 * (m : ℝ) * Real.log 4) :=
            mul_le_mul hE_real hlogp_le hlogp_pos.le (by positivity)
          exact mul_le_mul_of_nonneg_right hA hm_pos.le
    _ = 8 * Real.log 4 * ((r 4 (4 ^ m) : ℝ) * (m : ℝ)) * (m : ℝ) := by ring
    _ ≤ 8 * Real.log 4 * (η * (p : ℝ)) * (m : ℝ) := by
          have hB : (r 4 (4 ^ m) : ℝ) * (m : ℝ) ≤ η * (p : ℝ) :=
            hr_real.trans (mul_le_mul_of_nonneg_left h4m_le hη.le)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hB (by positivity)) hm_pos.le
    _ = δ * (p : ℝ) * (m : ℝ) := by
          dsimp [η]
          field_simp [hlog4.ne']

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2
