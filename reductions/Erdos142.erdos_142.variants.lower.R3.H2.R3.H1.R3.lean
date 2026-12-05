import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3
import Mathlib

/-!
# Mesoscopic Cyclic Window-Sampling Reduction at Ternary Scales for 4-APs in `ZMod p`

We reduce the finite-field `o(p / log p)` bound for 4-AP-free subsets `E ⊆ ZMod p`
(`OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3.H1`) to two independent statements:

1. `H1` (cyclic window-sampling submultiplicativity): for every prime `p` and window length
   `1 ≤ M ≤ p`, translation-averaging `[1, M]` across all `x ∈ ZMod p` yields
   `M * E.card ≤ p * r 4 M` whenever `E ⊆ ZMod p` is 4-AP-free.
2. `H2` (ternary-scale `o(3^m / m)` 4-AP bound): for every `η > 0`, eventually
   `r 4 (3 ^ m) ≤ η * 3 ^ m / m`.

At the mesoscopic square-root ternary scale `M = 3 ^ ⌊log_3 ⌊√p⌋⌋ ≤ √p ≤ p`, we have
`p < (⌊√p⌋ + 1)^2 ≤ 3 ^ (3 * m)` for `m ≥ 2`, so `log p ≤ 3 * m * log 3` and `H1` + `H2`
give `E.card ≤ δ * p / log p` with `η = δ / (3 * log 3)`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3

open Erdos142 Filter Real
open scoped Topology

/-- Translation-averaging window inequality bounding `E.card` in `ZMod p` by `r 4 M` at any `1 ≤ M ≤ p`. -/
def H1 : Prop :=
  ∀ (p M : ℕ), p.Prime → 1 ≤ M → M ≤ p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
    M * E.card ≤ p * r 4 M

/-- Logarithmic saving for 4-AP-free subsets along ternary scales `3 ^ m`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop,
    (r 4 (3 ^ m) : ℝ) ≤ η * (3 : ℝ) ^ m / (m : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3.H1 := by
  intro h1 h2 δ hδ
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let η : ℝ := δ / (3 * Real.log 3)
  have hη : 0 < η := by positivity
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (h2 η hη)
  let m₀ : ℕ := max M₀ 2
  let P₀ : ℕ := 3 ^ m₀ * 3 ^ m₀
  filter_upwards [eventually_ge_atTop P₀] with p hpP₀ hp E hno
  let s : ℕ := Nat.sqrt p
  let m : ℕ := Nat.log 3 s
  let M : ℕ := 3 ^ m
  have hs_ge : 3 ^ m₀ ≤ s := Nat.le_sqrt.mpr hpP₀
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_ge
  have hm_ge_m0 : m₀ ≤ m := Nat.le_log_of_pow_le (by norm_num : 1 < 3) hs_ge
  have hm_ge_M0 : M₀ ≤ m := (le_max_left M₀ 2).trans hm_ge_m0
  have hm_ge_2 : 2 ≤ m := (le_max_right M₀ 2).trans hm_ge_m0
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hM1 : 1 ≤ M := Nat.one_le_pow m 3 (by norm_num)
  have hMs : M ≤ s := Nat.pow_log_le_self 3 hs_pos.ne'
  have hMp : M ≤ p := hMs.trans (Nat.sqrt_le_self p)
  have hwin_nat : M * E.card ≤ p * r 4 M := h1 p M hp hM1 hMp E hno
  have hwin : (M : ℝ) * (E.card : ℝ) ≤ (p : ℝ) * (r 4 M : ℝ) := by exact_mod_cast hwin_nat
  have hrM : (r 4 M : ℝ) ≤ η * (3 : ℝ) ^ m / (m : ℝ) := hM₀ m hm_ge_M0
  have hM_cast : (M : ℝ) = (3 : ℝ) ^ m := by dsimp [M]; push_cast; rfl
  have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hE_eta : (E.card : ℝ) ≤ η * (p : ℝ) / (m : ℝ) := by
    rw [hM_cast] at hwin
    have hmul : (3 : ℝ) ^ m * (E.card : ℝ) ≤ (3 : ℝ) ^ m * (η * (p : ℝ) / (m : ℝ)) := by
      calc
        (3 : ℝ) ^ m * (E.card : ℝ) ≤ (p : ℝ) * (r 4 M : ℝ) := hwin
        _ ≤ (p : ℝ) * (η * (3 : ℝ) ^ m / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hrM hp_pos.le
        _ = (3 : ℝ) ^ m * (η * (p : ℝ) / (m : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul h3m_pos
  have hs_lt : s < 3 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) s
  have hp_lt : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
  have hs1_le : s + 1 ≤ 3 ^ (m + 1) := hs_lt
  have hp_le1 : p ≤ 3 ^ (m + 1) * 3 ^ (m + 1) :=
    (Nat.le_of_lt hp_lt).trans (Nat.mul_le_mul hs1_le hs1_le)
  have hpow_eq : 3 ^ (m + 1) * 3 ^ (m + 1) = 3 ^ (2 * m + 2) := by
    rw [← pow_add]; congr 1; omega
  have hp_le_3m : p ≤ 3 ^ (3 * m) :=
    hp_le1.trans (hpow_eq.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogp_le : Real.log (p : ℝ) ≤ 3 * (m : ℝ) * Real.log 3 := by
    have hp_le_r : (p : ℝ) ≤ (3 : ℝ) ^ (3 * m) := by exact_mod_cast hp_le_3m
    have hl := Real.log_le_log hp_pos hp_le_r
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith
  calc
    (E.card : ℝ) ≤ η * (p : ℝ) / (m : ℝ) := hE_eta
    _ = δ * (p : ℝ) / (3 * (m : ℝ) * Real.log 3) := by
        dsimp [η]
        field_simp [hm_pos.ne', hlog3.ne']
    _ ≤ δ * (p : ℝ) / Real.log (p : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlogp_pos hlogp_le

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3
