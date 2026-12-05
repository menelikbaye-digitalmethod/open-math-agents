import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1
import Mathlib

/-!
# Dyadic Bertrand Prime-Cyclic Reduction for Odd-Scale Extremal Numbers

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1.H2`
(super-polylogarithmic upper bounds on `r k (2 * N + 1)` for all `k ≥ 4`) into three
self-contained hypotheses:

1. `H1` (dyadic Bertrand prime wraparound-free Freiman embedding): for every `k ≥ 4` and `j ≥ 1`,
   there exists a prime `p ∈ (2 ^ (j + 1), 2 ^ (j + 2)]` and a `k`-AP-free subset `E ⊆ ZMod p`
   with `E.card = r k (2 ^ j)`.
2. `H2` (prime-cyclic 4-AP-free super-polylogarithmic bound): there exist `A > 1` and `c > 0`
   such that eventually every 4-AP-free `E ⊆ ZMod p` (`p` prime) satisfies
   `|E| ≤ p * exp (-c * (log (log p)) ^ A)`.
3. `H3` (prime-cyclic `k`-AP-free super-polylogarithmic bound for `k ≥ 5`): for each `k ≥ 5`,
   there exist `A > 1` and `c > 0` with the analogous eventual bound on `ZMod p`.

In `main`, each odd integer `M = 2 * N + 1` is bracketed by `j = Nat.log 2 M + 1` so that
`M < 2 ^ j` and `2 ^ (j + 2) ≤ 8 * M`. Monotonicity of `r k` together with `H1` embeds the
extremal problem at scale `2 ^ j` into `ZMod p` with `M < p ≤ 8 * M`, and the constant loss `8`
is absorbed into half of the super-polylogarithmic exponent `(c / 2) * (log (log M)) ^ A`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1

open Erdos142 Filter Real

/-- Dyadic Bertrand prime cyclic Freiman embedding for `k`-AP-free extremal numbers (`k ≥ 4`). -/
def H1 : Prop :=
  ∀ k j : ℕ, 4 ≤ k → 1 ≤ j →
    ∃ p : ℕ, p.Prime ∧ 2 ^ (j + 1) < p ∧ p ≤ 2 ^ (j + 2) ∧
      ∃ E : Finset (ZMod p), E.card = Erdos142.r k (2 ^ j) ∧
        ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

/-- Prime-cyclic super-polylogarithmic 4-AP-free upper bound on `ZMod p`. -/
def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)

/-- Prime-cyclic super-polylogarithmic `k`-AP-free upper bound on `ZMod p` for all `k ≥ 5`. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)

lemma odd_bound_of_prime_cyclic (h1 : H1) {k : ℕ} (hk : 4 ≤ k)
    (hcyc : ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)) :
    ∃ A c' : ℝ, 1 < A ∧ 0 < c' ∧ ∀ᶠ N : ℕ in Filter.atTop,
      (Erdos142.r k (2 * N + 1) : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) *
        Real.exp (-c' * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A) := by
  obtain ⟨A, c, hA, hc, hp_ev⟩ := hcyc
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp hp_ev
  have hA_pos : 0 < A := by linarith
  have h2N1_top : Tendsto (fun N : ℕ => 2 * N + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  have hlogM : Tendsto (fun N : ℕ => Real.log ((2 * N + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h2N1_top)
  have hllM : Tendsto (fun N : ℕ => Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlogM
  have hrpowM : Tendsto (fun N : ℕ => Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hA_pos).comp hllM
  refine ⟨A, c / 2, hA, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (P₀ + 8),
    hlogM.eventually_ge_atTop (2 : ℝ),
    hllM.eventually_ge_atTop (1 : ℝ),
    hrpowM.eventually_ge_atTop (2 * Real.log 8 / c)] with N hNP hlog2 hll1 hrpow_ge
  let M : ℕ := 2 * N + 1
  change (Erdos142.r k M : ℝ) ≤ (M : ℝ) * Real.exp (-(c / 2) * Real.log (Real.log (M : ℝ)) ^ A)
  have hM_pos : 0 < M := by dsimp [M]; omega
  have hPM : P₀ ≤ M := by dsimp [M]; omega
  let j : ℕ := Nat.log 2 M + 1
  have hj1 : 1 ≤ j := Nat.le_add_left 1 _
  have hM_lt_2j : M < 2 ^ j := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  have h2j_le_2j1 : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ j)
  have h2j_pred_le : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
  have h2j2_le : 2 ^ (j + 2) ≤ 8 * M := by
    have heq : 2 ^ (j + 2) = 8 * 2 ^ Nat.log 2 M := by
      calc
        2 ^ (j + 2) = 2 ^ (Nat.log 2 M + 3) := rfl
        _ = 2 ^ Nat.log 2 M * 2 ^ 3 := pow_add 2 (Nat.log 2 M) 3
        _ = 8 * 2 ^ Nat.log 2 M := by ring
    rw [heq]
    exact Nat.mul_le_mul_left 8 h2j_pred_le
  obtain ⟨p, hp_prime, hp_gt, hp_le, E, hE_card, hE_free⟩ := h1 k j hk hj1
  have hp_ge_P0 : P₀ ≤ p := by omega
  have hMp : M ≤ p := by omega
  have hr_le : Erdos142.r k M ≤ Erdos142.r k (2 ^ j) :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_monotone k hM_lt_2j.le
  have hr_card : (Erdos142.r k M : ℝ) ≤ (E.card : ℝ) := by
    rw [hE_card]
    exact_mod_cast hr_le
  have hE_bound : (E.card : ℝ) ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) :=
    hP₀ p hp_ge_P0 hp_prime E hE_free
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hMp_r : (M : ℝ) ≤ (p : ℝ) := by exact_mod_cast hMp
  have hp_le_8M : (p : ℝ) ≤ 8 * (M : ℝ) := by exact_mod_cast hp_le.trans h2j2_le
  have hlog_le : Real.log (M : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hM_rpos hMp_r
  have hll_le : Real.log (Real.log (M : ℝ)) ≤ Real.log (Real.log (p : ℝ)) :=
    Real.log_le_log (by linarith) hlog_le
  let L : ℝ := Real.log (Real.log (M : ℝ)) ^ A
  have hrpow_le : L ≤ Real.log (Real.log (p : ℝ)) ^ A :=
    Real.rpow_le_rpow (by linarith) hll_le hA_pos.le
  have hexp_mono : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) ≤ Real.exp (-c * L) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h8_absorb : 8 * Real.exp (-(c / 2) * L) ≤ 1 := by
    have hlog8_le : Real.log 8 ≤ (c / 2) * L := by
      have h := (div_le_iff₀ hc).mp hrpow_ge
      linarith
    have h1 : Real.exp (-(c / 2) * L) ≤ Real.exp (-Real.log 8) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-Real.log 8) = (8 : ℝ)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
    linarith
  calc
    (Erdos142.r k M : ℝ) ≤ (E.card : ℝ) := hr_card
    _ ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) := hE_bound
    _ ≤ (8 * (M : ℝ)) * Real.exp (-c * L) :=
          mul_le_mul hp_le_8M hexp_mono (Real.exp_nonneg _) (by positivity)
    _ = (M : ℝ) * (8 * Real.exp (-(c / 2) * L)) * Real.exp (-(c / 2) * L) := by
          have hsplit : -c * L = -(c / 2) * L + -(c / 2) * L := by ring
          rw [hsplit, Real.exp_add]
          ring
    _ ≤ (M : ℝ) * 1 * Real.exp (-(c / 2) * L) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h8_absorb hM_rpos.le)
            (Real.exp_nonneg _)
    _ = (M : ℝ) * Real.exp (-(c / 2) * L) := by ring

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1.H2 := by
  intro h1 h2 h3 k hk
  rcases eq_or_lt_of_le hk with rfl | hk5
  · exact odd_bound_of_prime_cyclic h1 (by decide) h2
  · exact odd_bound_of_prime_cyclic h1 hk (h3 k hk5)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1
