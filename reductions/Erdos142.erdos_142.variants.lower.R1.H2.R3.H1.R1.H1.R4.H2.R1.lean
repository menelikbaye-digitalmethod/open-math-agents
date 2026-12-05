import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R4.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R4.H2
-- Credit: @TheBarLab

/-!
# Varnavides Affine Subprogression Supersaturation in `ZMod p` (`R1.H2.R3.H1.R1.H1.R4.H2.R1`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4.H2` (ordered `k`-AP
counting `p < #AP_k(A)` for subsets `A ⊆ ZMod p`) to the stretched-exponential `k`-AP-free
extremal density bound on integer intervals `[1, L]` (`H2`) via Varnavides affine subprogression
averaging at scale `L = Nat.sqrt (Nat.sqrt p)` (`H1`):

1. **Scale bounds at `L = Nat.sqrt (Nat.sqrt p)`**: `L ^ 4 ≤ p ≤ (L + 1) ^ 4 ≤ L ^ 5` for `L ≥ 5`,
   giving `Real.log p ≤ 5 * Real.log L` with zero asymptotic overhead.
2. **Supersaturation amplification**: With `c = min (c₀ / 5 ^ ε₀) (1 / 4)` and `C ≥ max (2 * C₀) 8`,
   every set `A ⊆ ZMod p` (`p ≥ P₀`) exceeding `C * p * exp(-c * (log p)^ε₀)` exceeds twice the
   `k`-AP-free threshold at scale `L` and satisfies `4 * L ^ 2 < |A|`, forcing `p < #AP_k(A)` via `H1`.
3. **Small-prime elimination**: Raising `C ≥ exp (c * (log P₀)^ε₀)` makes `C * p * exp(-c * (log p)^ε₀) ≥ p ≥ |A|`
   for all primes `p < P₀`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4_H2_R1

open Finset Real
open scoped Classical

/-- Unconditional Varnavides affine subprogression supersaturation in `ZMod p`: if every `k`-AP-free
subset of `Finset.Icc 1 L` (`2 ≤ k`, `2 ≤ L ≤ p`) has size at most `M`, then every `A ⊆ ZMod p`
satisfies `(p - 1) * L * |A| ≤ (p - 1) * p * M + L ^ 3 * |AP_k^*(A)|`. -/
def H1 : Prop :=
  ∀ (k p L M : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
    2 ≤ k → 2 ≤ L → L ≤ p →
    (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 L →
      (∀ a d : ℕ, 0 < d → ∃ i : Fin k, a + i.val * d ∉ S) → S.card ≤ M) →
    ∀ A : Finset (ZMod p),
      (p - 1) * L * A.card ≤
        (p - 1) * p * M +
          L ^ 3 * (univ.filter fun u : ZMod p × ZMod p =>
            u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A).card

/-- Core: stretched-exponential `k`-AP-free extremal density bound on integer intervals `[1, L]`
(`4 ≤ k`, `0 < ε₀ < 1`). -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C₀ c₀ ε₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < ε₀ ∧ ε₀ < 1 ∧ ∃ L₀ : ℕ,
    ∀ L : ℕ, L₀ ≤ L →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 L →
        (∀ a d : ℕ, 0 < d → ∃ i : Fin k, a + i.val * d ∉ S) →
        (S.card : ℝ) ≤ C₀ * (L : ℝ) * Real.exp (-c₀ * (Real.log (L : ℝ)) ^ ε₀)

lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

lemma quartic_root_bounds {p : ℕ} (hp : 16 ^ 4 ≤ p) :
    let L := Nat.sqrt (Nat.sqrt p)
    16 ≤ L ∧ L ^ 4 ≤ p ∧ p ≤ L ^ 5 := by
  dsimp only
  set s := Nat.sqrt p
  set L := Nat.sqrt s
  have hs_ge : 16 ^ 2 ≤ s := by
    rw [Nat.le_sqrt]
    omega
  have hL_ge : 16 ≤ L := by
    rw [Nat.le_sqrt]
    omega
  have hL2_le : L ^ 2 ≤ s := by
    rw [sq]
    exact Nat.sqrt_le s
  have hs2_le : s ^ 2 ≤ p := by
    rw [sq]
    exact Nat.sqrt_le p
  have hL4_le : L ^ 4 ≤ p := by
    have h1 : (L ^ 2) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hL2_le 2
    calc L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ ≤ s ^ 2 := h1
      _ ≤ p := hs2_le
  have hs_lt : s < (L + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt s
    calc s < (L + 1) * (L + 1) := h
      _ = (L + 1) ^ 2 := by ring
  have hp_lt : p < (s + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt p
    calc p < (s + 1) * (s + 1) := h
      _ = (s + 1) ^ 2 := by ring
  have hs1_le : s + 1 ≤ (L + 1) ^ 2 := by omega
  have hp_le4 : p ≤ (L + 1) ^ 4 := by
    have h1 : (s + 1) ^ 2 ≤ ((L + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hs1_le 2
    calc p ≤ (s + 1) ^ 2 := hp_lt.le
      _ ≤ ((L + 1) ^ 2) ^ 2 := h1
      _ = (L + 1) ^ 4 := by ring
  have h4_le5 : (L + 1) ^ 4 ≤ L ^ 5 := by
    have hL2 : 16 * L ≤ L ^ 2 := by nlinarith
    have hL3 : 16 * L ^ 2 ≤ L ^ 3 := by nlinarith
    have hL4 : 16 * L ^ 3 ≤ L ^ 4 := by nlinarith
    have hL5 : 16 * L ^ 4 ≤ L ^ 5 := by nlinarith
    nlinarith
  exact ⟨hL_ge, hL4_le, hp_le4.trans h4_le5⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4.H2 := by
  intro hvarn hcore k hk
  obtain ⟨C₀, c₀, ε₀, hC₀, hc₀, hε₀, hε₁, L₀, hL₀⟩ := hcore k hk
  let c : ℝ := min (c₀ / (5 : ℝ) ^ ε₀) (1 / 4)
  have hc_pos : 0 < c := lt_min (div_pos hc₀ (Real.rpow_pos_of_pos (by norm_num) ε₀)) (by norm_num)
  have hc_le_quarter : c ≤ 1 / 4 := min_le_right _ _
  have hc_le_scaled : c * (5 : ℝ) ^ ε₀ ≤ c₀ := by
    have h5pos : 0 < (5 : ℝ) ^ ε₀ := Real.rpow_pos_of_pos (by norm_num) ε₀
    have h1 : c ≤ c₀ / (5 : ℝ) ^ ε₀ := min_le_left _ _
    exact (le_div_iff₀ h5pos).mp h1
  let L_thr : ℕ := max L₀ 16
  let P₀ : ℕ := L_thr ^ 4 + 1
  let C : ℝ := max (max (2 * C₀) 8) (Real.exp (c * (Real.log (P₀ : ℝ)) ^ ε₀))
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8)
    ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨C, c, ε₀, hC_pos, hc_pos, hε₀, ?_⟩
  intro p hp
  letI : NeZero p := ⟨hp.ne_zero⟩
  intro A _ _ hA
  by_cases hp_big : P₀ ≤ p
  · have hP₀_ge : 16 ^ 4 ≤ P₀ := by
      have h1 : 16 ≤ L_thr := le_max_right L₀ 16
      have h2 : 16 ^ 4 ≤ L_thr ^ 4 := Nat.pow_le_pow_left h1 4
      dsimp only [P₀]
      omega
    obtain ⟨hL16, hL4_le, hp_le5⟩ := quartic_root_bounds (hP₀_ge.trans hp_big)
    set L : ℕ := Nat.sqrt (Nat.sqrt p)
    have hL_ge_L₀ : L₀ ≤ L := by
      have hLthr4 : L_thr ^ 4 ≤ p := by dsimp only [P₀] at hp_big; omega
      have hLthr2 : L_thr ^ 2 ≤ Nat.sqrt p := by
        rw [Nat.le_sqrt]
        have : L_thr ^ 2 * L_thr ^ 2 = L_thr ^ 4 := by ring
        omega
      have hLthr_le : L_thr ≤ L := by
        rw [Nat.le_sqrt]
        have : L_thr * L_thr = L_thr ^ 2 := by ring
        omega
      exact (le_max_left L₀ 16).trans hLthr_le
    have hL_le_p : L ≤ p := by
      have h1 : L ≤ L ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) L
      exact h1.trans hL4_le
    let M : ℕ := Nat.floor (C₀ * (L : ℝ) * Real.exp (-c₀ * (Real.log (L : ℝ)) ^ ε₀))
    have hM_bound : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 L →
        (∀ a d : ℕ, 0 < d → ∃ i : Fin k, a + i.val * d ∉ S) → S.card ≤ M := by
      intro S hSI hfree
      have hS := hL₀ L hL_ge_L₀ S hSI hfree
      exact Nat.le_floor hS
    have hv := hvarn k p L M hp (by omega) (by omega) hL_le_p hM_bound A
    have hlogp_le : Real.log (p : ℝ) ≤ 5 * Real.log (L : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
      have hle_r : (p : ℝ) ≤ (L : ℝ) ^ 5 := by exact_mod_cast hp_le5
      have h1 := Real.log_le_log hp_pos hle_r
      rwa [Real.log_pow] at h1
    have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hexp_cmp : Real.exp (-c₀ * (Real.log (L : ℝ)) ^ ε₀) ≤
        Real.exp (-c * (Real.log (p : ℝ)) ^ ε₀) := by
      apply Real.exp_le_exp.mpr
      have hrpow : (Real.log (p : ℝ)) ^ ε₀ ≤ (5 * Real.log (L : ℝ)) ^ ε₀ :=
        Real.rpow_le_rpow hlogp_nn hlogp_le hε₀.le
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hlogL_nn] at hrpow
      have h1 : c * (Real.log (p : ℝ)) ^ ε₀ ≤ c * ((5 : ℝ) ^ ε₀ * (Real.log (L : ℝ)) ^ ε₀) :=
        mul_le_mul_of_nonneg_left hrpow hc_pos.le
      have h2 : c * ((5 : ℝ) ^ ε₀ * (Real.log (L : ℝ)) ^ ε₀) =
          (c * (5 : ℝ) ^ ε₀) * (Real.log (L : ℝ)) ^ ε₀ := by ring
      have h3 : (c * (5 : ℝ) ^ ε₀) * (Real.log (L : ℝ)) ^ ε₀ ≤ c₀ * (Real.log (L : ℝ)) ^ ε₀ :=
        mul_le_mul_of_nonneg_right hc_le_scaled (Real.rpow_nonneg hlogL_nn ε₀)
      linarith
    have h2pM_le : 2 * p * M ≤ L * A.card := by
      have hM_r : (M : ℝ) ≤ C₀ * (L : ℝ) * Real.exp (-c₀ * (Real.log (L : ℝ)) ^ ε₀) :=
        Nat.floor_le (by positivity)
      have h2C₀_le : 2 * C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
      have hcalc : (2 * p * M : ℝ) < (L : ℝ) * (A.card : ℝ) := by
        calc (2 * p * M : ℝ)
            ≤ 2 * (p : ℝ) * (C₀ * (L : ℝ) * Real.exp (-c₀ * (Real.log (L : ℝ)) ^ ε₀)) :=
              mul_le_mul_of_nonneg_left hM_r (by positivity)
          _ = (L : ℝ) * ((2 * C₀) * (p : ℝ) * Real.exp (-c₀ * (Real.log (L : ℝ)) ^ ε₀)) := by ring
          _ ≤ (L : ℝ) * (C * (p : ℝ) * Real.exp (-c * (Real.log (p : ℝ)) ^ ε₀)) := by
              have h1 : (2 * C₀) * (p : ℝ) * Real.exp (-c₀ * (Real.log (L : ℝ)) ^ ε₀) ≤
                  C * (p : ℝ) * Real.exp (-c * (Real.log (p : ℝ)) ^ ε₀) := by
                have ha : (2 * C₀) * (p : ℝ) ≤ C * (p : ℝ) :=
                  mul_le_mul_of_nonneg_right h2C₀_le (Nat.cast_nonneg p)
                exact mul_le_mul ha hexp_cmp (Real.exp_pos _).le (by positivity)
              exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L)
          _ < (L : ℝ) * (A.card : ℝ) :=
              mul_lt_mul_of_pos_left hA (by positivity)
      have hnat : ((2 * p * M : ℕ) : ℝ) < ((L * A.card : ℕ) : ℝ) := by push_cast; linarith
      exact le_of_lt (by exact_mod_cast hnat)
    have h4L2_lt : 4 * L ^ 2 < A.card := by
      have hp3 : 3 ≤ p := by omega
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (p : ℝ) := by
        have h3p : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        exact one_lt_log_three.le.trans (Real.log_le_log (by norm_num) h3p)
      have hrpow_le : (Real.log (p : ℝ)) ^ ε₀ ≤ Real.log (p : ℝ) := by
        have h1 := Real.rpow_le_rpow_of_exponent_le hlog_ge1 hε₁.le
        rwa [Real.rpow_one] at h1
      have hexp4 : (1 : ℝ) ≤ (p : ℝ) * (Real.exp (-c * (Real.log (p : ℝ)) ^ ε₀)) ^ 4 := by
        have h4c : 4 * c * (Real.log (p : ℝ)) ^ ε₀ ≤ Real.log (p : ℝ) := by
          have hrnn : 0 ≤ (Real.log (p : ℝ)) ^ ε₀ := Real.rpow_nonneg (by linarith) ε₀
          have h4c1 : 4 * c ≤ 1 := by linarith
          calc 4 * c * (Real.log (p : ℝ)) ^ ε₀
              ≤ 1 * (Real.log (p : ℝ)) ^ ε₀ := mul_le_mul_of_nonneg_right h4c1 hrnn
            _ = (Real.log (p : ℝ)) ^ ε₀ := one_mul _
            _ ≤ Real.log (p : ℝ) := hrpow_le
        have h1 : Real.exp (-Real.log (p : ℝ)) ≤ Real.exp (-4 * c * (Real.log (p : ℝ)) ^ ε₀) :=
          Real.exp_le_exp.mpr (by linarith)
        have hpow : (Real.exp (-c * (Real.log (p : ℝ)) ^ ε₀)) ^ 4 =
            Real.exp (-4 * c * (Real.log (p : ℝ)) ^ ε₀) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [hpow]
        have h2 : (p : ℝ) * Real.exp (-Real.log (p : ℝ)) = 1 := by
          rw [Real.exp_neg, Real.exp_log hp_pos, mul_inv_cancel₀ hp_pos.ne']
        have h3 := mul_le_mul_of_nonneg_left h1 hp_pos.le
        linarith
      have h8_le_C : (8 : ℝ) ≤ C := (le_max_right _ _).trans (le_max_left _ _)
      have hL4_r : (L : ℝ) ^ 4 ≤ (p : ℝ) := by exact_mod_cast hL4_le
      have hA_gt8 : 8 * (p : ℝ) * Real.exp (-c * (Real.log (p : ℝ)) ^ ε₀) < (A.card : ℝ) := by
        have h1 : 8 * (p : ℝ) * Real.exp (-c * (Real.log (p : ℝ)) ^ ε₀) ≤
            C * (p : ℝ) * Real.exp (-c * (Real.log (p : ℝ)) ^ ε₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8_le_C hp_pos.le)
            (Real.exp_pos _).le
        linarith
      have hpow4_lt : (4 * (L : ℝ) ^ 2) ^ 4 < (A.card : ℝ) ^ 4 := by
        have h1 : (4 * (L : ℝ) ^ 2) ^ 4 = 256 * ((L : ℝ) ^ 4) ^ 2 := by ring
        have h2 : 256 * ((L : ℝ) ^ 4) ^ 2 ≤ 256 * (p : ℝ) ^ 2 := by
          have hsq : ((L : ℝ) ^ 4) ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hL4_r 2
          linarith
        have h3 : (8 * (p : ℝ) * Real.exp (-c * (Real.log (p : ℝ)) ^ ε₀)) ^ 4 =
            4096 * (p : ℝ) ^ 3 * ((p : ℝ) * (Real.exp (-c * (Real.log (p : ℝ)) ^ ε₀)) ^ 4) := by
          ring
        have h4 : 4096 * (p : ℝ) ^ 3 ≤
            (8 * (p : ℝ) * Real.exp (-c * (Real.log (p : ℝ)) ^ ε₀)) ^ 4 := by
          rw [h3]
          have h := mul_le_mul_of_nonneg_left hexp4 (by positivity : (0 : ℝ) ≤ 4096 * (p : ℝ) ^ 3)
          linarith
        have h5 : (8 * (p : ℝ) * Real.exp (-c * (Real.log (p : ℝ)) ^ ε₀)) ^ 4 < (A.card : ℝ) ^ 4 :=
          pow_lt_pow_left₀ hA_gt8 (by positivity) (by decide)
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
        have hp2_le3 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 3 := by
          calc (p : ℝ) ^ 2 = (p : ℝ) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (p : ℝ) ^ 2 * (p : ℝ) := mul_le_mul_of_nonneg_left hp1 (by positivity)
            _ = (p : ℝ) ^ 3 := by ring
        have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos hp_pos 2
        linarith
      have hlt_r : (4 * (L : ℝ) ^ 2) < (A.card : ℝ) := by
        by_contra hle
        push Not at hle
        have hle4 : (A.card : ℝ) ^ 4 ≤ (4 * (L : ℝ) ^ 2) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hle 4
        linarith
      have hlt_nat : ((4 * L ^ 2 : ℕ) : ℝ) < (A.card : ℝ) := by push_cast; linarith
      exact_mod_cast hlt_nat
    set AP_nt := (univ.filter fun u : ZMod p × ZMod p =>
      u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A).card
    have hv2 : (p - 1) * L * A.card ≤ 2 * L ^ 3 * AP_nt := by
      have hmul : 2 * ((p - 1) * p * M) = (p - 1) * (2 * p * M) := by ring
      have hstep : (p - 1) * (2 * p * M) ≤ (p - 1) * (L * A.card) :=
        Nat.mul_le_mul_left (p - 1) h2pM_le
      have hre : (p - 1) * (L * A.card) = (p - 1) * L * A.card := by ring
      have h2L3 : 2 * (L ^ 3 * AP_nt) = 2 * L ^ 3 * AP_nt := by ring
      omega
    have hLpos : 0 < L := by omega
    have hv3 : (p - 1) * A.card ≤ 2 * L ^ 2 * AP_nt := by
      have h1 : L * ((p - 1) * A.card) ≤ L * (2 * L ^ 2 * AP_nt) := by
        calc L * ((p - 1) * A.card) = (p - 1) * L * A.card := by ring
          _ ≤ 2 * L ^ 3 * AP_nt := hv2
          _ = L * (2 * L ^ 2 * AP_nt) := by ring
      exact Nat.le_of_mul_le_mul_left h1 hLpos
    have hp_lt_nt : p < AP_nt := by
      have h2L2_pos : 0 < 2 * L ^ 2 := by positivity
      have hp_le_2 : p ≤ 2 * (p - 1) := by omega
      have h1 : (2 * L ^ 2) * p ≤ (4 * L ^ 2) * (p - 1) := by
        calc (2 * L ^ 2) * p ≤ (2 * L ^ 2) * (2 * (p - 1)) := Nat.mul_le_mul_left _ hp_le_2
          _ = (4 * L ^ 2) * (p - 1) := by ring
      have h2 : (4 * L ^ 2) * (p - 1) < A.card * (p - 1) :=
        Nat.mul_lt_mul_of_pos_right h4L2_lt (by omega)
      have h3 : A.card * (p - 1) = (p - 1) * A.card := Nat.mul_comm _ _
      have h4 : (2 * L ^ 2) * p < (2 * L ^ 2) * AP_nt := by omega
      exact Nat.lt_of_mul_lt_mul_left h4
    have hsub_ap : (univ.filter fun u : ZMod p × ZMod p =>
        u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A) ⊆
        (univ.filter fun u : ZMod p × ZMod p =>
          ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A) := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩
    exact lt_of_lt_of_le hp_lt_nt (Finset.card_le_card hsub_ap)
  · exfalso
    have hp_le_P0 : (p : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast (le_of_not_ge hp_big)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hlog_le : Real.log (p : ℝ) ≤ Real.log (P₀ : ℝ) := Real.log_le_log hp_pos hp_le_P0
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have hrpow_le : (Real.log (p : ℝ)) ^ ε₀ ≤ (Real.log (P₀ : ℝ)) ^ ε₀ :=
      Real.rpow_le_rpow hlog_nn hlog_le hε₀.le
    have hC_ge : Real.exp (c * (Real.log (P₀ : ℝ)) ^ ε₀) ≤ C := le_max_right _ _
    have hone : (1 : ℝ) ≤ C * Real.exp (-c * (Real.log (p : ℝ)) ^ ε₀) := by
      have h1 : (1 : ℝ) ≤ Real.exp (c * (Real.log (P₀ : ℝ)) ^ ε₀) *
          Real.exp (-c * (Real.log (p : ℝ)) ^ ε₀) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have h2 := mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos (-c * (Real.log (p : ℝ)) ^ ε₀)).le
      linarith
    have hcard_le_p : (A.card : ℝ) ≤ (p : ℝ) := by
      have h1 : A.card ≤ (univ : Finset (ZMod p)).card := Finset.card_le_univ A
      rw [Finset.card_univ, ZMod.card] at h1
      exact_mod_cast h1
    have hCp : (p : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * (Real.log (p : ℝ)) ^ ε₀) := by
      have h1 := mul_le_mul_of_nonneg_right hone hp_pos.le
      linarith
    linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4_H2_R1
