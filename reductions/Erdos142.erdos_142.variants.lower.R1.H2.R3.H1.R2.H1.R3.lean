import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2
import Mathlib

/-!
# Dyadic Sub-Interval Coloring Pigeonhole Reduction (`k ≥ 4`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2.H1` (stretched-exponential
multicolor van der Waerden lower bound `exp(c' * (log N)^ε) ≤ B * q`) into:

1. `H1` (interval coloring pigeonhole): any coloring `f` of `[1, M]` with `< q` colors and no
   monochromatic `k`-AP satisfies `M ≤ q * r k M`.
2. `H2` (dyadic-scale stretched-exponential density bound): for each `k ≥ 4`,
   `r k (2 ^ m) ≤ C * 2 ^ m * exp(-c * m^ε)` for all `m ≥ 1`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3

open Erdos142 Real

/-- Pigeonhole bound relating multicolor van der Waerden colorings on `[1, M]` to `r k M`. -/
def H1 : Prop :=
  ∀ k M q : ℕ, 4 ≤ k → 1 ≤ M → ∀ f : ℕ → ℕ,
    (∀ x ∈ Finset.Icc 1 M, f x < q) →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ Finset.Icc 1 M ∧ f (a + i * d) = f a) →
    M ≤ q * r k M

/-- Stretched-exponential upper bound on `r k (2 ^ m)` along dyadic scales `m ≥ 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ m : ℕ, 1 ≤ m → (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2.H1 := by
  intro h1 h2 k hk
  obtain ⟨C, c, ε, hC, hc, hε, hdyad⟩ := h2 k hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c' : ℝ := c / (2 * Real.log 2) ^ ε
  have hc' : 0 < c' := by positivity
  refine ⟨C, c', ε, hC, hc', hε, ?_⟩
  intro N q hN2 f hf hno
  let m : ℕ := Nat.log 2 N
  have hm1 : 1 ≤ m :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 1 ≤ N)
  let M : ℕ := 2 ^ m
  have hM1 : 1 ≤ M := Nat.one_le_pow m 2 (by norm_num)
  have hMN : M ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hMN
  have hnoM : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ Finset.Icc 1 M ∧ f (a + i * d) = f a := by
    rintro ⟨a, d, hd, hmem⟩
    exact hno ⟨a, d, hd, fun i hi => ⟨hsub (hmem i hi).1, (hmem i hi).2⟩⟩
  have hpig : (M : ℝ) ≤ (q : ℝ) * (r k M : ℝ) := by
    exact_mod_cast h1 k M q hk hM1 f (fun x hx => hf x (hsub hx)) hnoM
  have hrM : (r k M : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := hdyad m hm1
  have hM_cast : (M : ℝ) = (2 : ℝ) ^ m := by dsimp [M]; push_cast; rfl
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have h1_le : 1 ≤ C * (q : ℝ) * Real.exp (-c * (m : ℝ) ^ ε) := by
    rw [hM_cast] at hpig
    have hmul : (2 : ℝ) ^ m * 1 ≤
        (2 : ℝ) ^ m * (C * (q : ℝ) * Real.exp (-c * (m : ℝ) ^ ε)) := by
      calc
        (2 : ℝ) ^ m * 1 = (2 : ℝ) ^ m := mul_one _
        _ ≤ (q : ℝ) * (r k M : ℝ) := hpig
        _ ≤ (q : ℝ) * (C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)) :=
            mul_le_mul_of_nonneg_left hrM hq_nonneg
        _ = (2 : ℝ) ^ m * (C * (q : ℝ) * Real.exp (-c * (m : ℝ) ^ ε)) := by ring
    exact le_of_mul_le_mul_left hmul h2m_pos
  have hexp_m : Real.exp (c * (m : ℝ) ^ ε) ≤ C * (q : ℝ) := by
    calc
      Real.exp (c * (m : ℝ) ^ ε)
        = Real.exp (c * (m : ℝ) ^ ε) * 1 := (mul_one _).symm
      _ ≤ Real.exp (c * (m : ℝ) ^ ε) * (C * (q : ℝ) * Real.exp (-c * (m : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left h1_le (Real.exp_nonneg _)
      _ = C * (q : ℝ) * (Real.exp (c * (m : ℝ) ^ ε) * Real.exp (-c * (m : ℝ) ^ ε)) := by ring
      _ = C * (q : ℝ) := by rw [← Real.exp_add]; simp
  have hN_lt : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  have hN_le_2m : N ≤ 2 ^ (2 * m) :=
    hN_lt.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogN_le : Real.log (N : ℝ) ≤ (2 * Real.log 2) * (m : ℝ) := by
    have hl := Real.log_le_log (by exact_mod_cast (show 0 < N by omega))
      (by exact_mod_cast hN_le_2m : (N : ℝ) ≤ (2 : ℝ) ^ (2 * m))
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith
  have hdiv_le : Real.log (N : ℝ) / (2 * Real.log 2) ≤ (m : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hrpow : (Real.log (N : ℝ) / (2 * Real.log 2)) ^ ε ≤ (m : ℝ) ^ ε :=
    Real.rpow_le_rpow (by positivity) hdiv_le hε.le
  rw [Real.div_rpow hlogN_pos.le (by positivity) ε] at hrpow
  have hexp_N : Real.exp (c' * Real.log (N : ℝ) ^ ε) ≤ Real.exp (c * (m : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hrpow hc.le
    have heq : c * (Real.log (N : ℝ) ^ ε / (2 * Real.log 2) ^ ε) = c' * Real.log (N : ℝ) ^ ε := by
      dsimp [c']; ring
    linarith
  exact hexp_N.trans hexp_m

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3
