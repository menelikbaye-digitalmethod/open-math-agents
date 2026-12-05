import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R5.H2.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R5.H2.R1.H2
-- Credit: @TheBarLab

/-!
# Varnavides Supersaturation Transfer from Container Stopping Point to `k`-AP-Free Extremal Density (`R5.H2.R1.H2.R1`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1.H2` (quantitative
container stopping-point supersaturation on `[1, (2 * n) ^ k]` with edge cap `N * m * √(2 * n)`)
to pure `k`-AP-free extremal density on `[1, L]` (`H2`) via Varnavides interval supersaturation
at the eighth-root scale `L = Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))` (`H1`):

1. **Eighth-root scale bounds (`eighth_root_bounds`)**: For `16 ^ 8 ≤ 2 * n`, `L ≥ 16`, `L ^ 8 ≤ 2 * n`,
   and `2 * n ≤ (L + 1) ^ 8 ≤ 16 * L ^ 8 ≤ L ^ 9`, yielding `Real.log n ≤ 9 * Real.log L`.
2. **Supersaturation bound**: With `c₁ = min (c₀ / 9 ^ ε₀) (1 / 4)`, `H1` yields
   `D.card ≤ (4 * k * C₀ + 1) * N * exp(-c₁ * (log n) ^ ε₀)`, so the ceiling witness
   `a = ⌈(4 * k * C₀ + 1) * (2 * n) * exp(-(c₁ / k) * (log n) ^ ε₀)⌉₊` satisfies `D.card ≤ a ^ k`.
3. **Bounded-scale elimination**: For `2 ≤ n < N₀`, `a = 2 * n` satisfies `D.card ≤ (2 * n) ^ k`
   directly after raising `C ≥ 2 * exp((c₁ / k) * (log N₀) ^ ε₀)`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1_H2_R1

open Finset Real
open scoped Classical

/-- Unconditional Varnavides interval supersaturation: if every `k`-AP-free subset of `Icc 1 L`
(`2 ≤ k`, `1 ≤ N`, `2 ≤ L ≤ 2 * k * N`) has cardinality at most `M`, then every `D ⊆ Icc 1 N`
satisfies `2 * k * N * L * D.card ≤ 8 * k ^ 2 * N ^ 2 * M + 2 * L ^ 3 * edges D`. -/
def H1 : Prop :=
  ∀ k N L M : ℕ, 2 ≤ k → 1 ≤ N → 2 ≤ L → L ≤ 2 * k * N →
    (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 L →
      (∀ a d : ℕ, 0 < d → ∃ i : Fin k, a + i.val * d ∉ S) → S.card ≤ M) →
    ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 N →
      2 * k * N * L * D.card ≤
        8 * k ^ 2 * N ^ 2 * M +
          2 * L ^ 3 * ((D ×ˢ D).filter fun p =>
            p.1 < p.2 ∧ ∀ i < k, p.1 + i * (p.2 - p.1) ∈ D).card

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

lemma eighth_root_bounds {x : ℕ} (hx : 16 ^ 8 ≤ x) :
    let L := Nat.sqrt (Nat.sqrt (Nat.sqrt x))
    16 ≤ L ∧ L ^ 8 ≤ x ∧ x ≤ L ^ 9 := by
  dsimp only
  set s1 := Nat.sqrt x
  set s2 := Nat.sqrt s1
  set L := Nat.sqrt s2
  have hs1_ge : 16 ^ 4 ≤ s1 := by rw [Nat.le_sqrt]; omega
  have hs2_ge : 16 ^ 2 ≤ s2 := by rw [Nat.le_sqrt]; omega
  have hL_ge : 16 ≤ L := by rw [Nat.le_sqrt]; omega
  have hL2 : L ^ 2 ≤ s2 := by rw [sq]; exact Nat.sqrt_le s2
  have hs2_2 : s2 ^ 2 ≤ s1 := by rw [sq]; exact Nat.sqrt_le s1
  have hs1_2 : s1 ^ 2 ≤ x := by rw [sq]; exact Nat.sqrt_le x
  have hL8 : L ^ 8 ≤ x := by
    have h1 : L ^ 4 ≤ s1 := by
      calc L ^ 4 = (L ^ 2) ^ 2 := by ring
        _ ≤ s2 ^ 2 := Nat.pow_le_pow_left hL2 2
        _ ≤ s1 := hs2_2
    calc L ^ 8 = (L ^ 4) ^ 2 := by ring
      _ ≤ s1 ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ x := hs1_2
  have hs2_lt : s2 < (L + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt s2
    calc s2 < (L + 1) * (L + 1) := this
      _ = (L + 1) ^ 2 := by ring
  have hs1_lt : s1 < (s2 + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt s1
    calc s1 < (s2 + 1) * (s2 + 1) := this
      _ = (s2 + 1) ^ 2 := by ring
  have hx_lt : x < (s1 + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt x
    calc x < (s1 + 1) * (s1 + 1) := this
      _ = (s1 + 1) ^ 2 := by ring
  have hs1_le4 : s1 + 1 ≤ (L + 1) ^ 4 := by
    have h1 : s2 + 1 ≤ (L + 1) ^ 2 := by omega
    have h2 : (s2 + 1) ^ 2 ≤ ((L + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : ((L + 1) ^ 2) ^ 2 = (L + 1) ^ 4 := by ring
    omega
  have hx_le8 : x ≤ (L + 1) ^ 8 := by
    have h1 : (s1 + 1) ^ 2 ≤ ((L + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left hs1_le4 2
    calc x ≤ (s1 + 1) ^ 2 := hx_lt.le
      _ ≤ ((L + 1) ^ 4) ^ 2 := h1
      _ = (L + 1) ^ 8 := by ring
  have h8_le9 : (L + 1) ^ 8 ≤ L ^ 9 := by
    have hsq : (L + 1) ^ 2 ≤ 2 * L ^ 2 := by nlinarith
    have hpow : ((L + 1) ^ 2) ^ 4 ≤ (2 * L ^ 2) ^ 4 := Nat.pow_le_pow_left hsq 4
    have h1 : (L + 1) ^ 8 ≤ 16 * L ^ 8 := by
      calc (L + 1) ^ 8 = ((L + 1) ^ 2) ^ 4 := by ring
        _ ≤ (2 * L ^ 2) ^ 4 := hpow
        _ = 16 * L ^ 8 := by ring
    have h2 : 16 * L ^ 8 ≤ L * L ^ 8 := Nat.mul_le_mul_right _ hL_ge
    calc (L + 1) ^ 8 ≤ 16 * L ^ 8 := h1
      _ ≤ L * L ^ 8 := h2
      _ = L ^ 9 := by ring
  exact ⟨hL_ge, hL8, hx_le8.trans h8_le9⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1.H2 := by
  intro hvarn hcore k hk
  obtain ⟨C₀, c₀, ε₀, hC₀, hc₀, hε₀, hε₁, L₀, hL₀⟩ := hcore k hk
  let c₁ : ℝ := min (c₀ / (9 : ℝ) ^ ε₀) (1 / 4)
  have hc₁_pos : 0 < c₁ := lt_min (div_pos hc₀ (Real.rpow_pos_of_pos (by norm_num) ε₀)) (by norm_num)
  have hc₁_quarter : c₁ ≤ 1 / 4 := min_le_right _ _
  have hc₁_scaled : c₁ * (9 : ℝ) ^ ε₀ ≤ c₀ := by
    have h9pos : 0 < (9 : ℝ) ^ ε₀ := Real.rpow_pos_of_pos (by norm_num) ε₀
    exact (le_div_iff₀ h9pos).mp (min_le_left _ _)
  let c : ℝ := c₁ / (k : ℝ)
  have hc_pos : 0 < c := div_pos hc₁_pos (by positivity)
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]
    rw [div_le_one (by positivity : (0 : ℝ) < (k : ℝ))]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  let L_thr : ℕ := max L₀ 16
  let N₀ : ℕ := L_thr ^ 8 + 3
  let C_a : ℝ := 4 * (k : ℝ) * C₀ + 1
  have hCa_ge1 : (1 : ℝ) ≤ C_a := by
    dsimp only [C_a]
    have hnn : (0 : ℝ) ≤ 4 * (k : ℝ) * C₀ := by positivity
    linarith
  let C : ℝ := max (2 * C_a + 1) (2 * Real.exp (c * (Real.log (N₀ : ℝ)) ^ ε₀))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * C_a + 1) (le_max_left _ _)
  refine ⟨C, c, ε₀, hC_pos, hc_pos, hε₀, ?_⟩
  intro n hn
  dsimp only
  set N := (2 * n) ^ k
  set m := (2 * n) ^ (k - 1)
  have hN_pos : 1 ≤ N := Nat.one_le_pow k (2 * n) (by omega)
  have h2nm : 2 * n * m = N := by
    dsimp only [N, m]
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  by_cases hn_big : N₀ ≤ n
  · have h2n_ge : 16 ^ 8 ≤ 2 * n := by
      have h1 : 16 ≤ L_thr := le_max_right L₀ 16
      have h2 : 16 ^ 8 ≤ L_thr ^ 8 := Nat.pow_le_pow_left h1 8
      dsimp only [N₀] at hn_big
      omega
    obtain ⟨hL16, hL8, h2n_le9⟩ := eighth_root_bounds h2n_ge
    set L : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))
    have hL_ge_L₀ : L₀ ≤ L := by
      have hL8_le : L_thr ^ 8 ≤ 2 * n := by dsimp only [N₀] at hn_big; omega
      have h4 : L_thr ^ 4 ≤ Nat.sqrt (2 * n) := by
        rw [Nat.le_sqrt]
        calc L_thr ^ 4 * L_thr ^ 4 = L_thr ^ 8 := by ring
          _ ≤ 2 * n := hL8_le
      have h2 : L_thr ^ 2 ≤ Nat.sqrt (Nat.sqrt (2 * n)) := by
        rw [Nat.le_sqrt]
        calc L_thr ^ 2 * L_thr ^ 2 = L_thr ^ 4 := by ring
          _ ≤ Nat.sqrt (2 * n) := h4
      have h1 : L_thr ≤ L := by
        rw [Nat.le_sqrt]
        calc L_thr * L_thr = L_thr ^ 2 := by ring
          _ ≤ Nat.sqrt (Nat.sqrt (2 * n)) := h2
      exact (le_max_left L₀ 16).trans h1
    have hL_le_2kN : L ≤ 2 * k * N := by
      have hL_le_2n : L ≤ 2 * n := (Nat.le_self_pow (by decide : 8 ≠ 0) L).trans hL8
      have h2n_le_N : 2 * n ≤ N := Nat.le_self_pow (by omega : k ≠ 0) (2 * n)
      have hN_le : N ≤ 2 * k * N := Nat.le_mul_of_pos_left N (by omega)
      omega
    let M : ℕ := Nat.floor (C₀ * (L : ℝ) * Real.exp (-c₀ * (Real.log (L : ℝ)) ^ ε₀))
    have hM_bound : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 L →
        (∀ a d : ℕ, 0 < d → ∃ i : Fin k, a + i.val * d ∉ S) → S.card ≤ M := by
      intro S hSI hfree
      exact Nat.le_floor (hL₀ L hL_ge_L₀ S hSI hfree)
    have hn3 : 3 ≤ n := by dsimp only [N₀] at hn_big; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      exact one_lt_log_three.le.trans (Real.log_le_log (by norm_num) h3n)
    have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    have hlogn_le : Real.log (n : ℝ) ≤ 9 * Real.log (L : ℝ) := by
      have hle_r : (n : ℝ) ≤ (L : ℝ) ^ 9 := by exact_mod_cast (by omega : n ≤ L ^ 9)
      have h1 := Real.log_le_log hn_pos hle_r
      rwa [Real.log_pow] at h1
    have hexp_cmp : Real.exp (-c₀ * (Real.log (L : ℝ)) ^ ε₀) ≤
        Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀) := by
      apply Real.exp_le_exp.mpr
      have hrpow : (Real.log (n : ℝ)) ^ ε₀ ≤ (9 * Real.log (L : ℝ)) ^ ε₀ :=
        Real.rpow_le_rpow (by linarith) hlogn_le hε₀.le
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9) hlogL_nn] at hrpow
      have h1 : c₁ * (Real.log (n : ℝ)) ^ ε₀ ≤ c₁ * ((9 : ℝ) ^ ε₀ * (Real.log (L : ℝ)) ^ ε₀) :=
        mul_le_mul_of_nonneg_left hrpow hc₁_pos.le
      have h2 : c₁ * ((9 : ℝ) ^ ε₀ * (Real.log (L : ℝ)) ^ ε₀) =
          (c₁ * (9 : ℝ) ^ ε₀) * (Real.log (L : ℝ)) ^ ε₀ := by ring
      have h3 : (c₁ * (9 : ℝ) ^ ε₀) * (Real.log (L : ℝ)) ^ ε₀ ≤ c₀ * (Real.log (L : ℝ)) ^ ε₀ :=
        mul_le_mul_of_nonneg_right hc₁_scaled (Real.rpow_nonneg hlogL_nn ε₀)
      linarith
    have hrpow_le : (Real.log (n : ℝ)) ^ ε₀ ≤ Real.log (n : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hlogn_ge1 hε₁.le
      rwa [Real.rpow_one] at h1
    have hexp4 : (1 : ℝ) ≤ (n : ℝ) * (Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀)) ^ 4 := by
      have hrnn : 0 ≤ (Real.log (n : ℝ)) ^ ε₀ := Real.rpow_nonneg (by linarith) ε₀
      have h4c : 4 * c₁ * (Real.log (n : ℝ)) ^ ε₀ ≤ Real.log (n : ℝ) := by nlinarith
      have h1 : Real.exp (-Real.log (n : ℝ)) ≤ Real.exp (-4 * c₁ * (Real.log (n : ℝ)) ^ ε₀) :=
        Real.exp_le_exp.mpr (by linarith)
      have hpow : (Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀)) ^ 4 =
          Real.exp (-4 * c₁ * (Real.log (n : ℝ)) ^ ε₀) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hpow]
      have h2 : (n : ℝ) * Real.exp (-Real.log (n : ℝ)) = 1 := by
        rw [Real.exp_neg, Real.exp_log hn_pos, mul_inv_cancel₀ hn_pos.ne']
      have h3 := mul_le_mul_of_nonneg_left h1 hn_pos.le
      linarith
    have hL2sqrt_le : ((L ^ 2 * (2 * n).sqrt : ℕ) : ℝ) ≤
        ((2 * n : ℕ) : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀) := by
      have hsq_nat : (2 * n).sqrt ^ 2 ≤ 2 * n := by rw [sq]; exact Nat.sqrt_le _
      have hpow4_nat : (L ^ 2 * (2 * n).sqrt) ^ 4 ≤ (2 * n) ^ 3 := by
        have h1 : (L ^ 2 * (2 * n).sqrt) ^ 4 = L ^ 8 * ((2 * n).sqrt ^ 2) ^ 2 := by ring
        rw [h1]
        have h2 : ((2 * n).sqrt ^ 2) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left hsq_nat 2
        calc L ^ 8 * ((2 * n).sqrt ^ 2) ^ 2 ≤ (2 * n) * (2 * n) ^ 2 := Nat.mul_le_mul hL8 h2
          _ = (2 * n) ^ 3 := by ring
      have hpow4_r : (((L ^ 2 * (2 * n).sqrt : ℕ) : ℝ)) ^ 4 ≤ (((2 * n : ℕ) : ℝ)) ^ 3 := by
        exact_mod_cast hpow4_nat
      have hrhs4 : (((2 * n : ℕ) : ℝ)) ^ 3 ≤
          (((2 * n : ℕ) : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀)) ^ 4 := by
        have heq : (((2 * n : ℕ) : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀)) ^ 4 =
            2 * (((2 * n : ℕ) : ℝ)) ^ 3 *
              ((n : ℝ) * (Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀)) ^ 4) := by
          push_cast; ring
        rw [heq]
        have hpos3 : (0 : ℝ) ≤ (((2 * n : ℕ) : ℝ)) ^ 3 := by positivity
        nlinarith
      by_contra hgt
      push Not at hgt
      have hlt4 := pow_lt_pow_left₀ hgt (by positivity) (by decide : 4 ≠ 0)
      linarith
    let a_real : ℝ := C_a * (2 * (n : ℝ)) * Real.exp (-c * (Real.log (n : ℝ)) ^ ε₀)
    let a : ℕ := Nat.ceil a_real
    refine ⟨a, ?_, ?_⟩
    · have ha_le : (a : ℝ) ≤ a_real + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hone_le : (1 : ℝ) ≤ (n : ℝ) * Real.exp (-c * (Real.log (n : ℝ)) ^ ε₀) := by
        have hrnn : 0 ≤ (Real.log (n : ℝ)) ^ ε₀ := Real.rpow_nonneg (by linarith) ε₀
        have hc_r : c * (Real.log (n : ℝ)) ^ ε₀ ≤ Real.log (n : ℝ) := by nlinarith
        have h1 : Real.exp (-Real.log (n : ℝ)) ≤ Real.exp (-c * (Real.log (n : ℝ)) ^ ε₀) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : (n : ℝ) * Real.exp (-Real.log (n : ℝ)) = 1 := by
          rw [Real.exp_neg, Real.exp_log hn_pos, mul_inv_cancel₀ hn_pos.ne']
        have h3 := mul_le_mul_of_nonneg_left h1 hn_pos.le
        linarith
      have h2Ca_le : 2 * C_a + 1 ≤ C := le_max_left _ _
      have hexp_nn : 0 ≤ (n : ℝ) * Real.exp (-c * (Real.log (n : ℝ)) ^ ε₀) := by positivity
      have hbound : a_real + 1 ≤ (2 * C_a + 1) * (n : ℝ) * Real.exp (-c * (Real.log (n : ℝ)) ^ ε₀) := by
        dsimp only [a_real]; linarith
      have hC_step := mul_le_mul_of_nonneg_right h2Ca_le hexp_nn
      linarith
    · intro D hDI hedges
      have hv := hvarn k N L M (by omega) hN_pos (by omega) hL_le_2kN hM_bound D hDI
      have hv_r : (2 * (k : ℝ) * (N : ℝ) * (L : ℝ)) * (D.card : ℝ) ≤
          8 * (k : ℝ) ^ 2 * (N : ℝ) ^ 2 * (M : ℝ) +
            2 * (L : ℝ) ^ 3 * ((N : ℝ) * (m : ℝ) * ((2 * n).sqrt : ℝ)) := by
        have h1 : 2 * k * N * L * D.card ≤
            8 * k ^ 2 * N ^ 2 * M + 2 * L ^ 3 * (N * m * (2 * n).sqrt) :=
          hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hedges) _)
        have h2 : ((2 * k * N * L * D.card : ℕ) : ℝ) ≤
            ((8 * k ^ 2 * N ^ 2 * M + 2 * L ^ 3 * (N * m * (2 * n).sqrt) : ℕ) : ℝ) := by
          exact_mod_cast h1
        push_cast at h2
        linarith
      have hM_r : (M : ℝ) ≤ C₀ * (L : ℝ) * Real.exp (-c₀ * (Real.log (L : ℝ)) ^ ε₀) :=
        Nat.floor_le (by positivity)
      have hterm1 : 8 * (k : ℝ) ^ 2 * (N : ℝ) ^ 2 * (M : ℝ) ≤
          (2 * (k : ℝ) * (N : ℝ) * (L : ℝ)) *
            (4 * (k : ℝ) * C₀ * (N : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀)) := by
        calc 8 * (k : ℝ) ^ 2 * (N : ℝ) ^ 2 * (M : ℝ)
            ≤ 8 * (k : ℝ) ^ 2 * (N : ℝ) ^ 2 *
                (C₀ * (L : ℝ) * Real.exp (-c₀ * (Real.log (L : ℝ)) ^ ε₀)) :=
              mul_le_mul_of_nonneg_left hM_r (by positivity)
          _ ≤ 8 * (k : ℝ) ^ 2 * (N : ℝ) ^ 2 *
                (C₀ * (L : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp_cmp (by positivity)) (by positivity)
          _ = (2 * (k : ℝ) * (N : ℝ) * (L : ℝ)) *
                (4 * (k : ℝ) * C₀ * (N : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀)) := by ring
      have hterm2 : 2 * (L : ℝ) ^ 3 * ((N : ℝ) * (m : ℝ) * ((2 * n).sqrt : ℝ)) ≤
          (2 * (k : ℝ) * (N : ℝ) * (L : ℝ)) *
            ((N : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀)) := by
        have h2nm_r : ((2 * n : ℕ) : ℝ) * (m : ℝ) = (N : ℝ) := by exact_mod_cast h2nm
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have hstep : (L : ℝ) ^ 2 * ((2 * n).sqrt : ℝ) ≤
            ((2 * n : ℕ) : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀) := by
          have := hL2sqrt_le; push_cast at this; push_cast; linarith
        calc 2 * (L : ℝ) ^ 3 * ((N : ℝ) * (m : ℝ) * ((2 * n).sqrt : ℝ))
            = (2 * (N : ℝ) * (L : ℝ)) * ((m : ℝ) * ((L : ℝ) ^ 2 * ((2 * n).sqrt : ℝ))) := by ring
          _ ≤ (2 * (N : ℝ) * (L : ℝ)) *
                ((m : ℝ) * (((2 * n : ℕ) : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg m)) (by positivity)
          _ = (2 * (N : ℝ) * (L : ℝ)) *
                ((((2 * n : ℕ) : ℝ) * (m : ℝ)) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀)) := by ring
          _ = (2 * (N : ℝ) * (L : ℝ)) * ((N : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀)) := by
              rw [h2nm_r]
          _ ≤ (2 * (k : ℝ) * (N : ℝ) * (L : ℝ)) *
                ((N : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀)) := by
              have hpos : 0 ≤ (2 * (N : ℝ) * (L : ℝ)) *
                  ((N : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀)) := by positivity
              have hmul := mul_le_mul_of_nonneg_right hk1 hpos
              linarith
      have hdenom_pos : (0 : ℝ) < 2 * (k : ℝ) * (N : ℝ) * (L : ℝ) := by positivity
      have hD_le : (D.card : ℝ) ≤ C_a * (N : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀) := by
        have hcomb : (2 * (k : ℝ) * (N : ℝ) * (L : ℝ)) * (D.card : ℝ) ≤
            (2 * (k : ℝ) * (N : ℝ) * (L : ℝ)) *
              (C_a * (N : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀)) := by
          have hr : (2 * (k : ℝ) * (N : ℝ) * (L : ℝ)) *
              (C_a * (N : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀)) =
            (2 * (k : ℝ) * (N : ℝ) * (L : ℝ)) *
              (4 * (k : ℝ) * C₀ * (N : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀)) +
            (2 * (k : ℝ) * (N : ℝ) * (L : ℝ)) *
              ((N : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀)) := by
            dsimp only [C_a]; ring
          linarith
        exact le_of_mul_le_mul_left hcomb hdenom_pos
      have ha_pow : C_a * (N : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀) ≤ (a : ℝ) ^ k := by
        have ha_ge : a_real ≤ (a : ℝ) := Nat.le_ceil a_real
        have hpow_ge : a_real ^ k ≤ (a : ℝ) ^ k := pow_le_pow_left₀ (by positivity) ha_ge k
        have hareal_pow : a_real ^ k =
            C_a ^ k * (N : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀) := by
          dsimp only [a_real, N]
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
          have hck : (k : ℝ) * (-c * (Real.log (n : ℝ)) ^ ε₀) = -c₁ * (Real.log (n : ℝ)) ^ ε₀ := by
            dsimp only [c]
            have hkne : (k : ℝ) ≠ 0 := by positivity
            field_simp [hkne]
          rw [hck]
          push_cast
          ring
        have hCa_pow : C_a ≤ C_a ^ k := le_self_pow₀ hCa_ge1 (by omega : k ≠ 0)
        have h1 : C_a * (N : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀) ≤
            C_a ^ k * (N : ℝ) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ ε₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCa_pow (Nat.cast_nonneg N))
            (Real.exp_pos _).le
        linarith
      have hD_pow : ((D.card : ℕ) : ℝ) ≤ ((a ^ k : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast hD_pow
  · refine ⟨2 * n, ?_, ?_⟩
    · have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (le_of_not_ge hn_big)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_le : Real.log (n : ℝ) ≤ Real.log (N₀ : ℝ) := Real.log_le_log hn_pos hn_le
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hrpow : (Real.log (n : ℝ)) ^ ε₀ ≤ (Real.log (N₀ : ℝ)) ^ ε₀ :=
        Real.rpow_le_rpow hlog_nn hlog_le hε₀.le
      have hone : (1 : ℝ) ≤ Real.exp (c * (Real.log (N₀ : ℝ)) ^ ε₀) *
          Real.exp (-c * (Real.log (n : ℝ)) ^ ε₀) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have hC_ge : 2 * Real.exp (c * (Real.log (N₀ : ℝ)) ^ ε₀) ≤ C := le_max_right _ _
      calc ((2 * n : ℕ) : ℝ)
          = 2 * (n : ℝ) * 1 := by push_cast; ring
        _ ≤ 2 * (n : ℝ) * (Real.exp (c * (Real.log (N₀ : ℝ)) ^ ε₀) *
              Real.exp (-c * (Real.log (n : ℝ)) ^ ε₀)) :=
            mul_le_mul_of_nonneg_left hone (by positivity)
        _ = (2 * Real.exp (c * (Real.log (N₀ : ℝ)) ^ ε₀)) * (n : ℝ) *
              Real.exp (-c * (Real.log (n : ℝ)) ^ ε₀) := by ring
        _ ≤ C * (n : ℝ) * Real.exp (-c * (Real.log (n : ℝ)) ^ ε₀) := by
            have h1 := mul_le_mul_of_nonneg_right hC_ge (by positivity :
              (0 : ℝ) ≤ (n : ℝ) * Real.exp (-c * (Real.log (n : ℝ)) ^ ε₀))
            linarith
    · intro D hDI _
      have hle := Finset.card_le_card hDI
      rw [Nat.card_Icc] at hle
      dsimp only [N] at hle hN_pos
      omega

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1_H2_R1
