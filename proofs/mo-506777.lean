import OMAStatements.S_mo_506777
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecificLimits.Normed

namespace OMA_mo_506777

open Filter Topology

private noncomputable def H (n k : ℕ) : ℝ :=
  ((n + k).factorial : ℝ) * ((2 * k).factorial : ℝ) / ((n + 3 * k).factorial : ℝ)

private lemma H_pos (n k : ℕ) : 0 < H n k := by
  unfold H
  positivity

private lemma H_zero (k : ℕ) : H 0 k = 1 / ((3 * k).choose k : ℝ) := by
  unfold H
  simp only [zero_add]
  have hcho : (3 * k).choose k * k.factorial * (2 * k).factorial = (3 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
    have hsub : 3 * k - k = 2 * k := by omega
    rwa [hsub] at h
  have hchoR : ((3 * k).choose k : ℝ) * (k.factorial : ℝ) * ((2 * k).factorial : ℝ)
      = ((3 * k).factorial : ℝ) := by exact_mod_cast hcho
  have hpos1 : (0 : ℝ) < ((3 * k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k ≤ 3 * k by omega)
  have hpos2 : (0 : ℝ) < ((3 * k).factorial : ℝ) := by positivity
  rw [div_eq_div_iff hpos2.ne' hpos1.ne']
  linarith

private lemma H_step_n (n k : ℕ) :
    H (n + 1) k = (((n : ℝ) + k + 1) / ((n : ℝ) + 3 * k + 1)) * H n k := by
  unfold H
  have h1 : n + 1 + k = (n + k) + 1 := by omega
  have h2 : n + 1 + 3 * k = (n + 3 * k) + 1 := by omega
  rw [h1, h2, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hp1 : ((n + 3 * k).factorial : ℝ) ≠ 0 := by positivity
  have hp2 : ((n : ℝ) + 3 * k + 1) ≠ 0 := by positivity
  field_simp

private lemma H_step_k (n k : ℕ) :
    H n (k + 1) =
      (((n : ℝ) + k + 1) * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) /
        (((n : ℝ) + 3 * k + 1) * ((n : ℝ) + 3 * k + 2) * ((n : ℝ) + 3 * k + 3))) * H n k := by
  unfold H
  have h1 : n + (k + 1) = (n + k) + 1 := by omega
  have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  have h3 : n + 3 * (k + 1) = (n + 3 * k + 2) + 1 := by omega
  have h4 : n + 3 * k + 2 = (n + 3 * k + 1) + 1 := by omega
  rw [h1, h2, h3, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, h4, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hp1 : ((n + 3 * k).factorial : ℝ) ≠ 0 := by positivity
  have hp2 : ((n : ℝ) + 3 * k + 1) ≠ 0 := by positivity
  have hp3 : ((n : ℝ) + 3 * k + 2) ≠ 0 := by positivity
  have hp4 : ((n : ℝ) + 3 * k + 3) ≠ 0 := by positivity
  field_simp
  ring

private lemma H_one (n : ℕ) : H n 1 = 2 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  unfold H
  have hfac : (n + 3 * 1).factorial = (n + 3) * ((n + 2) * (n + 1).factorial) := by
    have h1 : n + 3 * 1 = (n + 2) + 1 := by omega
    have h2 : n + 2 = (n + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
  have hf2 : (2 * 1).factorial = 2 := by decide
  rw [hfac, hf2]
  push_cast
  have hp1 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  have hp2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hp3 : ((n : ℝ) + 3) ≠ 0 := by positivity
  field_simp

private lemma H_bound (n j : ℕ) :
    H n (j + 1) ≤ (2 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) * (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero =>
    simp only [zero_add, pow_zero, mul_one, H_one, le_refl]
  | succ j ih =>
    rw [H_step_k n (j + 1)]
    have hHpos : 0 < H n (j + 1) := H_pos n (j + 1)
    set k : ℝ := ((j + 1 : ℕ) : ℝ)
    have hk : (1 : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast (by omega : 1 ≤ j + 1)
    have hn : (0 : ℝ) ≤ n := by positivity
    have hden : 0 < ((n : ℝ) + 3 * k + 1) * ((n : ℝ) + 3 * k + 2) * ((n : ℝ) + 3 * k + 3) := by
      positivity
    have hratio :
        ((n : ℝ) + k + 1) * (2 * k + 1) * (2 * k + 2) /
          (((n : ℝ) + 3 * k + 1) * ((n : ℝ) + 3 * k + 2) * ((n : ℝ) + 3 * k + 3)) ≤ 1 / 2 := by
      rw [div_le_iff₀ hden]
      have h1 : (n : ℝ) + k + 1 ≤ (n : ℝ) + 3 * k + 1 := by linarith
      have h2 : 3 * (2 * k + 1) ≤ 2 * ((n : ℝ) + 3 * k + 2) := by linarith
      have h3 : 3 * (2 * k + 2) ≤ 2 * ((n : ℝ) + 3 * k + 3) := by linarith
      have h23 : 9 * ((2 * k + 1) * (2 * k + 2))
          ≤ 4 * (((n : ℝ) + 3 * k + 2) * ((n : ℝ) + 3 * k + 3)) := by nlinarith
      have h123 : 9 * (((n : ℝ) + k + 1) * ((2 * k + 1) * (2 * k + 2)))
          ≤ 4 * (((n : ℝ) + 3 * k + 1) * (((n : ℝ) + 3 * k + 2) * ((n : ℝ) + 3 * k + 3))) := by
        have hmul := mul_le_mul h1 h23 (by positivity) (by linarith)
        linarith
      nlinarith
    calc
      (((n : ℝ) + k + 1) * (2 * k + 1) * (2 * k + 2) /
          (((n : ℝ) + 3 * k + 1) * ((n : ℝ) + 3 * k + 2) * ((n : ℝ) + 3 * k + 3))) * H n (j + 1)
        ≤ (1 / 2 : ℝ) * H n (j + 1) := mul_le_mul_of_nonneg_right hratio hHpos.le
      _ ≤ (1 / 2 : ℝ) * ((2 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) * (1 / 2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (2 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) * (1 / 2 : ℝ) ^ (j + 1) := by
          rw [pow_succ]; ring

private lemma wz_hasSum (F G : ℕ → ℕ → ℝ) (C_F C_G L : ℝ)
    (hCF : 0 ≤ C_F)
    (hWZ : ∀ n k, 1 ≤ k → F (n + 1) k - F n k = G n (k + 1) - G n k)
    (hF_bd : ∀ n j, |F n (j + 1)| ≤ C_F * (2 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) * (1 / 2 : ℝ) ^ j)
    (hG_bd : ∀ n j, |G n (j + 1)| ≤ C_G * (2 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) * (1 / 2 : ℝ) ^ j)
    (hG1 : HasSum (fun n => G n 1) L) :
    HasSum (fun j => F 0 (j + 1)) L := by
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom_sum : ∑' j : ℕ, (1 / 2 : ℝ) ^ j = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hF_sum : ∀ n, Summable (fun j : ℕ => F n (j + 1)) := fun n => by
    refine Summable.of_norm_bounded (hgeom.mul_left (C_F * (2 / (((n : ℝ) + 2) * ((n : ℝ) + 3)))))
      fun j => ?_
    simpa [Real.norm_eq_abs, mul_assoc] using hF_bd n j
  let s : ℕ → ℝ := fun n => ∑' j : ℕ, F n (j + 1)
  have hs_tendsto : Tendsto s atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun n : ℕ => 4 * C_F / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hupper
    have h1 : ‖s n‖ ≤ ∑' j : ℕ, ‖F n (j + 1)‖ := norm_tsum_le_tsum_norm (hF_sum n).norm
    have h2 : ∑' j : ℕ, ‖F n (j + 1)‖
        ≤ ∑' j : ℕ, (C_F * (2 / (((n : ℝ) + 2) * ((n : ℝ) + 3)))) * (1 / 2 : ℝ) ^ j := by
      refine (hF_sum n).norm.tsum_le_tsum (fun j => ?_) (hgeom.mul_left _)
      simpa [Real.norm_eq_abs, mul_assoc] using hF_bd n j
    have h3 : ∑' j : ℕ, (C_F * (2 / (((n : ℝ) + 2) * ((n : ℝ) + 3)))) * (1 / 2 : ℝ) ^ j
        = 4 * C_F / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
      rw [tsum_mul_left, hgeom_sum]
      ring
    have h4 : 4 * C_F / (((n : ℝ) + 2) * ((n : ℝ) + 3)) ≤ 4 * C_F / ((n : ℝ) + 2) := by
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hn3 : (1 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hmul : (n : ℝ) + 2 ≤ ((n : ℝ) + 2) * ((n : ℝ) + 3) := by nlinarith
      exact div_le_div_of_nonneg_left (by positivity) hn2 hmul
    linarith
  have hs_step : ∀ n, s (n + 1) - s n = -G n 1 := fun n => by
    have hLHS : Tendsto (fun K : ℕ => ∑ j ∈ Finset.range K, (F (n + 1) (j + 1) - F n (j + 1)))
        atTop (𝓝 (s (n + 1) - s n)) :=
      ((hF_sum (n + 1)).hasSum.sub (hF_sum n).hasSum).tendsto_sum_nat
    have hG_zero : Tendsto (fun K : ℕ => G n (K + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hpow : Tendsto (fun K : ℕ => (C_G * (2 / (((n : ℝ) + 2) * ((n : ℝ) + 3)))) * (1 / 2 : ℝ) ^ K)
          atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (C_G * (2 / (((n : ℝ) + 2) * ((n : ℝ) + 3))))
      refine squeeze_zero (fun K => norm_nonneg _) (fun K => ?_) hpow
      simpa [Real.norm_eq_abs, mul_assoc] using hG_bd n K
    have hRHS : Tendsto (fun K : ℕ => G n (K + 1) - G n 1) atTop (𝓝 (-G n 1)) := by
      simpa using hG_zero.sub tendsto_const_nhds
    have heq : ∀ K : ℕ, ∑ j ∈ Finset.range K, (F (n + 1) (j + 1) - F n (j + 1)) = G n (K + 1) - G n 1 := by
      intro K
      have hcongr : ∑ j ∈ Finset.range K, (F (n + 1) (j + 1) - F n (j + 1))
          = ∑ j ∈ Finset.range K, (G n (j + 2) - G n (j + 1)) :=
        Finset.sum_congr rfl fun j _ => hWZ n (j + 1) (by omega)
      rw [hcongr]
      simpa using Finset.sum_range_sub (fun j => G n (j + 1)) K
    exact tendsto_nhds_unique hLHS (by simpa [heq] using hRHS)
  have hsum_G1 : ∀ N : ℕ, ∑ n ∈ Finset.range N, G n 1 = s 0 - s N := by
    intro N
    have hcongr : ∑ n ∈ Finset.range N, G n 1 = ∑ n ∈ Finset.range N, (s n - s (n + 1)) :=
      Finset.sum_congr rfl fun n _ => by linarith [hs_step n]
    rw [hcongr, Finset.sum_range_sub']
  have hL_eq : L = s 0 := by
    have h1 := hG1.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => s 0 - s N) atTop (𝓝 (s 0)) := by
      simpa using tendsto_const_nhds.sub hs_tendsto
    exact tendsto_nhds_unique h1 (by simpa [hsum_G1] using h2)
  rw [hL_eq]
  exact (hF_sum 0).hasSum

private noncomputable def r2 (k : ℕ) : ℝ :=
  (46 * (k : ℝ) ^ 2 + 35 * (k : ℝ) + 7) /
    ((k : ℝ) ^ 2 * (2 * (k : ℝ) + 1) * (3 * (k : ℝ) + 1))

private noncomputable def r3 (k : ℕ) : ℝ :=
  (414 * (k : ℝ) ^ 3 + 177 * (k : ℝ) ^ 2 - 30 * (k : ℝ) - 13) /
    ((k : ℝ) ^ 2 * (3 * (k : ℝ) + 1) ^ 2 * (3 * (k : ℝ) - 1))

private noncomputable def aA (n k : ℕ) : ℝ :=
  (46 * (k : ℝ) ^ 4 + 46 * (k : ℝ) ^ 3 * n + 35 * (k : ℝ) ^ 3
    + 18 * (k : ℝ) ^ 2 * (n : ℝ) ^ 2 + 27 * (k : ℝ) ^ 2 * n + 7 * (k : ℝ) ^ 2
    + 2 * (k : ℝ) * (n : ℝ) ^ 3 + 9 * (k : ℝ) * (n : ℝ) ^ 2 + 4 * (k : ℝ) * n
    + (n : ℝ) ^ 3 + (n : ℝ) ^ 2) /
    ((k : ℝ) ^ 2 * ((k : ℝ) + n) ^ 2 * (2 * (k : ℝ) + 1) * (3 * (k : ℝ) + n + 1))

private noncomputable def bA (n k : ℕ) : ℝ :=
  2 * (3 * (k : ℝ) + n) / ((k : ℝ) * ((k : ℝ) + n) ^ 2)

private noncomputable def pB (n k : ℕ) : ℝ :=
  207 * (k : ℝ) ^ 6 + 345 * (k : ℝ) ^ 5 * n - 360 * (k : ℝ) ^ 5
    + 242 * (k : ℝ) ^ 4 * (n : ℝ) ^ 2 - 567 * (k : ℝ) ^ 4 * n + 178 * (k : ℝ) ^ 4
    + 86 * (k : ℝ) ^ 3 * (n : ℝ) ^ 3 - 374 * (k : ℝ) ^ 3 * (n : ℝ) ^ 2
    + 249 * (k : ℝ) ^ 3 * n - 26 * (k : ℝ) ^ 3
    + 15 * (k : ℝ) ^ 2 * (n : ℝ) ^ 4 - 120 * (k : ℝ) ^ 2 * (n : ℝ) ^ 3
    + 143 * (k : ℝ) ^ 2 * (n : ℝ) ^ 2 - 30 * (k : ℝ) ^ 2 * n
    + (k : ℝ) * (n : ℝ) ^ 5 - 18 * (k : ℝ) * (n : ℝ) ^ 4
    + 35 * (k : ℝ) * (n : ℝ) ^ 3 - 14 * (k : ℝ) * (n : ℝ) ^ 2
    - (n : ℝ) ^ 5 + 3 * (n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 3

private noncomputable def aB (n k : ℕ) : ℝ :=
  3 * pB n k /
    ((k : ℝ) ^ 2 * ((k : ℝ) + n) ^ 2 * (2 * (k : ℝ) - 1) *
      (3 * (k : ℝ) + n) * (3 * (k : ℝ) + n - 1) * (3 * (k : ℝ) + n - 2))

private noncomputable def bB (n k : ℕ) : ℝ :=
  6 * ((k : ℝ) - 1) * (3 * (k : ℝ) + n) * (3 * (k : ℝ) + n - 1) /
    ((k : ℝ) * ((k : ℝ) + n) ^ 2 * (2 * (k : ℝ) - 1) * (3 * (k : ℝ) + n - 2))

private noncomputable def v (k : ℕ) : ℝ :=
  (207 * (k : ℝ) ^ 3 - 360 * (k : ℝ) ^ 2 + 178 * (k : ℝ) - 26) /
    ((k : ℝ) ^ 2 * (2 * (k : ℝ) - 1) * (3 * (k : ℝ) - 1) * (3 * (k : ℝ) - 2))

private noncomputable def R (k : ℕ) : ℝ :=
  -81 / (2 * (3 * (k : ℝ) - 2)) + 9 / (2 * (k : ℝ)) + 18 / (2 * (k : ℝ) - 1)

private lemma monom_le {k n : ℝ} (hk : 1 ≤ k) (hn : 0 ≤ n) (d a b : ℕ)
    (hab : a + b ≤ d + 1) (hb : b ≤ d) :
    k ^ a * n ^ b ≤ k * (k + n) ^ d := by
  set s : ℝ := k + n
  have hs1 : 1 ≤ s := by linarith
  have hk0 : 0 ≤ k := by linarith
  cases a with
  | zero =>
    simp only [pow_zero, one_mul]
    have h1 : n ^ b ≤ s ^ b := pow_le_pow_left₀ hn (by linarith) b
    have h2 : s ^ b ≤ s ^ d := pow_le_pow_right₀ hs1 hb
    have h3 : s ^ d ≤ k * s ^ d := le_mul_of_one_le_left (pow_nonneg (by linarith) d) hk
    linarith only [h1, h2, h3]
  | succ a =>
    have hab' : a + b ≤ d := by omega
    have h1 : k ^ a ≤ s ^ a := pow_le_pow_left₀ hk0 (by linarith) a
    have h2 : n ^ b ≤ s ^ b := pow_le_pow_left₀ hn (by linarith) b
    have h3 : k ^ a * n ^ b ≤ s ^ (a + b) := by
      rw [pow_add]
      exact mul_le_mul h1 h2 (pow_nonneg hn b) (pow_nonneg (by linarith) a)
    have h4 : s ^ (a + b) ≤ s ^ d := pow_le_pow_right₀ hs1 hab'
    rw [pow_succ']
    have h5 : k * (k ^ a * n ^ b) ≤ k * s ^ d :=
      mul_le_mul_of_nonneg_left (h3.trans h4) hk0
    linarith only [h5]

private lemma aA_bound (n k : ℕ) (hk : 1 ≤ k) : |aA n k| ≤ 200 := by
  unfold aA
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) ≤ n := by positivity
  set x : ℝ := (k : ℝ)
  set y : ℝ := (n : ℝ)
  set s : ℝ := x + y
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hden_pos : 0 < x ^ 2 * s ^ 2 * (2 * x + 1) * (3 * x + y + 1) := by positivity
  have hnum_nonneg : 0 ≤ 46 * x ^ 4 + 46 * x ^ 3 * y + 35 * x ^ 3
      + 18 * x ^ 2 * y ^ 2 + 27 * x ^ 2 * y + 7 * x ^ 2
      + 2 * x * y ^ 3 + 9 * x * y ^ 2 + 4 * x * y + y ^ 3 + y ^ 2 := by positivity
  rw [abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le), div_le_iff₀ hden_pos]
  have hden_ge : x * s ^ 3 ≤ x ^ 2 * s ^ 2 * (2 * x + 1) * (3 * x + y + 1) := by
    have h1 : x ≤ x ^ 2 * (2 * x + 1) := by nlinarith only [hk1]
    have h2 : s ≤ 3 * x + y + 1 := by linarith
    have h3 : s ^ 3 ≤ s ^ 2 * (3 * x + y + 1) := by
      have : s ^ 3 = s ^ 2 * s := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg s)
    calc x * s ^ 3
        ≤ (x ^ 2 * (2 * x + 1)) * (s ^ 2 * (3 * x + y + 1)) :=
          mul_le_mul h1 h3 (pow_nonneg hs0 3) (by positivity)
      _ = x ^ 2 * s ^ 2 * (2 * x + 1) * (3 * x + y + 1) := by ring
  have hm := fun a b hab hb => monom_le hk1 hn0 3 a b hab hb











  have hxs : 0 ≤ x * s ^ 3 := mul_nonneg hx0 (pow_nonneg hs0 3)
  linarith only [hm 4 0 (by omega) (by omega), hm 3 1 (by omega) (by omega), hm 3 0 (by omega) (by omega), hm 2 2 (by omega) (by omega), hm 2 1 (by omega) (by omega), hm 2 0 (by omega) (by omega), hm 1 3 (by omega) (by omega), hm 1 2 (by omega) (by omega), hm 1 1 (by omega) (by omega), hm 0 3 (by omega) (by omega), hm 0 2 (by omega) (by omega), hden_ge, hxs]

private lemma bA_bound (n k : ℕ) (hk : 1 ≤ k) : |bA n k| ≤ 6 := by
  unfold bA
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hden : 0 < (k : ℝ) * ((k : ℝ) + n) ^ 2 := by positivity
  rw [abs_of_nonneg (div_nonneg (by positivity) hden.le), div_le_iff₀ hden]
  have hs1 : 1 ≤ (k : ℝ) + n := by linarith
  have hs2 : (k : ℝ) + n ≤ ((k : ℝ) + n) ^ 2 := by nlinarith only [hs1]
  nlinarith only [hk1, hn0, hs1, hs2]

private lemma aB_bound (n k : ℕ) (hk : 1 ≤ k) : |aB n k| ≤ 10000 := by
  unfold aB
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) ≤ n := by positivity
  set x : ℝ := (k : ℝ)
  set y : ℝ := (n : ℝ)
  set s : ℝ := x + y
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hx0 : 0 ≤ x := by linarith
  have h2x1 : x ≤ 2 * x - 1 := by linarith
  have h30 : s ≤ 3 * x + y := by linarith
  have h31 : s ≤ 3 * x + y - 1 := by linarith
  have h32 : s ≤ 3 * x + y - 2 := by linarith
  have h2x1_pos : 0 < 2 * x - 1 := by linarith
  have h30_pos : 0 < 3 * x + y := by linarith
  have h31_pos : 0 < 3 * x + y - 1 := by linarith
  have h32_pos : 0 < 3 * x + y - 2 := by linarith
  have hden_pos : 0 < x ^ 2 * s ^ 2 * (2 * x - 1) * (3 * x + y) * (3 * x + y - 1) * (3 * x + y - 2) := by
    positivity
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have hden_ge : x * s ^ 5 ≤ x ^ 2 * s ^ 2 * (2 * x - 1) * (3 * x + y) * (3 * x + y - 1) * (3 * x + y - 2) := by
    have hA : x ≤ x ^ 2 * (2 * x - 1) := by nlinarith only [hk1, h2x1]
    have hB1 : s ^ 2 ≤ (3 * x + y) * (3 * x + y - 1) := by
      rw [sq]; exact mul_le_mul h30 h31 hs0 h30_pos.le
    have hB : s ^ 3 ≤ (3 * x + y) * (3 * x + y - 1) * (3 * x + y - 2) := by
      have hmul := mul_le_mul hB1 h32 hs0 (mul_nonneg h30_pos.le h31_pos.le)
      linarith only [hmul, show s ^ 2 * s = s ^ 3 by ring]
    have hC : s ^ 5 ≤ s ^ 2 * ((3 * x + y) * (3 * x + y - 1) * (3 * x + y - 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hB (sq_nonneg s)
      linarith only [hmul, show s ^ 2 * s ^ 3 = s ^ 5 by ring]
    calc x * s ^ 5
        ≤ (x ^ 2 * (2 * x - 1)) * (s ^ 2 * ((3 * x + y) * (3 * x + y - 1) * (3 * x + y - 2))) :=
          mul_le_mul hA hC (pow_nonneg hs0 5) (mul_nonneg (sq_nonneg x) h2x1_pos.le)
      _ = x ^ 2 * s ^ 2 * (2 * x - 1) * (3 * x + y) * (3 * x + y - 1) * (3 * x + y - 2) := by ring
  have hm := fun a b hab hb => monom_le hk1 hn0 5 a b hab hb





















  have hpos_part : 0 ≤ 207 * x ^ 6 + 345 * x ^ 5 * y + 242 * x ^ 4 * y ^ 2 + 178 * x ^ 4
      + 86 * x ^ 3 * y ^ 3 + 249 * x ^ 3 * y + 15 * x ^ 2 * y ^ 4 + 143 * x ^ 2 * y ^ 2
      + x * y ^ 5 + 35 * x * y ^ 3 + 3 * y ^ 4 := by positivity
  have hneg_part : 0 ≤ 360 * x ^ 5 + 567 * x ^ 4 * y + 374 * x ^ 3 * y ^ 2 + 26 * x ^ 3
      + 120 * x ^ 2 * y ^ 3 + 30 * x ^ 2 * y + 18 * x * y ^ 4 + 14 * x * y ^ 2
      + y ^ 5 + 2 * y ^ 3 := by positivity
  have hxs : 0 ≤ x * s ^ 5 := mul_nonneg hx0 (pow_nonneg hs0 5)
  have hpos_ub : 207 * x ^ 6 + 345 * x ^ 5 * y + 242 * x ^ 4 * y ^ 2 + 178 * x ^ 4
      + 86 * x ^ 3 * y ^ 3 + 249 * x ^ 3 * y + 15 * x ^ 2 * y ^ 4 + 143 * x ^ 2 * y ^ 2
      + x * y ^ 5 + 35 * x * y ^ 3 + 3 * y ^ 4 ≤ 2000 * (x * s ^ 5) := by
    linarith only [hm 6 0 (by omega) (by omega), hm 5 1 (by omega) (by omega), hm 4 2 (by omega) (by omega), hm 4 0 (by omega) (by omega), hm 3 3 (by omega) (by omega), hm 3 1 (by omega) (by omega), hm 2 4 (by omega) (by omega), hm 2 2 (by omega) (by omega), hm 1 5 (by omega) (by omega), hm 1 3 (by omega) (by omega), hm 0 4 (by omega) (by omega), hxs]
  have hneg_ub : 360 * x ^ 5 + 567 * x ^ 4 * y + 374 * x ^ 3 * y ^ 2 + 26 * x ^ 3
      + 120 * x ^ 2 * y ^ 3 + 30 * x ^ 2 * y + 18 * x * y ^ 4 + 14 * x * y ^ 2
      + y ^ 5 + 2 * y ^ 3 ≤ 2000 * (x * s ^ 5) := by
    linarith only [hm 5 0 (by omega) (by omega), hm 4 1 (by omega) (by omega), hm 3 2 (by omega) (by omega), hm 3 0 (by omega) (by omega), hm 2 3 (by omega) (by omega), hm 2 1 (by omega) (by omega), hm 1 4 (by omega) (by omega), hm 1 2 (by omega) (by omega), hm 0 5 (by omega) (by omega), hm 0 3 (by omega) (by omega), hxs]
  have hpB_eq : pB n k = (207 * x ^ 6 + 345 * x ^ 5 * y + 242 * x ^ 4 * y ^ 2 + 178 * x ^ 4
      + 86 * x ^ 3 * y ^ 3 + 249 * x ^ 3 * y + 15 * x ^ 2 * y ^ 4 + 143 * x ^ 2 * y ^ 2
      + x * y ^ 5 + 35 * x * y ^ 3 + 3 * y ^ 4)
    - (360 * x ^ 5 + 567 * x ^ 4 * y + 374 * x ^ 3 * y ^ 2 + 26 * x ^ 3
      + 120 * x ^ 2 * y ^ 3 + 30 * x ^ 2 * y + 18 * x * y ^ 4 + 14 * x * y ^ 2
      + y ^ 5 + 2 * y ^ 3) := by unfold pB; ring
  rw [hpB_eq, abs_le]
  constructor <;> linarith only [hpos_part, hneg_part, hpos_ub, hneg_ub, hden_ge, hxs]

private lemma bB_bound (n k : ℕ) (hk : 1 ≤ k) : |bB n k| ≤ 54 := by
  unfold bB
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have h2k1 : 0 < 2 * (k : ℝ) - 1 := by linarith
  have h3kn0 : 0 < 3 * (k : ℝ) + n := by linarith
  have h3kn1 : 0 < 3 * (k : ℝ) + n - 1 := by linarith
  have h3kn2 : 0 < 3 * (k : ℝ) + n - 2 := by linarith
  have hden : 0 < (k : ℝ) * ((k : ℝ) + n) ^ 2 * (2 * (k : ℝ) - 1) * (3 * (k : ℝ) + n - 2) := by
    positivity
  have hnum_nonneg : 0 ≤ 6 * ((k : ℝ) - 1) * (3 * (k : ℝ) + n) * (3 * (k : ℝ) + n - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) h3kn0.le) h3kn1.le
  rw [abs_of_nonneg (div_nonneg hnum_nonneg hden.le), div_le_iff₀ hden]
  have h1 : (k : ℝ) - 1 ≤ 2 * (k : ℝ) - 1 := by linarith
  have h2 : 3 * (k : ℝ) + n ≤ 3 * ((k : ℝ) + n) := by linarith
  have h3 : 3 * (k : ℝ) + n - 1 ≤ 3 * ((k : ℝ) + n) := by linarith
  have h4 : (1 : ℝ) ≤ 3 * (k : ℝ) + n - 2 := by linarith
  have h23 : (3 * (k : ℝ) + n) * (3 * (k : ℝ) + n - 1) ≤ 9 * ((k : ℝ) + n) ^ 2 := by
    have hmul := mul_le_mul h2 h3 h3kn1.le (by linarith)
    linarith only [hmul, show (3 * ((k : ℝ) + n)) * (3 * ((k : ℝ) + n)) = 9 * ((k : ℝ) + n) ^ 2 by ring]
  have h123 : ((k : ℝ) - 1) * ((3 * (k : ℝ) + n) * (3 * (k : ℝ) + n - 1))
      ≤ (2 * (k : ℝ) - 1) * (9 * ((k : ℝ) + n) ^ 2) :=
    mul_le_mul h1 h23 (mul_nonneg h3kn0.le h3kn1.le) h2k1.le
  have h4k : (1 : ℝ) ≤ (k : ℝ) * (3 * (k : ℝ) + n - 2) := by nlinarith only [hk1, h4]
  have hprod_nonneg : 0 ≤ (2 * (k : ℝ) - 1) * (9 * ((k : ℝ) + n) ^ 2) :=
    mul_nonneg h2k1.le (by positivity)
  have hfinal := le_mul_of_one_le_right hprod_nonneg h4k
  linarith only [h123, hfinal]

private lemma R_bound (k : ℕ) (hk : 1 ≤ k) : |R k| ≤ 108 := by
  unfold R
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : |-81 / (2 * (3 * (k : ℝ) - 2))| ≤ 81 := by
    have hd : (1 : ℝ) ≤ 2 * (3 * (k : ℝ) - 2) := by linarith
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 81), abs_of_pos (by linarith)]
    exact div_le_self (by norm_num) hd
  have h2 : |9 / (2 * (k : ℝ))| ≤ 9 := by
    have hd : (1 : ℝ) ≤ 2 * (k : ℝ) := by linarith
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9), abs_of_pos (by linarith)]
    exact div_le_self (by norm_num) hd
  have h3 : |18 / (2 * (k : ℝ) - 1)| ≤ 18 := by
    have hd : (1 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 18), abs_of_pos (by linarith)]
    exact div_le_self (by norm_num) hd
  calc |-81 / (2 * (3 * (k : ℝ) - 2)) + 9 / (2 * (k : ℝ)) + 18 / (2 * (k : ℝ) - 1)|
      ≤ |-81 / (2 * (3 * (k : ℝ) - 2)) + 9 / (2 * (k : ℝ))| + |18 / (2 * (k : ℝ) - 1)| :=
        abs_add_le _ _
    _ ≤ |-81 / (2 * (3 * (k : ℝ) - 2))| + |9 / (2 * (k : ℝ))| + |18 / (2 * (k : ℝ) - 1)| := by
        linarith [abs_add_le (-81 / (2 * (3 * (k : ℝ) - 2))) (9 / (2 * (k : ℝ)))]
    _ ≤ 108 := by linarith

private lemma wz_A (n k : ℕ) (hk : 1 ≤ k) :
    H (n + 1) k * aA (n + 1) k - H n k * aA n k =
      H n (k + 1) * bA n (k + 1) - H n k * bA n k := by
  rw [H_step_n, H_step_k]
  suffices (((n : ℝ) + k + 1) / ((n : ℝ) + 3 * k + 1)) * aA (n + 1) k - aA n k =
      (((n : ℝ) + k + 1) * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) /
        (((n : ℝ) + 3 * k + 1) * ((n : ℝ) + 3 * k + 2) * ((n : ℝ) + 3 * k + 3))) * bA n (k + 1)
      - bA n k by
    linear_combination H n k * this
  unfold aA bA
  push_cast
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have h1 : (k : ℝ) ≠ 0 := by linarith
  have h2 : (k : ℝ) + 1 ≠ 0 := by linarith
  have h3 : (k : ℝ) + n ≠ 0 := by linarith
  have h4 : (k : ℝ) + ((n : ℝ) + 1) ≠ 0 := by linarith
  have h5 : (k : ℝ) + 1 + n ≠ 0 := by linarith
  have h6 : 2 * (k : ℝ) + 1 ≠ 0 := by linarith
  have h7 : 3 * (k : ℝ) + n + 1 ≠ 0 := by linarith
  have h8 : 3 * (k : ℝ) + ((n : ℝ) + 1) + 1 ≠ 0 := by linarith
  have h9 : (n : ℝ) + 3 * (k : ℝ) + 1 ≠ 0 := by linarith
  have h10 : (n : ℝ) + 3 * (k : ℝ) + 2 ≠ 0 := by linarith
  have h11 : (n : ℝ) + 3 * (k : ℝ) + 3 ≠ 0 := by linarith
  field_simp
  ring

private lemma wz_B (n k : ℕ) (hk : 1 ≤ k) :
    H (n + 1) k * aB (n + 1) k - H n k * aB n k =
      H n (k + 1) * bB n (k + 1) - H n k * bB n k := by
  rw [H_step_n, H_step_k]
  suffices (((n : ℝ) + k + 1) / ((n : ℝ) + 3 * k + 1)) * aB (n + 1) k - aB n k =
      (((n : ℝ) + k + 1) * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) /
        (((n : ℝ) + 3 * k + 1) * ((n : ℝ) + 3 * k + 2) * ((n : ℝ) + 3 * k + 3))) * bB n (k + 1)
      - bB n k by
    linear_combination H n k * this
  unfold aB bB
  have hkm : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  rcases hkm with ⟨m, rfl⟩
  set u : ℝ := (m : ℝ)
  set y : ℝ := (n : ℝ)
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg m
  have hy0 : (0 : ℝ) ≤ y := by positivity
  have hck : ((m + 1 : ℕ) : ℝ) = u + 1 := by simp [u]
  have hck1 : (((m + 1) + 1 : ℕ) : ℝ) = u + 2 := by simp [u]; ring
  have hcn1 : ((n + 1 : ℕ) : ℝ) = y + 1 := by simp [y]
  have hP1 : pB (n + 1) (m + 1) =
      207 * (u + 1) ^ 6 + 345 * (u + 1) ^ 5 * (y + 1) - 360 * (u + 1) ^ 5
      + 242 * (u + 1) ^ 4 * (y + 1) ^ 2 - 567 * (u + 1) ^ 4 * (y + 1) + 178 * (u + 1) ^ 4
      + 86 * (u + 1) ^ 3 * (y + 1) ^ 3 - 374 * (u + 1) ^ 3 * (y + 1) ^ 2
      + 249 * (u + 1) ^ 3 * (y + 1) - 26 * (u + 1) ^ 3
      + 15 * (u + 1) ^ 2 * (y + 1) ^ 4 - 120 * (u + 1) ^ 2 * (y + 1) ^ 3
      + 143 * (u + 1) ^ 2 * (y + 1) ^ 2 - 30 * (u + 1) ^ 2 * (y + 1)
      + (u + 1) * (y + 1) ^ 5 - 18 * (u + 1) * (y + 1) ^ 4
      + 35 * (u + 1) * (y + 1) ^ 3 - 14 * (u + 1) * (y + 1) ^ 2
      - (y + 1) ^ 5 + 3 * (y + 1) ^ 4 - 2 * (y + 1) ^ 3 := by
    unfold pB; rw [hck, hcn1]
  have hP0 : pB n (m + 1) =
      207 * (u + 1) ^ 6 + 345 * (u + 1) ^ 5 * y - 360 * (u + 1) ^ 5
      + 242 * (u + 1) ^ 4 * y ^ 2 - 567 * (u + 1) ^ 4 * y + 178 * (u + 1) ^ 4
      + 86 * (u + 1) ^ 3 * y ^ 3 - 374 * (u + 1) ^ 3 * y ^ 2
      + 249 * (u + 1) ^ 3 * y - 26 * (u + 1) ^ 3
      + 15 * (u + 1) ^ 2 * y ^ 4 - 120 * (u + 1) ^ 2 * y ^ 3
      + 143 * (u + 1) ^ 2 * y ^ 2 - 30 * (u + 1) ^ 2 * y
      + (u + 1) * y ^ 5 - 18 * (u + 1) * y ^ 4
      + 35 * (u + 1) * y ^ 3 - 14 * (u + 1) * y ^ 2
      - y ^ 5 + 3 * y ^ 4 - 2 * y ^ 3 := by
    unfold pB; rw [hck]
  set P1 : ℝ := pB (n + 1) (m + 1)
  set P0 : ℝ := pB n (m + 1)
  rw [hck, hck1, hcn1]
  have e1 : 2 * (u + 1) - 1 = 2 * u + 1 := by ring
  have e2 : 2 * (u + 2) - 1 = 2 * u + 3 := by ring
  have e3 : 3 * (u + 1) + (y + 1) - 1 = 3 * u + y + 3 := by ring
  have e4 : 3 * (u + 1) + (y + 1) - 2 = 3 * u + y + 2 := by ring
  have e5 : 3 * (u + 1) + y - 1 = 3 * u + y + 2 := by ring
  have e6 : 3 * (u + 1) + y - 2 = 3 * u + y + 1 := by ring
  have e7 : 3 * (u + 2) + y - 1 = 3 * u + y + 5 := by ring
  have e8 : 3 * (u + 2) + y - 2 = 3 * u + y + 4 := by ring
  have e9 : u + 2 - 1 = u + 1 := by ring
  have e10 : u + 1 - 1 = u := by ring
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  field_simp
  rw [hP1, hP0]
  ring

private lemma hasSum_GA1 :
    HasSum (fun n : ℕ => H n 1 * bA n 1) (2 / 3 * (Real.pi ^ 2 - 6)) := by
  have hterm : ∀ n : ℕ, H n 1 * bA n 1
      = 4 * (1 / ((n : ℝ) + 1) ^ 2) - 4 * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
    intro n
    rw [H_one]
    unfold bA
    have hn0 : (0 : ℝ) ≤ n := by positivity
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by linarith
    have h2 : (n : ℝ) + 2 ≠ 0 := by linarith
    have h3 : (n : ℝ) + 3 ≠ 0 := by linarith
    have h4 : (1 : ℝ) + n ≠ 0 := by linarith
    field_simp
    ring
  simp_rw [hterm]
  have hzeta : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have htele : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hsum : ∀ N : ℕ,
          ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) = 1 - 1 / ((N : ℝ) + 1) := by
        intro N
        have := Finset.sum_range_sub' (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) N
        simpa [add_assoc, one_add_one_eq_two] using this
      simp_rw [hsum]
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    · intro n
      have hn0 : (0 : ℝ) ≤ n := by positivity
      have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
  have hcomb := (hzeta.mul_left 4).sub (htele.mul_left 4)
  have hval : 4 * (Real.pi ^ 2 / 6) - 4 * 1 = 2 / 3 * (Real.pi ^ 2 - 6) := by ring
  rwa [← hval]

private lemma hasSum_r2 :
    HasSum (fun j : ℕ => r2 (j + 1) * H 0 (j + 1)) (2 / 3 * (Real.pi ^ 2 - 6)) := by
  have hmain := wz_hasSum (fun n k => H n k * aA n k) (fun n k => H n k * bA n k)
    200 6 (2 / 3 * (Real.pi ^ 2 - 6)) (by norm_num) wz_A
    (fun n j => by
      rw [abs_mul, abs_of_pos (H_pos n (j + 1))]
      have h1 := H_bound n j
      have h2 := aA_bound n (j + 1) (by omega)
      have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      linarith)
    (fun n j => by
      rw [abs_mul, abs_of_pos (H_pos n (j + 1))]
      have h1 := H_bound n j
      have h2 := bA_bound n (j + 1) (by omega)
      have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      linarith)
    hasSum_GA1
  refine hmain.congr_fun fun j => ?_
  have ha0 : aA 0 (j + 1) = r2 (j + 1) := by
    unfold aA r2
    set k : ℝ := ((j + 1 : ℕ) : ℝ)
    have hk : (1 : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast (by omega : 1 ≤ j + 1)
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 2 ≠ 0)]
    have h1 : k ≠ 0 := by linarith
    have h2 : 2 * k + 1 ≠ 0 := by linarith
    have h3 : 3 * k + 1 ≠ 0 := by linarith
    field_simp
  rw [ha0, mul_comm]

private lemma hasSum_v :
    HasSum (fun j : ℕ => v (j + 1) * H 0 (j + 1)) 0 := by
  have hGB1 : HasSum (fun n : ℕ => H n 1 * bB n 1) 0 := by
    have hz : (fun n : ℕ => H n 1 * bB n 1) = fun _ => 0 := by
      ext n; unfold bB; simp
    rw [hz]
    exact hasSum_zero
  have hmain := wz_hasSum (fun n k => H n k * aB n k) (fun n k => H n k * bB n k)
    10000 54 0 (by norm_num) wz_B
    (fun n j => by
      rw [abs_mul, abs_of_pos (H_pos n (j + 1))]
      have h1 := H_bound n j
      have h2 := aB_bound n (j + 1) (by omega)
      have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      linarith)
    (fun n j => by
      rw [abs_mul, abs_of_pos (H_pos n (j + 1))]
      have h1 := H_bound n j
      have h2 := bB_bound n (j + 1) (by omega)
      have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      linarith)
    hGB1
  refine hmain.congr_fun fun j => ?_
  have hb0 : aB 0 (j + 1) = v (j + 1) := by
    unfold aB pB v
    set k : ℝ := ((j + 1 : ℕ) : ℝ)
    have hk : (1 : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast (by omega : 1 ≤ j + 1)
    simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero,
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 5 ≠ 0)]
    have h1 : k ≠ 0 := by linarith
    have h2 : 2 * k - 1 ≠ 0 := by linarith
    have h3 : 3 * k - 1 ≠ 0 := by linarith
    have h4 : 3 * k - 2 ≠ 0 := by linarith
    field_simp
  rw [hb0, mul_comm]

private lemma hasSum_r3 :
    HasSum (fun j : ℕ => r3 (j + 1) * H 0 (j + 1)) 6 := by
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hRH_bd : ∀ j : ℕ, |R (j + 1) * H 0 (j + 1)| ≤ 36 * (1 / 2 : ℝ) ^ j := by
    intro j
    rw [abs_mul, abs_of_pos (H_pos 0 (j + 1))]
    have h1 := R_bound (j + 1) (by omega)
    have h2' : H 0 (j + 1) ≤ (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ j := by
      have h := H_bound 0 j
      have hc : (2 : ℝ) / ((((0 : ℕ) : ℝ) + 2) * (((0 : ℕ) : ℝ) + 3)) = 1 / 3 := by norm_num
      rwa [hc] at h
    have := mul_le_mul h1 h2' (H_pos 0 (j + 1)).le (by norm_num)
    linarith
  have hRH_sum : Summable (fun j : ℕ => R (j + 1) * H 0 (j + 1)) := by
    refine Summable.of_norm_bounded (hgeom.mul_left 36) fun j => ?_
    simpa [Real.norm_eq_abs] using hRH_bd j
  have hdiff_sum : Summable (fun j : ℕ => R (j + 2) * H 0 (j + 2) - R (j + 1) * H 0 (j + 1)) :=
    ((summable_nat_add_iff 1).mpr hRH_sum).sub hRH_sum
  have hRH_zero : Tendsto (fun N : ℕ => R (N + 1) * H 0 (N + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun N : ℕ => (36 : ℝ) * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 36
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hpow
    simpa [Real.norm_eq_abs] using hRH_bd N
  have hR1H1 : R 1 * H 0 1 = -6 := by
    rw [H_one]
    unfold R
    norm_num
  have htele : HasSum (fun j : ℕ => R (j + 2) * H 0 (j + 2) - R (j + 1) * H 0 (j + 1)) 6 := by
    have h1 := hdiff_sum.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => R (N + 1) * H 0 (N + 1) - R 1 * H 0 1) atTop (𝓝 6) := by
      have : Tendsto (fun N : ℕ => R (N + 1) * H 0 (N + 1) - (-6 : ℝ)) atTop (𝓝 (0 - (-6))) :=
        hRH_zero.sub tendsto_const_nhds
      simpa [hR1H1] using this
    have heq : ∀ N : ℕ,
        ∑ j ∈ Finset.range N, (R (j + 2) * H 0 (j + 2) - R (j + 1) * H 0 (j + 1))
          = R (N + 1) * H 0 (N + 1) - R 1 * H 0 1 := fun N => by
      simpa using Finset.sum_range_sub (fun j => R (j + 1) * H 0 (j + 1)) N
    have hval : ∑' j : ℕ, (R (j + 2) * H 0 (j + 2) - R (j + 1) * H 0 (j + 1)) = 6 :=
      tendsto_nhds_unique h1 (by simpa [heq] using h2)
    rw [← hval]
    exact hdiff_sum.hasSum
  have hcomb : HasSum (fun j : ℕ =>
      v (j + 1) * H 0 (j + 1) + (R (j + 2) * H 0 (j + 2) - R (j + 1) * H 0 (j + 1))) 6 := by
    simpa using hasSum_v.add htele
  refine hcomb.congr_fun fun j => ?_
  rw [show j + 2 = (j + 1) + 1 by omega, H_step_k 0 (j + 1)]
  have hrat : r3 (j + 1) = v (j + 1) +
      (((0 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + 1) * (2 * ((j + 1 : ℕ) : ℝ) + 1) * (2 * ((j + 1 : ℕ) : ℝ) + 2) /
        ((((0 : ℕ) : ℝ) + 3 * ((j + 1 : ℕ) : ℝ) + 1) * (((0 : ℕ) : ℝ) + 3 * ((j + 1 : ℕ) : ℝ) + 2) *
          (((0 : ℕ) : ℝ) + 3 * ((j + 1 : ℕ) : ℝ) + 3)) * R ((j + 1) + 1) - R (j + 1) := by
    unfold r3 v R
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    set m : ℝ := (j : ℝ)
    have hcast1 : ((j + 1 : ℕ) : ℝ) = m + 1 := by simp [m]
    have hcast2 : (((j + 1) + 1 : ℕ) : ℝ) = m + 2 := by simp [m]; ring
    rw [hcast1, hcast2]
    simp only [Nat.cast_zero, zero_add]
    have e1 : 3 * (m + 1) - 1 = 3 * m + 2 := by ring
    have e2 : 3 * (m + 1) - 2 = 3 * m + 1 := by ring
    have e3 : 2 * (m + 1) - 1 = 2 * m + 1 := by ring
    have e4 : 3 * (m + 2) - 2 = 3 * m + 4 := by ring
    have e5 : 2 * (m + 2) - 1 = 2 * m + 3 := by ring
    rw [e1, e2, e3, e4, e5]
    field_simp
    ring
  rw [hrat]
  ring

private lemma main_proof : HasSum (fun j : ℕ => OMA.S_mo_506777.term (j + 1)) (2 * Real.pi ^ 2 - 18) := by
  have hcomb : HasSum (fun j : ℕ =>
      3 * (r2 (j + 1) * H 0 (j + 1)) - r3 (j + 1) * H 0 (j + 1)) (2 * Real.pi ^ 2 - 18) := by
    have h := (hasSum_r2.mul_left 3).sub hasSum_r3
    have hval : 3 * (2 / 3 * (Real.pi ^ 2 - 6)) - 6 = 2 * Real.pi ^ 2 - 18 := by ring
    rwa [← hval]
  refine hcomb.congr_fun fun j => ?_
  unfold OMA.S_mo_506777.term r2 r3
  rw [H_zero]
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  set m : ℝ := (j : ℝ)
  have hcast1 : ((j + 1 : ℕ) : ℝ) = m + 1 := by simp [m]
  rw [hcast1]
  have hcho : (0 : ℝ) < ((3 * (j + 1)).choose (j + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show j + 1 ≤ 3 * (j + 1) by omega)
  have e1 : 3 * (m + 1) - 1 = 3 * m + 2 := by ring
  have e2 : 9 * (m + 1) ^ 2 - 1 = (3 * m + 2) * (3 * m + 4) := by ring
  rw [e1, e2]
  field_simp
  ring

end OMA_mo_506777

theorem OMA.solution : type_of% @OMA.S_mo_506777.main := OMA_mo_506777.main_proof
