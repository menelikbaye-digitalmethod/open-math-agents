import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1
import Mathlib

/-!
# A power saving at every scale from one witness scale per dyadic density level

`R1.H2` asks, for every `k ≥ 4`, for the bound `r_k(N) ≤ N / (log N) ^ (1 + ε)` at every large `N`.

The extremal density `r_k(N) / N` is almost decreasing (`H1`): if `M ≤ N` then
`r_k(N) / N ≤ 2 r_k(M) / M`, because `r_k` is monotone and subadditive. It is stated in the
natural numbers, without division, and holds for every `k`; the assumption `M ≤ N` cannot be
dropped (`k = 3`, `N = 1`, `M = 20`). So a density level reached at one scale persists, up to
the factor `2`, at every larger scale.

It is therefore enough to find, for each large `i`, a single scale `N` at which the density is
at most `2 ^ (-i)` and which is not too large, namely `(log N) ^ c ≤ 2 ^ i` for a fixed `c > 1`
(`H2`). In the usual language this is the bound `N_k(δ) ≤ exp (δ ^ (-1 / c))` for the Szemerédi
numbers at the densities `δ = 2 ^ (-i)`. The scale `N = 1` never qualifies for `i ≥ 1`, since
`r_k(1) = 1`.

Interpolation: given a large `N'`, choose `i` with `2 ^ i ≤ (log N') ^ c < 2 ^ (i + 1)` and the
witness `N` of level `i`. Then `log N ≤ log N'`, so `N ≤ N'`, and `H1` gives
`r_k(N') ≤ 2 N' / 2 ^ i < 4 N' / (log N') ^ c ≤ N' / (log N') ^ (1 + ε)` with `ε = (c - 1) / 2`,
as soon as `(log N') ^ ε ≥ 4`.

`H2` is not stronger than the target: `R1.H2` with exponent `1 + ε` gives it for every
`1 < c < 1 + ε`, with `N = ⌊exp (2 ^ (i / c))⌋`. It is the open part.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14

open Erdos142 Filter Real

/-- The extremal density is almost decreasing: `r_k(N) / N ≤ 2 r_k(M) / M` for `M ≤ N`. -/
def H1 : Prop :=
  ∀ k M N : ℕ, M ≤ N → r k N * M ≤ 2 * (r k M * N)

/-- For each large `i` some scale `N` with `(log N) ^ c ≤ 2 ^ i` has density at most `2 ^ (-i)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ c : ℝ, 1 < c ∧ ∀ᶠ i : ℕ in atTop,
    ∃ N : ℕ, 0 < N ∧ log (N : ℝ) ^ c ≤ (2 : ℝ) ^ i ∧ 2 ^ i * r k N ≤ N

/-- Interpolation from the witness scale `N` of level `i` to a scale `N'` whose logarithm lies
in the dyadic window `2 ^ i ≤ (log N') ^ c < 2 ^ (i + 1)`. -/
lemma saving_of_witness {k : ℕ} {c : ℝ} (hc : 1 < c) (hDens : H1) {i N N' : ℕ}
    (hN : 0 < N) (hlogN : log (N : ℝ) ^ c ≤ (2 : ℝ) ^ i) (hrN : 2 ^ i * r k N ≤ N)
    (hN' : 0 < N') (hx1 : 1 ≤ log (N' : ℝ)) (hx4 : 4 ≤ log (N' : ℝ) ^ ((c - 1) / 2))
    (hlow : (2 : ℝ) ^ i ≤ log (N' : ℝ) ^ c) (hupp : log (N' : ℝ) ^ c < (2 : ℝ) ^ (i + 1)) :
    (r k N' : ℝ) ≤ (N' : ℝ) / log (N' : ℝ) ^ (1 + (c - 1) / 2) := by
  have hxpos : 0 < log (N' : ℝ) := by linarith
  have hNN' : N ≤ N' := by
    have h1 : log (N : ℝ) ≤ log (N' : ℝ) :=
      (Real.rpow_le_rpow_iff (Real.log_natCast_nonneg N) hxpos.le (by linarith)).mp
        (hlogN.trans hlow)
    have h2 : (N : ℝ) ≤ (N' : ℝ) :=
      (Real.log_le_log_iff (by exact_mod_cast hN) (by exact_mod_cast hN')).mp h1
    exact_mod_cast h2
  have hnat : r k N' * 2 ^ i ≤ 2 * N' := by
    apply Nat.le_of_mul_le_mul_right _ hN
    calc r k N' * 2 ^ i * N = 2 ^ i * (r k N' * N) := by ring
      _ ≤ 2 ^ i * (2 * (r k N * N')) := Nat.mul_le_mul_left _ (hDens k N N' hNN')
      _ = 2 * N' * (2 ^ i * r k N) := by ring
      _ ≤ 2 * N' * N := Nat.mul_le_mul_left _ hrN
  have hreal : (r k N' : ℝ) * (2 : ℝ) ^ i ≤ 2 * (N' : ℝ) := by exact_mod_cast hnat
  have hP : 0 < log (N' : ℝ) ^ (1 + (c - 1) / 2) := Real.rpow_pos_of_pos hxpos _
  have hsplit : log (N' : ℝ) ^ c =
      log (N' : ℝ) ^ (1 + (c - 1) / 2) * log (N' : ℝ) ^ ((c - 1) / 2) := by
    rw [← Real.rpow_add hxpos]
    congr 1
    ring
  have h4P : 4 * log (N' : ℝ) ^ (1 + (c - 1) / 2) ≤ 2 * (2 : ℝ) ^ i := by
    have hmul := mul_le_mul_of_nonneg_left hx4 hP.le
    rw [pow_succ] at hupp
    linarith
  have hr0 : (0 : ℝ) ≤ (r k N' : ℝ) := Nat.cast_nonneg _
  rw [le_div_iff₀ hP]
  nlinarith [mul_le_mul_of_nonneg_left h4P hr0]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1.H2 := by
  intro hDens hWit k hk
  obtain ⟨c, hc, hev⟩ := hWit k hk
  obtain ⟨i0, hi0⟩ := eventually_atTop.mp hev
  have hLog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hPowε : Tendsto (fun N : ℕ ↦ log (N : ℝ) ^ ((c - 1) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < (c - 1) / 2)).comp hLog
  have hPowc : Tendsto (fun N : ℕ ↦ log (N : ℝ) ^ c) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < c)).comp hLog
  refine ⟨(c - 1) / 2, by linarith, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hLog.eventually_ge_atTop 1,
    hPowε.eventually_ge_atTop 4, hPowc.eventually_ge_atTop ((2 : ℝ) ^ i0)]
    with N' hN' hx1 hx4 hxi0
  obtain ⟨i, hlow, hupp⟩ :=
    exists_nat_pow_near (Real.one_le_rpow hx1 (by linarith : 0 ≤ c)) (one_lt_two (α := ℝ))
  have hi : i0 ≤ i := by
    have hlt : i0 < i + 1 :=
      (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).mp (hxi0.trans_lt hupp)
    omega
  obtain ⟨N, hN, hlogN, hrN⟩ := hi0 i hi
  exact saving_of_witness hc hDens hN hlogN hrN hN' hx1 hx4 hlow hupp

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14
