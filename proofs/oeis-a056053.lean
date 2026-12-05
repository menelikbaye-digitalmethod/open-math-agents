import OMAStatements.S_oeis_a056053
import Mathlib

-- Disproof of OEIS A056053 (Hasler's conjectured closed form for odd harmonic thresholds).
-- Credit: @MattGaiser
-- Minimal counterexample: n = 17, where M = 81897532160125 satisfies
-- oddHarmonic (M - 1) > 17 (so a 17 <= 2 * (M - 1) + 1 = 163795064320249),
-- whereas floor(exp(34 - gamma) / 4 + 1 / 8) >= M (giving >= 163795064320251).

open Filter Topology
open scoped BigOperators

namespace OMA.P_oeis_a056053

private noncomputable def emLow (x : ℝ) : ℝ := 1 / (48 * x ^ 2) - 7 / (1920 * x ^ 4)
private noncomputable def emHigh (x : ℝ) : ℝ := emLow x + 31 / (16128 * x ^ 6)
private noncomputable def oddPrefix (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, 1 / (2 * (j : ℝ) + 1)
private noncomputable def oddRem (n : ℕ) : ℝ := oddPrefix n - Real.log (4 * (n : ℝ)) / 2

private theorem emLow_step (z : ℝ) (hz : 0 ≤ z) :
    emLow (z + 1) - emLow (z + 2) ≤ (1 / (2 * z + 3)) ^ 3 / 3 + (1 / (2 * z + 3)) ^ 5 / 5 := by
  have hp : 0 < z + 1 := by positivity
  have hq : 0 < z + 2 := by positivity
  have hr : 0 < 2 * z + 3 := by positivity
  have heq :
      (1 / (2 * z + 3)) ^ 3 / 3 + (1 / (2 * z + 3)) ^ 5 / 5 - (emLow (z + 1) - emLow (z + 2)) =
      (640 * z ^ 6 + 5760 * z ^ 5 + 21584 * z ^ 4 + 43104 * z ^ 3 + 48370 * z ^ 2 + 28902 * z + 7179) /
        (1920 * (z + 1) ^ 4 * (z + 2) ^ 4 * (2 * z + 3) ^ 5) := by
    unfold emLow
    field_simp [ne_of_gt hp, ne_of_gt hq, ne_of_gt hr]
    ring
  have h : 0 ≤ (640 * z ^ 6 + 5760 * z ^ 5 + 21584 * z ^ 4 + 43104 * z ^ 3 + 48370 * z ^ 2 + 28902 * z + 7179) /
      (1920 * (z + 1) ^ 4 * (z + 2) ^ 4 * (2 * z + 3) ^ 5) := by positivity
  exact sub_nonneg.mp (heq ▸ h)

private theorem emHigh_step (z : ℝ) (hz : 0 ≤ z) :
    let t := 1 / (2 * z + 3)
    t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (1 - t ^ 2) ≤ emHigh (z + 1) - emHigh (z + 2) := by
  intro t
  have hp : 0 < z + 1 := by positivity
  have hq : 0 < z + 2 := by positivity
  have hr : 0 < 2 * z + 3 := by positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hlt : t < 1 := by
    dsimp [t]
    apply (div_lt_iff₀ hr).2
    linarith
  have hsq : 0 < 1 - t ^ 2 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr hlt.le)]
  have htail : t ^ 9 / (1 - t ^ 2) = 1 / (4 * (z + 1) * (z + 2) * (2 * z + 3) ^ 7) := by
    apply (div_eq_div_iff hsq.ne' (ne_of_gt (by positivity : 0 < 4 * (z + 1) * (z + 2) * (2 * z + 3) ^ 7))).2
    dsimp [t]
    field_simp [ne_of_gt hr]
    ring
  have heq : emHigh (z + 1) - emHigh (z + 2) - (t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (1 - t ^ 2)) =
      (152768 * z ^ 10 + 2291520 * z ^ 9 + 15483888 * z ^ 8 + 62064576 * z ^ 7 + 163417284 * z ^ 6 +
        295296516 * z ^ 5 + 370797663 * z ^ 4 + 319404510 * z ^ 3 + 180588915 * z ^ 2 + 60502248 * z + 9119007) /
      (80640 * (z + 1) ^ 6 * (z + 2) ^ 6 * (2 * z + 3) ^ 7) := by
    rw [htail]
    unfold emHigh emLow
    dsimp [t]
    field_simp [ne_of_gt hp, ne_of_gt hq, ne_of_gt hr]
    ring
  rw [← sub_nonneg, heq]
  positivity

private theorem harmonic_even_split (n : ℕ) :
    (harmonic (2 * n) : ℝ) = oddPrefix n + (harmonic n : ℝ) / 2 := by
  induction n with
  | zero => norm_num [harmonic, oddPrefix]
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, harmonic_succ, harmonic_succ, harmonic_succ]
    simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ, Nat.cast_mul, Rat.cast_mul]
    rw [ih, show oddPrefix (n + 1) = oddPrefix n + 1 / (2 * (n : ℝ) + 1) by
      simp [oddPrefix, Finset.sum_range_succ]]
    field_simp
    ring

private theorem oddRem_tendsto :
    Tendsto oddRem atTop (𝓝 (Real.eulerMascheroniConstant / 2)) := by
  have hmul : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have h := (Real.tendsto_harmonic_sub_log.comp hmul).sub
    (Real.tendsto_harmonic_sub_log.div_const 2)
  convert h.congr' ?_ using 1
  · ring
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by positivity
    dsimp [oddRem, Function.comp_def]
    rw [harmonic_even_split, Nat.cast_mul, Nat.cast_ofNat,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn'.ne',
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hn'.ne',
      show Real.log (4 : ℝ) = 2 * Real.log 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]
    ring

private theorem oddRem_step (k : ℕ) (hk : 1 ≤ k) :
    emLow (k : ℝ) - emLow ((k : ℝ) + 1) ≤ oddRem k - oddRem (k + 1) ∧
      oddRem k - oddRem (k + 1) ≤ emHigh (k : ℝ) - emHigh ((k : ℝ) + 1) := by
  have hk' : 0 < (k : ℝ) := by positivity
  let t : ℝ := 1 / (2 * (k : ℝ) + 1)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t < 1 := by
    dsimp [t]
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have hratio : (1 + t) / (1 - t) = ((k : ℝ) + 1) / (k : ℝ) := by
    have hnon : (1 - t) ≠ 0 := by linarith
    apply (div_eq_div_iff hnon hk'.ne').2
    dsimp [t]
    field_simp [ne_of_gt (by positivity : 0 < (2 : ℝ) * (k : ℝ) + 1)]
    ring
  have hdiff : oddRem k - oddRem (k + 1) = 1 / 2 * Real.log ((1 + t) / (1 - t)) - t := by
    rw [hratio, Real.log_div (by positivity) hk'.ne']
    unfold oddRem oddPrefix
    rw [Finset.sum_range_succ, Nat.cast_succ,
      Real.log_mul (show (4 : ℝ) ≠ 0 by norm_num) hk'.ne',
      Real.log_mul (show (4 : ℝ) ≠ 0 by norm_num) (by positivity)]
    dsimp [t]
    ring
  have hlogL := Real.sum_range_le_log_div ht ht' 3
  have hlogU := Real.log_div_le_sum_range_add ht ht' 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hlogL hlogU
  norm_num at hlogL hlogU
  let z : ℝ := (k : ℝ) - 1
  have hz : 0 ≤ z := by
    dsimp [z]
    exact sub_nonneg.mpr (by exact_mod_cast hk)
  have ha : z + 1 = (k : ℝ) := by dsimp [z]; ring
  have hb : z + 2 = (k : ℝ) + 1 := by dsimp [z]; ring
  have hc : 2 * z + 3 = 2 * (k : ℝ) + 1 := by dsimp [z]; ring
  have hL := emLow_step z hz
  have hU := emHigh_step z hz
  rw [ha, hb, hc] at hL hU
  change _ ≤ t ^ 3 / 3 + t ^ 5 / 5 at hL
  change t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (1 - t ^ 2) ≤ _ at hU
  rw [hdiff]
  exact ⟨by linarith, by linarith⟩

private theorem inv_pow_tendsto (p : ℕ) (hp : p ≠ 0) (c : ℝ) :
    Tendsto (fun n : ℕ => c / (n : ℝ) ^ p) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [div_eq_mul_inv, inv_pow, zero_pow hp] using (h.pow p).const_mul c

private theorem oddRem_bounds (k : ℕ) (hk : 1 ≤ k) :
    oddRem k - emHigh (k : ℝ) ≤ Real.eulerMascheroniConstant / 2 ∧
      Real.eulerMascheroniConstant / 2 ≤ oddRem k - emLow (k : ℝ) := by
  have hl : Tendsto (fun n : ℕ => emLow (n : ℝ)) atTop (𝓝 0) := by
    have ha := inv_pow_tendsto 2 (by decide) (1 / 48)
    have hb := inv_pow_tendsto 4 (by decide) (7 / 1920)
    convert ha.sub hb using 1
    · funext n; simp only [emLow, div_div]
    · simp
  have hu : Tendsto (fun n : ℕ => emHigh (n : ℝ)) atTop (𝓝 0) := by
    have hc := inv_pow_tendsto 6 (by decide) (31 / 16128)
    convert hl.add hc using 1
    · funext n; simp only [emHigh, div_div]
    · simp
  have hLower : Tendsto (fun n => oddRem n - emHigh (n : ℝ)) atTop
      (𝓝 (Real.eulerMascheroniConstant / 2)) := by simpa using oddRem_tendsto.sub hu
  have hUpper : Tendsto (fun n => oddRem n - emLow (n : ℝ)) atTop
      (𝓝 (Real.eulerMascheroniConstant / 2)) := by simpa using oddRem_tendsto.sub hl
  constructor
  · apply ge_of_tendsto hLower
    filter_upwards [eventually_ge_atTop k] with j hj
    refine Nat.le_induction (le_refl _) (fun n hn ih => ih.trans ?_) j hj
    have hs := (oddRem_step n (hk.trans hn)).2
    rw [Nat.cast_succ]
    linarith
  · apply le_of_tendsto hUpper
    filter_upwards [eventually_ge_atTop k] with j hj
    refine Nat.le_induction (le_refl _) (fun n hn ih => le_trans ?_ ih) j hj
    have hs := (oddRem_step n (hk.trans hn)).1
    rw [Nat.cast_succ]
    linarith

private theorem emLow_nonneg (x : ℝ) (hx : 1 ≤ x) : 0 ≤ emLow x := by
  have hp : 0 < x := by linarith
  have hi : emLow x = (40 * x ^ 2 - 7) / (1920 * x ^ 4) := by
    unfold emLow
    field_simp [hp.ne']
    ring
  rw [hi]
  apply div_nonneg _ (by positivity)
  nlinarith [sq_nonneg (x - 1)]

private def oddPrefixQ (k : ℕ) : ℚ := ∑ j ∈ Finset.range k, 1 / (2 * (j : ℚ) + 1)

private theorem oddPrefixQ_cast (k : ℕ) : (oddPrefixQ k : ℝ) = oddPrefix k := by
  unfold oddPrefixQ oddPrefix
  push_cast
  rfl

private def logLo (r : ℚ) (n : ℕ) : ℚ :=
  let t := (r - 1) / (r + 1)
  2 * ∑ i ∈ Finset.range n, t ^ (2 * i + 1) / (2 * (i : ℚ) + 1)

private def logHi (r : ℚ) (n : ℕ) : ℚ :=
  let t := (r - 1) / (r + 1)
  logLo r n + 2 * t ^ (2 * n + 1) / (1 - t ^ 2)

private theorem log_bracket (r : ℚ) (hr : 1 ≤ r) (n : ℕ) :
    (logLo r n : ℝ) ≤ Real.log (r : ℝ) ∧ Real.log (r : ℝ) ≤ (logHi r n : ℝ) := by
  have hR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  let t : ℝ := ((r : ℝ) - 1) / ((r : ℝ) + 1)
  have hd : 0 < (r : ℝ) + 1 := by linarith
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hR) hd.le
  have hlt : t < 1 := by
    dsimp [t]
    apply (div_lt_iff₀ hd).2
    linarith
  have hRat : (1 + t) / (1 - t) = (r : ℝ) := by
    have hz : 1 - t ≠ 0 := by linarith
    apply (div_eq_iff hz).2
    dsimp [t]
    field_simp [hd.ne']
    ring
  have hL := Real.sum_range_le_log_div ht hlt n
  have hU := Real.log_div_le_sum_range_add ht hlt n
  rw [hRat] at hL hU
  constructor
  · unfold logLo
    push_cast
    change 2 * (∑ i ∈ Finset.range n, t ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) ≤ _
    linarith
  · unfold logHi logLo
    push_cast
    change _ ≤ 2 * (∑ i ∈ Finset.range n, t ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) + 2 * t ^ (2 * n + 1) / (1 - t ^ 2)
    rw [mul_div_assoc 2 (t ^ (2 * n + 1)) (1 - t ^ 2)]
    linarith

private def M : ℕ := 81897532160125
private def q1 : ℚ := 81897532160125 / 70368744177664
private def q2 : ℚ := 655180257280999 / 562949953421312

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert_lo :
    (34 : ℚ) < 2 * oddPrefixQ 256 - 2 * (7215525789851 / 22698142121947299840) +
      38 * logLo 2 18 + logLo q1 8 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert_hi :
    2 * oddPrefixQ 256 - 2 * (873811 / 2748779069440) + 38 * logHi 2 18 +
      logHi q2 8 < (34 : ℚ) := by
  decide +kernel

private theorem cutoff_log_bounds :
    34 < Real.eulerMascheroniConstant + Real.log (4 * (M : ℝ)) ∧
    Real.eulerMascheroniConstant + Real.log (4 * (M : ℝ) - 1 / 2) < 34 := by
  have hq1 : 1 ≤ q1 := by norm_num [q1]
  have hq2 : 1 ≤ q2 := by norm_num [q2]
  have hne1 : (q1 : ℝ) ≠ 0 := by exact_mod_cast (show q1 ≠ 0 by norm_num [q1])
  have hne2 : (q2 : ℝ) ≠ 0 := by exact_mod_cast (show q2 ≠ 0 by norm_num [q2])
  have hlog256 : Real.log (4 * (256 : ℝ)) = 10 * Real.log 2 := by
    rw [show (4 : ℝ) * 256 = 2 ^ 10 by norm_num, Real.log_pow]
    norm_num
  have hlog1 : Real.log (4 * (M : ℝ)) = 48 * Real.log 2 + Real.log (q1 : ℝ) := by
    rw [show 4 * (M : ℝ) = (2 : ℝ) ^ 48 * (q1 : ℝ) by norm_num [M, q1],
      Real.log_mul (by positivity) hne1, Real.log_pow]
    norm_num
  have hlog2 : Real.log (4 * (M : ℝ) - 1 / 2) = 48 * Real.log 2 + Real.log (q2 : ℝ) := by
    rw [show 4 * (M : ℝ) - 1 / 2 = (2 : ℝ) ^ 48 * (q2 : ℝ) by norm_num [M, q2],
      Real.log_mul (by positivity) hne2, Real.log_pow]
    norm_num
  have hcorr := oddRem_bounds 256 (by decide)
  have hlow : emLow (256 : ℝ) = ((873811 / 2748779069440 : ℚ) : ℝ) := by norm_num [emLow]
  have hupp : emHigh (256 : ℝ) = ((7215525789851 / 22698142121947299840 : ℚ) : ℝ) := by norm_num [emHigh, emLow]
  simp only [oddRem, Nat.cast_ofNat, hlog256, hlow, hupp, ← oddPrefixQ_cast] at hcorr
  have h2 := log_bracket 2 (by norm_num) 18
  have hL := (log_bracket q1 hq1 8).1
  have hU := (log_bracket q2 hq2 8).2
  have hNumL : (34 : ℝ) < 2 * (oddPrefixQ 256 : ℝ) -
        2 * ((7215525789851 / 22698142121947299840 : ℚ) : ℝ) +
        38 * (logLo 2 18 : ℝ) + (logLo q1 8 : ℝ) := by exact_mod_cast cert_lo
  have hNumU : 2 * (oddPrefixQ 256 : ℝ) - 2 * ((873811 / 2748779069440 : ℚ) : ℝ) +
      38 * (logHi 2 18 : ℝ) + (logHi q2 8 : ℝ) < (34 : ℝ) := by exact_mod_cast cert_hi
  constructor
  · rw [hlog1]
    push_cast at h2
    linarith [hcorr.1, h2.1]
  · rw [hlog2]
    push_cast at h2
    linarith [hcorr.2, h2.2]

end OMA.P_oeis_a056053

open OMA.P_oeis_a056053 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a056053.main) := by
  intro h
  have hM : 1 ≤ M := by decide
  have hCorr := (oddRem_bounds M hM).2
  have hNonneg := emLow_nonneg (M : ℝ) (by norm_num [M])
  have hOdd : (17 : ℝ) < oddPrefix M := by
    dsimp [oddRem] at hCorr
    linarith [cutoff_log_bounds.1]
  have hOddEq : OMA.S_oeis_a056053.oddHarmonic (M - 1) = oddPrefix M := by
    unfold OMA.S_oeis_a056053.oddHarmonic oddPrefix
    rw [show M - 1 + 1 = M by norm_num [M]]
  have hInf : sInf {m : ℕ | ((17 : ℕ) : ℝ) < OMA.S_oeis_a056053.oddHarmonic m} ≤ M - 1 := by
    apply Nat.sInf_le
    change ((17 : ℕ) : ℝ) < OMA.S_oeis_a056053.oddHarmonic (M - 1)
    rw [Nat.cast_ofNat, hOddEq]
    exact hOdd
  have ha17 : OMA.S_oeis_a056053.a 17 ≤ 2 * (M - 1) + 1 := by
    unfold OMA.S_oeis_a056053.a
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hInf) 1
  have hPos : 0 < 4 * (M : ℝ) - 1 / 2 := by norm_num [M]
  have hExp : 4 * (M : ℝ) - 1 / 2 < Real.exp (34 - Real.eulerMascheroniConstant) := by
    calc
      _ = Real.exp (Real.log (4 * (M : ℝ) - 1 / 2)) := (Real.exp_log hPos).symm
      _ < _ := Real.exp_lt_exp.mpr (by linarith [cutoff_log_bounds.2])
  have hFloor : M ≤ ⌊Real.exp (34 - Real.eulerMascheroniConstant) / 4 + 1 / 8⌋₊ :=
    Nat.le_floor (by linarith)
  have hEq := h 17
  rw [show 2 * ((17 : ℕ) : ℝ) = 34 by norm_num] at hEq
  have hGe : 2 * M + 1 ≤ OMA.S_oeis_a056053.a 17 := by
    rw [hEq]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hFloor) 1
  have hCon : 2 * M + 1 ≤ 2 * (M - 1) + 1 := le_trans hGe ha17
  norm_num [M] at hCon
