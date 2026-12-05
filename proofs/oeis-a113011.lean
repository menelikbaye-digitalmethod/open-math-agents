import OMAStatements.S_oeis_a113011
import Mathlib

namespace OMA.P_oeis_a113011

open OMA.S_oeis_a113011 Filter Topology

/-- Unsigned `m`-th term of the shifted tail series `E n`:
`u(n, m) = (1/2)^(n + m) / (n + m)!`. -/
private noncomputable def tailTerm (n m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n + m) / ((n + m).factorial : ℝ)

/-- Alternating tail series `E n = ∑' m, (-1)^m * (1/2)^(n + m) / (n + m)!`. -/
private noncomputable def tailE (n : ℕ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m * tailTerm n m

private lemma tailTerm_nonneg (n m : ℕ) : 0 ≤ tailTerm n m := by
  unfold tailTerm
  positivity

private lemma summable_tailTerm (n : ℕ) : Summable (tailTerm n) := by
  have hexp : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (1 / 2)
  exact hexp.comp_injective (fun a b h => by omega)

private lemma summable_signed_tailTerm (n : ℕ) :
    Summable (fun m : ℕ => (-1 : ℝ) ^ m * tailTerm n m) := by
  refine Summable.of_norm ?_
  have hnorm : (fun m : ℕ => ‖(-1 : ℝ) ^ m * tailTerm n m‖) = tailTerm n := by
    ext m
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (tailTerm_nonneg n m)]
  rw [hnorm]
  exact summable_tailTerm n

private lemma tailTerm_dec (n m : ℕ) : tailTerm n (m + 1) ≤ tailTerm n m := by
  unfold tailTerm
  rw [show n + (m + 1) = (n + m) + 1 by omega, pow_succ, Nat.factorial_succ]
  have hnum : (1 / 2 : ℝ) ^ (n + m) * (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + m) := by
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + m) := by positivity
    linarith
  have hden : ((n + m).factorial : ℝ) ≤ (((n + m + 1 : ℕ) * (n + m).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left _ (by omega : 0 < n + m + 1)
  calc
    (1 / 2 : ℝ) ^ (n + m) * (1 / 2 : ℝ) / (((n + m + 1 : ℕ) * (n + m).factorial : ℕ) : ℝ)
      ≤ (1 / 2 : ℝ) ^ (n + m) / (((n + m + 1 : ℕ) * (n + m).factorial : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (1 / 2 : ℝ) ^ (n + m) / ((n + m).factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden

private lemma tailTerm_strict_zero (n : ℕ) : tailTerm n 1 < tailTerm n 0 := by
  unfold tailTerm
  rw [Nat.add_zero, pow_succ, Nat.factorial_succ]
  have hpos_num : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have hpos_fac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have hden : (n.factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by nlinarith
  push_cast
  calc
    (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) / (((n : ℝ) + 1) * (n.factorial : ℝ))
      ≤ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) / (n.factorial : ℝ) := by
        refine div_le_div_of_nonneg_left (by positivity) hpos_fac ?_
        push_cast at hden; exact hden
    _ < (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) := by
        refine div_lt_div_of_pos_right (by linarith) hpos_fac

private lemma tailE_pos (n : ℕ) : 0 < tailE n := by
  have hs := summable_signed_tailTerm n
  let f : ℕ → ℝ := fun m => (-1 : ℝ) ^ m * tailTerm n m
  have hev : Summable (fun j : ℕ => f (2 * j)) := hs.comp_injective (fun a b h => by omega)
  have hodd : Summable (fun j : ℕ => f (2 * j + 1)) := hs.comp_injective (fun a b h => by omega)
  have hpair : tailE n = ∑' j : ℕ, (tailTerm n (2 * j) - tailTerm n (2 * j + 1)) := by
    unfold tailE
    change ∑' m, f m = _
    rw [← tsum_even_add_odd hev hodd, ← hev.tsum_add hodd]
    refine tsum_congr (fun j => ?_)
    dsimp only [f]
    have h1 : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [h1, h2]; ring
  have hp_summ : Summable (fun j : ℕ => tailTerm n (2 * j) - tailTerm n (2 * j + 1)) :=
    ((summable_tailTerm n).comp_injective (fun a b h => by omega)).sub
      ((summable_tailTerm n).comp_injective (fun a b h => by omega))
  rw [hpair, hp_summ.tsum_eq_zero_add]
  have htail : 0 ≤ ∑' j : ℕ, (tailTerm n (2 * (j + 1)) - tailTerm n (2 * (j + 1) + 1)) :=
    tsum_nonneg (fun j => sub_nonneg.mpr (tailTerm_dec n (2 * (j + 1))))
  have hfirst : 0 < tailTerm n 0 - tailTerm n 1 := sub_pos.mpr (tailTerm_strict_zero n)
  simp only [mul_zero, zero_add]
  linarith

private lemma tailE_zero : tailE 0 = Real.exp (-1 / 2) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  unfold tailE tailTerm
  refine tsum_congr (fun m => ?_)
  simp only [Nat.zero_add]
  rw [show (-1 / 2 : ℝ) = (-1 : ℝ) * (1 / 2 : ℝ) by ring, mul_pow, mul_div_assoc]

private lemma tailE_add_succ (n : ℕ) :
    tailE n + tailE (n + 1) = (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) := by
  have hs := summable_signed_tailTerm n
  have hsplit : tailE n = tailTerm n 0 - tailE (n + 1) := by
    unfold tailE
    rw [hs.tsum_eq_zero_add]
    have h0 : (-1 : ℝ) ^ 0 * tailTerm n 0 = tailTerm n 0 := by simp
    rw [h0, sub_eq_add_neg, ← tsum_neg]
    congr 1
    refine tsum_congr (fun m => ?_)
    have hidx : n + (m + 1) = (n + 1) + m := by omega
    unfold tailTerm
    rw [hidx, pow_succ]
    ring
  have hu0 : tailTerm n 0 = (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) := by
    unfold tailTerm; simp
  linarith

private lemma tailE_rec (n : ℕ) :
    tailE n = ((2 * n + 1 : ℕ) : ℝ) * tailE (n + 1) + (2 * (n + 1 : ℕ) : ℝ) * tailE (n + 2) := by
  have h1 := tailE_add_succ n
  have h2 := tailE_add_succ (n + 1)
  have hrel : (2 * ((n + 1 : ℕ) : ℝ)) * ((1 / 2 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) =
      (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) := by
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
  rw [← h1, ← h2] at hrel
  push_cast at hrel ⊢
  linarith

private lemma tailE_ratio_zero :
    tailE 0 / tailE 1 = 1 / (Real.sqrt (Real.exp 1) - 1) := by
  have h01 := tailE_add_succ 0
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h01
  have hE0 : tailE 0 = Real.exp (-1 / 2) := tailE_zero
  have hE1 : tailE 1 = 1 - Real.exp (-1 / 2) := by linarith
  have hsqrt : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (le_of_lt (Real.exp_pos 1)) (le_of_lt (Real.exp_pos (1 / 2))),
      ← Real.exp_nat_mul]
    norm_num
  have hmul : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hne1 : 1 - Real.exp (-1 / 2) ≠ 0 := by linarith [tailE_pos 1]
  have hne2 : Real.exp (1 / 2) - 1 ≠ 0 := by
    have : (1 : ℝ) < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  rw [hE0, hE1, hsqrt, div_eq_div_iff hne1 hne2]
  linarith [hmul]

/-- Remainder sequence `R' k = (2*(k+1) / (2*k+1)) * E (k+2) / E (k+1)`. -/
private noncomputable def remR (k : ℕ) : ℝ :=
  (2 * ((k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * (tailE (k + 2) / tailE (k + 1))

private lemma remR_pos (k : ℕ) : 0 < remR k := by
  unfold remR
  exact mul_pos (div_pos (by positivity) (by positivity))
    (div_pos (tailE_pos (k + 2)) (tailE_pos (k + 1)))

private lemma remR_le_one (k : ℕ) : remR k ≤ 1 := by
  have hrec := tailE_rec (k + 1)
  have hpos1 : 0 < tailE (k + 1) := tailE_pos (k + 1)
  have hpos2 : 0 < tailE (k + 2) := tailE_pos (k + 2)
  have hpos3 : 0 < tailE (k + 3) := tailE_pos (k + 3)
  have hle : ((2 * (k + 1) + 1 : ℕ) : ℝ) * tailE (k + 2) ≤ tailE (k + 1) := by
    have : 0 ≤ (2 * ((k + 1 + 1 : ℕ) : ℝ)) * tailE (k + 3) := by positivity
    linarith
  have hrat : tailE (k + 2) / tailE (k + 1) ≤ 1 / ((2 * k + 3 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hpos1 (by positivity)]
    push_cast at hle ⊢
    linarith
  unfold remR
  calc
    (2 * ((k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * (tailE (k + 2) / tailE (k + 1))
      ≤ (2 * ((k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * (1 / ((2 * k + 3 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hrat (by positivity)
    _ ≤ 1 := by
        rw [div_mul_div_comm, mul_one, div_le_one (by positivity)]
        push_cast
        nlinarith

private lemma remR_step (k : ℕ) :
    remR k = cfNum (k + 1) / (1 + remR (k + 1)) := by
  have hrec := tailE_rec (k + 1)
  have hE1 : tailE (k + 1) ≠ 0 := (tailE_pos (k + 1)).ne'
  have hE2 : tailE (k + 2) ≠ 0 := (tailE_pos (k + 2)).ne'
  have hne1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne3 : ((2 * k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hden_pos : 0 < 1 + remR (k + 1) := by linarith [remR_pos (k + 1)]
  have hden_cf : 4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 =
      ((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ) := by push_cast; ring
  unfold remR cfNum
  rw [hden_cf]
  have h1 : 1 + 2 * ((k + 2 : ℕ) : ℝ) / ((2 * (k + 1) + 1 : ℕ) : ℝ) * (tailE (k + 3) / tailE (k + 2)) =
      tailE (k + 1) / (((2 * k + 3 : ℕ) : ℝ) * tailE (k + 2)) := by
    have h23 : ((2 * (k + 1) + 1 : ℕ) : ℝ) = ((2 * k + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [h23]
    field_simp
    push_cast at hrec ⊢
    linarith
  rw [h1]
  field_simp

private lemma cfFold_remR (m d : ℕ) : cfFold (m + 1) d (remR (m + d)) = remR m := by
  induction d generalizing m with
  | zero => simp [cfFold]
  | succ d ih =>
    simp only [cfFold]
    have hidx : m + 1 + d = m + (d + 1) := by omega
    rw [← hidx, ih (m + 1)]
    exact (remR_step m).symm

private lemma one_add_remR_zero : 1 + remR 0 = 1 / (Real.sqrt (Real.exp 1) - 1) := by
  rw [← tailE_ratio_zero]
  have hrec := tailE_rec 0
  have hE1 : tailE 1 ≠ 0 := (tailE_pos 1).ne'
  unfold remR
  field_simp
  push_cast at hrec ⊢
  linarith

/-- Convergent numerator `cfP` and denominator `cfQ`:
`cfP 0 = 1, cfP 1 = 1, cfP (n + 2) = cfP (n + 1) + cfNum (n + 1) * cfP n`,
`cfQ 0 = 0, cfQ 1 = 1, cfQ (n + 2) = cfQ (n + 1) + cfNum (n + 1) * cfQ n`. -/
private noncomputable def cfP : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => cfP (n + 1) + cfNum (n + 1) * cfP n

private noncomputable def cfQ : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => cfQ (n + 1) + cfNum (n + 1) * cfQ n

private lemma cfNum_pos (n : ℕ) (hn : 1 ≤ n) : 0 < cfNum n := by
  unfold cfNum
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 4 * (n : ℝ) ^ 2 - 1 := by nlinarith
  exact div_pos (by linarith) hden

private lemma cfNum_le (n : ℕ) (hn : 1 ≤ n) : cfNum n ≤ 2 / 3 := by
  unfold cfNum
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 4 * (n : ℝ) ^ 2 - 1 := by nlinarith
  rw [div_le_div_iff₀ hden (by norm_num)]
  nlinarith

private lemma cfQ_nonneg (n : ℕ) : 0 ≤ cfQ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [cfQ]
    | 1 => simp [cfQ]
    | k + 2 =>
      simp only [cfQ]
      have h1 := ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      have ha := le_of_lt (cfNum_pos (k + 1) (by omega))
      nlinarith

private lemma cfQ_ge_one (n : ℕ) : 1 ≤ cfQ (n + 1) := by
  induction n with
  | zero => simp [cfQ]
  | succ k ih =>
    simp only [cfQ]
    have hq := cfQ_nonneg k
    have ha := le_of_lt (cfNum_pos (k + 1) (by omega))
    nlinarith

private lemma cfFold_snoc (m d : ℕ) (x : ℝ) :
    cfFold m (d + 1) x = cfFold m d (cfNum (m + d) / (1 + x)) := by
  induction d generalizing m with
  | zero => simp [cfFold]
  | succ d ih =>
    change cfNum m / (1 + cfFold (m + 1) (d + 1) x) =
      cfNum m / (1 + cfFold (m + 1) d (cfNum (m + (d + 1)) / (1 + x)))
    rw [ih (m + 1), show m + 1 + d = m + (d + 1) by omega]

private lemma one_add_cfFold_eq (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    1 + cfFold 1 N x = (cfP (N + 1) + x * cfP N) / (cfQ (N + 1) + x * cfQ N) := by
  induction N generalizing x with
  | zero =>
    simp [cfFold, cfP, cfQ]
  | succ k ih =>
    rw [cfFold_snoc 1 k x]
    have h1x : 0 < 1 + x := by linarith
    have ha : 0 < cfNum (1 + k) := cfNum_pos (1 + k) (by omega)
    have hx' : 0 ≤ cfNum (1 + k) / (1 + x) := div_nonneg (le_of_lt ha) (le_of_lt h1x)
    rw [ih (cfNum (1 + k) / (1 + x)) hx']
    have hidx : 1 + k = k + 1 := by omega
    rw [hidx]
    have hq1 : 1 ≤ cfQ (k + 1) := cfQ_ge_one k
    have hqk : 0 ≤ cfQ k := cfQ_nonneg k
    have hden1 : 0 < cfQ (k + 1) + cfNum (k + 1) / (1 + x) * cfQ k := by
      have : 0 ≤ cfNum (k + 1) / (1 + x) * cfQ k :=
        mul_nonneg (div_nonneg (le_of_lt (cfNum_pos (k + 1) (by omega))) (le_of_lt h1x)) hqk
      linarith
    have hden2 : 0 < cfQ (k + 2) + x * cfQ (k + 1) := by
      have : 1 ≤ cfQ (k + 2) := cfQ_ge_one (k + 1)
      nlinarith
    simp only [cfP, cfQ]
    field_simp [h1x.ne', hden1.ne', hden2.ne']
    ring

private lemma cf_det_abs (N : ℕ) :
    |cfP (N + 1) * cfQ N - cfQ (N + 1) * cfP N| ≤ (2 / 3 : ℝ) ^ N := by
  induction N with
  | zero =>
    simp [cfP, cfQ]
  | succ k ih =>
    have hstep : cfP (k + 2) * cfQ (k + 1) - cfQ (k + 2) * cfP (k + 1) =
        -(cfNum (k + 1) * (cfP (k + 1) * cfQ k - cfQ (k + 1) * cfP k)) := by
      simp only [cfP, cfQ]; ring
    rw [hstep, abs_neg, abs_mul, abs_of_pos (cfNum_pos (k + 1) (by omega)), pow_succ']
    have ha : cfNum (k + 1) ≤ 2 / 3 := cfNum_le (k + 1) (by omega)
    exact mul_le_mul ha ih (abs_nonneg _) (by norm_num)

lemma solve_a113011 :
    Tendsto cfConv atTop (nhds (1 / (Real.sqrt (Real.exp 1) - 1))) := by
  have hbound : ∀ N : ℕ, |cfConv N - 1 / (Real.sqrt (Real.exp 1) - 1)| ≤ (2 / 3 : ℝ) ^ N := by
    intro N
    have hL : cfConv N = cfP (N + 1) / cfQ (N + 1) := by
      unfold cfConv
      rw [one_add_cfFold_eq N 0 le_rfl]
      simp
    have hR : 1 / (Real.sqrt (Real.exp 1) - 1) =
        (cfP (N + 1) + remR N * cfP N) / (cfQ (N + 1) + remR N * cfQ N) := by
      rw [← one_add_remR_zero, ← cfFold_remR 0 N]
      simpa only [Nat.zero_add] using one_add_cfFold_eq N (remR N) (le_of_lt (remR_pos N))
    have hq1 : 1 ≤ cfQ (N + 1) := cfQ_ge_one N
    have hq0 : 0 ≤ cfQ N := cfQ_nonneg N
    have hRp : 0 < remR N := remR_pos N
    have hR1 : remR N ≤ 1 := remR_le_one N
    have hden : 1 ≤ cfQ (N + 1) + remR N * cfQ N := by nlinarith
    have hdiff : cfConv N - 1 / (Real.sqrt (Real.exp 1) - 1) =
        remR N * (cfP (N + 1) * cfQ N - cfQ (N + 1) * cfP N) /
          (cfQ (N + 1) * (cfQ (N + 1) + remR N * cfQ N)) := by
      rw [hL, hR]
      field_simp [show cfQ (N + 1) ≠ 0 by linarith, show cfQ (N + 1) + remR N * cfQ N ≠ 0 by linarith]
      ring
    have hprod_pos : 0 < cfQ (N + 1) * (cfQ (N + 1) + remR N * cfQ N) := by nlinarith
    rw [hdiff, abs_div, abs_mul, abs_of_pos hRp, abs_of_pos hprod_pos]
    have hprod_ge : 1 ≤ cfQ (N + 1) * (cfQ (N + 1) + remR N * cfQ N) := by nlinarith
    calc
      remR N * |cfP (N + 1) * cfQ N - cfQ (N + 1) * cfP N| /
          (cfQ (N + 1) * (cfQ (N + 1) + remR N * cfQ N))
        ≤ remR N * |cfP (N + 1) * cfQ N - cfQ (N + 1) * cfP N| / 1 :=
          div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hRp) (abs_nonneg _)) zero_lt_one hprod_ge
      _ = remR N * |cfP (N + 1) * cfQ N - cfQ (N + 1) * cfP N| := div_one _
      _ ≤ 1 * (2 / 3 : ℝ) ^ N := mul_le_mul hR1 (cf_det_abs N) (abs_nonneg _) zero_le_one
      _ = (2 / 3 : ℝ) ^ N := one_mul _
  have h0 : Tendsto (fun N : ℕ => (2 / 3 : ℝ) ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at h0 ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := h0 ε hε
  refine ⟨M, fun N hN => ?_⟩
  have hMN := hM N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hMN
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hbound N) hMN

end OMA.P_oeis_a113011

theorem OMA.solution : type_of% @OMA.S_oeis_a113011.main :=
  OMA.P_oeis_a113011.solve_a113011
