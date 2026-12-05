import OMAStatements.S_mo_344265
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.R_mo_344265_R1

open Filter OMA.S_mo_344265

/-!
# Reduction of `mo-344265` (Rationality of `a / b` in Rational-`z` Ramanujan-Type `1/π` Series)

We prove an **exact equivalence reduction** (`main ↔ H1 ∧ H2`) of Jesús Guillera's question
(MO 344265), building on `@kenja-b`'s analysis in desk note `#481566`:
1. **Elementary Pochhammer Lower Bound (`pochhammer_ratio_ge`):**
   Using only the algebraic identity `(n + 1/s)(n + 1 - 1/s) = n(n + 1) + (s - 1)/s^2 > n(n + 1)`
   (zero Stirling asymptotics), proves that for all `s ∈ {2, 3, 4, 6}` and `n ≥ 1`, the real
   hypergeometric coefficient `c_s(n)` is positive and satisfies `5 / (72 * n^2) ≤ c_s(n)`.
2. **Unconditional Elimination of `|z| > 1` (`abs_z_le_one_of_tendsto`):**
   If `1 < |(z : ℝ)|`, then `‖summand s a b z n‖ → ∞`, contradicting convergence (`summand → 0`).
3. **Unconditional Elimination of `z = 1` (`z_ne_one_of_tendsto`):**
   At `z = 1`, multiplying the partial sums by `b⁻¹` and taking real parts yields a tail bounded
   below by `(5 / 144) * ∑ 1 / n`, which diverges by Oresme's dyadic block bound (`harmonic_unbounded`).
4. **Equivalence of `z = 0` with Lindemann's Theorem (`main → H1` and `H1 → z ≠ 0`):**
   At `z = 0`, the series equals `a`, so convergence to `1 / π` forces `a = 1 / π`, which is
   ruled out by Lindemann's 1882 theorem `Transcendental ℚ (Real.pi : ℂ)` (`H1`); conversely,
   taking `s = 2, z = 0, a = (Real.pi : ℂ)⁻¹, b = Complex.I` shows that `OMA.S_mo_344265.main`
   implies `Transcendental ℚ (Real.pi : ℂ)`.
5. **Exact Equivalence (`reduction_mp`, `main`):**
   Proves `main ↔ H1 ∧ H2`, separating Lindemann's 1882 theorem (`H1`) from the exact open
   convergent nonzero rational core (`H2`: `-1 ≤ z < 1`, `z ≠ 0`).
-/

/-- Evaluating `ascPochhammer ℂ n` at a real cast equals the cast of `ascPochhammer ℝ n`. -/
lemma ascPochhammer_eval_ofReal (n : ℕ) (r : ℝ) :
    (ascPochhammer ℂ n).eval (r : ℂ) = (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) := by
  have hmap : (ascPochhammer ℝ n).map (algebraMap ℝ ℂ) = ascPochhammer ℂ n :=
    ascPochhammer_map (algebraMap ℝ ℂ) n
  rw [← hmap, Polynomial.eval_map]
  exact (Polynomial.hom_eval₂ (ascPochhammer ℝ n) (RingHom.id ℝ) (algebraMap ℝ ℂ) r).symm

/-- Recurrence for `ascPochhammer ℝ (n + 1)` evaluated at `r`. -/
lemma ascPochhammer_succ_eval_real (n : ℕ) (r : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval r = (ascPochhammer ℝ n).eval r * (r + (n : ℝ)) := by
  rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_natCast]

/-- Positivity of `(ascPochhammer ℝ n).eval r` for `0 < r`. -/
lemma ascPochhammer_eval_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval_real]
    have h2 : 0 < r + (n : ℝ) := by positivity
    exact mul_pos ih h2

/-- Elementary lower bound on the hypergeometric coefficient:
for `s ∈ {2, 3, 4, 6}` and `n ≥ 1`, `5 / (72 * n^2) ≤ c_s(n)`. -/
lemma pochhammer_ratio_ge {s : ℕ} (hs : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 6) {n : ℕ} (hn : 1 ≤ n) :
    (5 : ℝ) / (72 * (n : ℝ) ^ 2) ≤
      (ascPochhammer ℝ n).eval (1 / 2) *
        (ascPochhammer ℝ n).eval (1 / (s : ℝ)) *
        (ascPochhammer ℝ n).eval (1 - 1 / (s : ℝ)) /
        ((ascPochhammer ℝ n).eval 1) ^ 3 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by rcases hs with rfl | rfl | rfl | rfl <;> norm_num
  have hs_ge2 : (2 : ℝ) ≤ (s : ℝ) := by rcases hs with rfl | rfl | rfl | rfl <;> norm_num
  have hs_le6 : (s : ℝ) ≤ 6 := by rcases hs with rfl | rfl | rfl | rfl <;> norm_num
  have h1s_pos : 0 < (1 : ℝ) / (s : ℝ) := div_pos zero_lt_one hs_pos
  have h1ms_pos : 0 < (1 : ℝ) - 1 / (s : ℝ) := by
    have : (1 : ℝ) / (s : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hs_pos (by norm_num)]
      linarith
    linarith
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simp only [zero_add, Nat.cast_one, one_pow, mul_one, ascPochhammer_one, Polynomial.eval_X, div_one]
      rcases hs with rfl | rfl | rfl | rfl <;> norm_num
    · have hk1 : 1 ≤ k := by omega
      have hih := ih hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkp1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      have hden_k : 0 < ((ascPochhammer ℝ k).eval 1) ^ 3 :=
        pow_pos (ascPochhammer_eval_pos zero_lt_one k) 3
      have hrec :
          (ascPochhammer ℝ (k + 1)).eval (1 / 2) *
            (ascPochhammer ℝ (k + 1)).eval (1 / (s : ℝ)) *
            (ascPochhammer ℝ (k + 1)).eval (1 - 1 / (s : ℝ)) /
            ((ascPochhammer ℝ (k + 1)).eval 1) ^ 3 =
          ((ascPochhammer ℝ k).eval (1 / 2) *
            (ascPochhammer ℝ k).eval (1 / (s : ℝ)) *
            (ascPochhammer ℝ k).eval (1 - 1 / (s : ℝ)) /
            ((ascPochhammer ℝ k).eval 1) ^ 3) *
          (((1 / 2 + (k : ℝ)) * (1 / (s : ℝ) + (k : ℝ)) * (1 - 1 / (s : ℝ) + (k : ℝ))) /
            (1 + (k : ℝ)) ^ 3) := by
        simp only [ascPochhammer_succ_eval_real]
        have hne1 : (ascPochhammer ℝ k).eval 1 ≠ 0 := ne_of_gt (ascPochhammer_eval_pos zero_lt_one k)
        have hne2 : (1 + (k : ℝ)) ≠ 0 := by linarith
        field_simp
      rw [hrec]
      have hstep : ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 ≤
          ((1 / 2 + (k : ℝ)) * (1 / (s : ℝ) + (k : ℝ)) * (1 - 1 / (s : ℝ) + (k : ℝ))) /
            (1 + (k : ℝ)) ^ 3 := by
        have hnum_ge : (k : ℝ) ^ 2 * (1 + (k : ℝ)) ≤
            (1 / 2 + (k : ℝ)) * (1 / (s : ℝ) + (k : ℝ)) * (1 - 1 / (s : ℝ) + (k : ℝ)) := by
          have hpair : (k : ℝ) * (1 + (k : ℝ)) ≤
              (1 / (s : ℝ) + (k : ℝ)) * (1 - 1 / (s : ℝ) + (k : ℝ)) := by
            have hprod : 0 ≤ (1 / (s : ℝ)) * (1 - 1 / (s : ℝ)) := mul_nonneg (le_of_lt h1s_pos) (le_of_lt h1ms_pos)
            have hexp : (1 / (s : ℝ) + (k : ℝ)) * (1 - 1 / (s : ℝ) + (k : ℝ)) =
                (k : ℝ) * (1 + (k : ℝ)) + (1 / (s : ℝ)) * (1 - 1 / (s : ℝ)) := by ring
            linarith
          have hhalf : (k : ℝ) ≤ 1 / 2 + (k : ℝ) := by linarith
          have hpair_pos : 0 ≤ (k : ℝ) * (1 + (k : ℝ)) := by positivity
          have hmul := mul_le_mul hhalf hpair hpair_pos (by linarith)
          linarith
        have hpow_pos : 0 < (1 + (k : ℝ)) ^ 3 := by positivity
        rw [div_pow, div_le_div_iff₀ (by positivity) hpow_pos]
        have heq1 : ((k : ℝ) + 1) ^ 2 = (1 + (k : ℝ)) ^ 2 := by ring
        rw [heq1]
        have hmul := mul_le_mul_of_nonneg_right hnum_ge (by positivity : 0 ≤ (1 + (k : ℝ)) ^ 2)
        linarith
      have hcoef_pos : 0 ≤ (5 : ℝ) / (72 * (k : ℝ) ^ 2) := by positivity
      have hstep_pos : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 := by positivity
      have hprod := mul_le_mul hih hstep hstep_pos (le_trans hcoef_pos hih)
      have heq : (5 : ℝ) / (72 * (k : ℝ) ^ 2) * ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 =
          (5 : ℝ) / (72 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
        push_cast
        have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        have hkp1_ne : (k : ℝ) + 1 ≠ 0 := ne_of_gt hkp1_pos
        field_simp
      linarith

/-- Expressing `summand s a b z n` as a real Pochhammer factor times `(b * n + a) * z^n`. -/
lemma summand_eq_real_mul (s : ℕ) (a b : ℂ) (z : ℚ) (n : ℕ) :
    summand s a b z n =
      ((((ascPochhammer ℝ n).eval (1 / 2) *
          (ascPochhammer ℝ n).eval (1 / (s : ℝ)) *
          (ascPochhammer ℝ n).eval (1 - 1 / (s : ℝ)) /
          ((ascPochhammer ℝ n).eval 1) ^ 3 : ℝ) : ℂ)) *
        (b * (n : ℂ) + a) * (z : ℂ) ^ n := by
  dsimp only [summand]
  have h1 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  have h2 : ((1 / (s : ℝ) : ℝ) : ℂ) = (1 / (s : ℂ)) := by push_cast; rfl
  have h3 : ((1 - 1 / (s : ℝ) : ℝ) : ℂ) = (1 - 1 / (s : ℂ)) := by push_cast; rfl
  have h4 : ((1 : ℝ) : ℂ) = (1 : ℂ) := by push_cast; rfl
  rw [← h1, ← h3, ← h2, ← h4,
    ascPochhammer_eval_ofReal, ascPochhammer_eval_ofReal,
    ascPochhammer_eval_ofReal, ascPochhammer_eval_ofReal]
  push_cast
  rfl

/-- If a series `∑_{n < N} f n` converges, its terms `f n` tend to `0`. -/
lemma tendsto_zero_of_tendsto_sum {f : ℕ → ℂ} {L : ℂ}
    (h : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n) atTop (nhds L)) :
    Tendsto f atTop (nhds 0) := by
  have hsucc : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), f n) atTop (nhds L) :=
    h.comp (tendsto_add_atTop_nat 1)
  have hsub := hsucc.sub h
  simp only [sub_self] at hsub
  refine hsub.congr fun N => ?_
  rw [Finset.sum_range_succ, add_sub_cancel_left]

/-- Unconditional elimination of `|z| > 1`: convergence of `∑ summand s a b z n` forces `|z| ≤ 1`. -/
lemma abs_z_le_one_of_tendsto {s : ℕ} {a b : ℂ} {z : ℚ} {L : ℂ}
    (hs : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 6) (hb : b ≠ 0)
    (hconv : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, summand s a b z n) atTop (nhds L)) :
    |(z : ℝ)| ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have h0 : Tendsto (fun n : ℕ => summand s a b z n) atTop (nhds 0) :=
    tendsto_zero_of_tendsto_sum hconv
  have hnorm0 : Tendsto (fun n : ℕ => ‖summand s a b z n‖) atTop (nhds 0) := by
    simpa using h0.norm
  have hδ_pos : 0 < |(z : ℝ)| - 1 := by linarith
  have hinv_lt : |(z : ℝ)|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
  have hbn_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  -- For `n ≥ 3`, `|(z : ℝ)|^n ≥ 1 + n * δ + (n*(n-1)/2) * δ^2`? Even simpler: `n / |(z:ℝ)|^n → 0`,
  -- so `|(z:ℝ)|^n / n^2 → ∞` (`tendsto_pow_const_mul_const_pow_of_lt_one`).
  have hpow_to0 : Tendsto (fun n : ℕ => (n : ℝ) * (|(z : ℝ)|⁻¹) ^ n) atTop (nhds 0) :=
    tendsto_self_mul_const_pow_of_lt_one (inv_nonneg.mpr (abs_nonneg _)) hinv_lt
  have h_eps : 0 < (5 : ℝ) * ‖b‖ / 144 := by positivity
  rw [Metric.tendsto_atTop] at hnorm0 hpow_to0
  obtain ⟨N₁, hN₁⟩ := hnorm0 ((5 : ℝ) * ‖b‖ / 144) h_eps
  obtain ⟨N₂, hN₂⟩ := hpow_to0 (1 / 2) (by norm_num)
  let N₃ : ℕ := Nat.ceil (2 * ‖a‖ / ‖b‖) + 1
  let n : ℕ := max (max N₁ N₂) (max 1 N₃)
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnN1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnN2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnN3 : N₃ ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm_lt : ‖summand s a b z n‖ < (5 : ℝ) * ‖b‖ / 144 := by
    have := hN₁ n hnN1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    exact this
  have hpow_lt : (n : ℝ) * (|(z : ℝ)|⁻¹) ^ n < 1 / 2 := by
    have := hN₂ n hnN2
    have hnn : 0 ≤ (n : ℝ) * (|(z : ℝ)|⁻¹) ^ n := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
    exact this
  have hzn_gt : 2 * (n : ℝ) < |(z : ℝ)| ^ n := by
    have hzp : 0 < |(z : ℝ)| ^ n := by positivity
    rw [inv_pow] at hpow_lt
    have hmul := mul_lt_mul_of_pos_right hpow_lt hzp
    have hcancel : (n : ℝ) * (|(z : ℝ)| ^ n)⁻¹ * |(z : ℝ)| ^ n = (n : ℝ) := by
      have : |(z : ℝ)| ^ n ≠ 0 := ne_of_gt hzp
      field_simp
    linarith
  have hba_ge : (‖b‖ / 2) * (n : ℝ) ≤ ‖b * (n : ℂ) + a‖ := by
    have h1 : 2 * ‖a‖ / ‖b‖ < (n : ℝ) := by
      have hceil : 2 * ‖a‖ / ‖b‖ ≤ (Nat.ceil (2 * ‖a‖ / ‖b‖) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil (2 * ‖a‖ / ‖b‖) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnN3
      linarith
    have h2 : 2 * ‖a‖ < ‖b‖ * (n : ℝ) := by
      have := mul_lt_mul_of_pos_left h1 hbn_pos
      rwa [mul_div_cancel₀ _ (ne_of_gt hbn_pos)] at this
    have htri : ‖b * (n : ℂ)‖ - ‖a‖ ≤ ‖b * (n : ℂ) + a‖ := by
      have := norm_add_le (b * (n : ℂ) + a) (-a)
      simp only [add_neg_cancel_right, norm_neg] at this
      linarith
    have hbn : ‖b * (n : ℂ)‖ = ‖b‖ * (n : ℝ) := by
      rw [norm_mul, Complex.norm_natCast]
    linarith
  have hc_ge := pochhammer_ratio_ge hs hn1
  have hnorm_ge : (5 : ℝ) * ‖b‖ / 144 ≤ ‖summand s a b z n‖ := by
    rw [summand_eq_real_mul, norm_mul, norm_mul, Complex.norm_real, norm_pow,
      show ‖(z : ℂ)‖ = |(z : ℝ)| by simp [Complex.norm_ratCast]]
    have hc_pos : 0 ≤ (ascPochhammer ℝ n).eval (1 / 2) *
        (ascPochhammer ℝ n).eval (1 / (s : ℝ)) *
        (ascPochhammer ℝ n).eval (1 - 1 / (s : ℝ)) /
        ((ascPochhammer ℝ n).eval 1) ^ 3 := le_trans (by positivity) hc_ge
    rw [Real.norm_eq_abs, abs_of_nonneg hc_pos]
    have h1 : (5 : ℝ) / (72 * (n : ℝ) ^ 2) * ((‖b‖ / 2) * (n : ℝ)) ≤
        ((ascPochhammer ℝ n).eval (1 / 2) *
          (ascPochhammer ℝ n).eval (1 / (s : ℝ)) *
          (ascPochhammer ℝ n).eval (1 - 1 / (s : ℝ)) /
          ((ascPochhammer ℝ n).eval 1) ^ 3) * ‖b * (n : ℂ) + a‖ :=
      mul_le_mul hc_ge hba_ge (by positivity) hc_pos
    have h2 : ((5 : ℝ) / (72 * (n : ℝ) ^ 2) * ((‖b‖ / 2) * (n : ℝ))) * (2 * (n : ℝ)) ≤
        (((ascPochhammer ℝ n).eval (1 / 2) *
          (ascPochhammer ℝ n).eval (1 / (s : ℝ)) *
          (ascPochhammer ℝ n).eval (1 - 1 / (s : ℝ)) /
          ((ascPochhammer ℝ n).eval 1) ^ 3) * ‖b * (n : ℂ) + a‖) * |(z : ℝ)| ^ n :=
      mul_le_mul h1 (le_of_lt hzn_gt) (by positivity) (le_trans (by positivity) h1)
    have h3 : ((5 : ℝ) / (72 * (n : ℝ) ^ 2) * ((‖b‖ / 2) * (n : ℝ))) * (2 * (n : ℝ)) =
        (5 : ℝ) * ‖b‖ / 72 := by
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp
    linarith
  linarith

/-- Oresme's dyadic block lower bound on the harmonic tail: for `1 ≤ N₀`,
`∑ n ∈ Finset.Ico N₀ (N₀ * 2^m), (1 : ℝ) / n ≥ m / 2`. -/
lemma harmonic_tail_ge {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (m : ℕ) :
    (m : ℝ) / 2 ≤ ∑ n ∈ Finset.Ico N₀ (N₀ * 2 ^ m), (1 : ℝ) / (n : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hle1 : N₀ ≤ N₀ * 2 ^ k := Nat.le_mul_of_pos_right N₀ (by positivity)
    have hle2 : N₀ * 2 ^ k ≤ N₀ * 2 ^ (k + 1) :=
      Nat.mul_le_mul_left N₀ (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
    have hsplit : ∑ n ∈ Finset.Ico N₀ (N₀ * 2 ^ (k + 1)), (1 : ℝ) / (n : ℝ) =
        (∑ n ∈ Finset.Ico N₀ (N₀ * 2 ^ k), (1 : ℝ) / (n : ℝ)) +
        ∑ n ∈ Finset.Ico (N₀ * 2 ^ k) (N₀ * 2 ^ (k + 1)), (1 : ℝ) / (n : ℝ) :=
      (Finset.sum_Ico_consecutive (f := fun n => (1 : ℝ) / (n : ℝ)) hle1 hle2).symm
    have hblock : (1 : ℝ) / 2 ≤
        ∑ n ∈ Finset.Ico (N₀ * 2 ^ k) (N₀ * 2 ^ (k + 1)), (1 : ℝ) / (n : ℝ) := by
      have hterm : ∀ n ∈ Finset.Ico (N₀ * 2 ^ k) (N₀ * 2 ^ (k + 1)),
          (1 : ℝ) / ((N₀ * 2 ^ (k + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) (Finset.mem_Ico.mp hn).1)
        have hn_le : (n : ℝ) ≤ ((N₀ * 2 ^ (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast le_of_lt (Finset.mem_Ico.mp hn).2
        exact one_div_le_one_div_of_le hn_pos hn_le
      calc
        (1 : ℝ) / 2 = ((N₀ * 2 ^ (k + 1) - N₀ * 2 ^ k : ℕ) : ℝ) *
            ((1 : ℝ) / ((N₀ * 2 ^ (k + 1) : ℕ) : ℝ)) := by
              have hsub : N₀ * 2 ^ (k + 1) - N₀ * 2 ^ k = N₀ * 2 ^ k := by
                rw [pow_succ', ← mul_assoc, mul_comm N₀ 2, mul_assoc, two_mul, Nat.add_sub_cancel]
              rw [hsub]
              push_cast
              have hne : (N₀ : ℝ) * (2 : ℝ) ^ k ≠ 0 := by positivity
              rw [pow_succ']
              field_simp
        _ = ∑ _n ∈ Finset.Ico (N₀ * 2 ^ k) (N₀ * 2 ^ (k + 1)),
              (1 : ℝ) / ((N₀ * 2 ^ (k + 1) : ℕ) : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.Ico (N₀ * 2 ^ k) (N₀ * 2 ^ (k + 1)), (1 : ℝ) / (n : ℝ) :=
              Finset.sum_le_sum hterm
    rw [hsplit]
    push_cast
    linarith

/-- Unconditional elimination of `z = 1`: at `z = 1`, the series diverges via the harmonic series. -/
lemma z_ne_one_of_tendsto {s : ℕ} {a b : ℂ} {L : ℂ}
    (hs : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 6) (hb : b ≠ 0)
    (hconv : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, summand s a b 1 n) atTop (nhds L)) :
    False := by
  have hmul : Tendsto (fun N : ℕ => b⁻¹ * ∑ n ∈ Finset.range N, summand s a b 1 n)
      atTop (nhds (b⁻¹ * L)) := hconv.const_mul b⁻¹
  have hre : Tendsto (fun N : ℕ => (b⁻¹ * ∑ n ∈ Finset.range N, summand s a b 1 n).re)
      atTop (nhds (b⁻¹ * L).re) := Complex.continuous_re.continuousAt.tendsto.comp hmul
  let N₀ : ℕ := max 1 (Nat.ceil (2 * |(b⁻¹ * a).re|) + 1)
  have hN₀ : 1 ≤ N₀ := le_max_left _ _
  have htail_tendsto :
      Tendsto (fun N : ℕ =>
        (b⁻¹ * ∑ n ∈ Finset.range N, summand s a b 1 n).re -
        (b⁻¹ * ∑ n ∈ Finset.range N₀, summand s a b 1 n).re)
      atTop (nhds ((b⁻¹ * L).re - (b⁻¹ * ∑ n ∈ Finset.range N₀, summand s a b 1 n).re)) :=
    hre.sub tendsto_const_nhds
  rw [Metric.tendsto_atTop] at htail_tendsto
  obtain ⟨N₁, hN₁⟩ := htail_tendsto 1 zero_lt_one
  set M_lim : ℝ := (b⁻¹ * L).re - (b⁻¹ * ∑ n ∈ Finset.range N₀, summand s a b 1 n).re
  let m : ℕ := max (Nat.ceil (288 * (|M_lim| + 2)) + 1) (N₁ + 1)
  let N : ℕ := N₀ * 2 ^ m
  have hN_ge_N0 : N₀ ≤ N := Nat.le_mul_of_pos_right N₀ (by positivity)
  have hN_ge_N1 : N₁ ≤ N := by
    have h2m : m < 2 ^ m := Nat.lt_two_pow_self
    have hle : 2 ^ m ≤ N₀ * 2 ^ m := Nat.le_mul_of_pos_left _ (by omega)
    have hm_gt : N₁ < m := lt_of_lt_of_le (Nat.lt_succ_self N₁) (le_max_right _ _)
    omega
  have hclose : (b⁻¹ * ∑ n ∈ Finset.range N, summand s a b 1 n).re -
      (b⁻¹ * ∑ n ∈ Finset.range N₀, summand s a b 1 n).re < M_lim + 1 := by
    have := hN₁ N hN_ge_N1
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2]
  have hdiff_eq :
      (b⁻¹ * ∑ n ∈ Finset.range N, summand s a b 1 n).re -
      (b⁻¹ * ∑ n ∈ Finset.range N₀, summand s a b 1 n).re =
      ∑ n ∈ Finset.Ico N₀ N, (b⁻¹ * summand s a b 1 n).re := by
    rw [← Complex.sub_re, ← mul_sub]
    have hsum_split : ∑ n ∈ Finset.range N, summand s a b 1 n =
        (∑ n ∈ Finset.range N₀, summand s a b 1 n) +
        ∑ n ∈ Finset.Ico N₀ N, summand s a b 1 n := by
      have h1 : Finset.range N₀ = Finset.Ico 0 N₀ := by ext x; simp
      have h2 : Finset.range N = Finset.Ico 0 N := by ext x; simp
      rw [h1, h2]
      exact (Finset.sum_Ico_consecutive (f := fun n => summand s a b 1 n) (Nat.zero_le N₀) hN_ge_N0).symm
    rw [hsum_split, add_sub_cancel_left, Finset.mul_sum, Complex.re_sum]
  have hterm_lb : ∀ n ∈ Finset.Ico N₀ N,
      (5 : ℝ) / 144 * ((1 : ℝ) / (n : ℝ)) ≤ (b⁻¹ * summand s a b 1 n).re := by
    intro n hn
    have hn_ge : N₀ ≤ n := (Finset.mem_Ico.mp hn).1
    have hn1 : 1 ≤ n := le_trans hN₀ hn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [summand_eq_real_mul]
    simp only [Rat.cast_one, one_pow, mul_one]
    have hre_term :
        (b⁻¹ * ((((ascPochhammer ℝ n).eval (1 / 2) *
          (ascPochhammer ℝ n).eval (1 / (s : ℝ)) *
          (ascPochhammer ℝ n).eval (1 - 1 / (s : ℝ)) /
          ((ascPochhammer ℝ n).eval 1) ^ 3 : ℝ) : ℂ) * (b * (n : ℂ) + a))).re =
        ((ascPochhammer ℝ n).eval (1 / 2) *
          (ascPochhammer ℝ n).eval (1 / (s : ℝ)) *
          (ascPochhammer ℝ n).eval (1 - 1 / (s : ℝ)) /
          ((ascPochhammer ℝ n).eval 1) ^ 3) * ((n : ℝ) + (b⁻¹ * a).re) := by
      have halg : b⁻¹ * ((((ascPochhammer ℝ n).eval (1 / 2) *
          (ascPochhammer ℝ n).eval (1 / (s : ℝ)) *
          (ascPochhammer ℝ n).eval (1 - 1 / (s : ℝ)) /
          ((ascPochhammer ℝ n).eval 1) ^ 3 : ℝ) : ℂ) * (b * (n : ℂ) + a)) =
        (((ascPochhammer ℝ n).eval (1 / 2) *
          (ascPochhammer ℝ n).eval (1 / (s : ℝ)) *
          (ascPochhammer ℝ n).eval (1 - 1 / (s : ℝ)) /
          ((ascPochhammer ℝ n).eval 1) ^ 3 : ℝ) : ℂ) * ((n : ℂ) + b⁻¹ * a) := by
        rw [mul_left_comm, mul_add, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
      rw [halg, Complex.re_ofReal_mul, Complex.add_re, Complex.natCast_re]
    rw [hre_term]
    have hlin : (n : ℝ) / 2 ≤ (n : ℝ) + (b⁻¹ * a).re := by
      have hceil : 2 * |(b⁻¹ * a).re| ≤ (Nat.ceil (2 * |(b⁻¹ * a).re|) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil (2 * |(b⁻¹ * a).re|) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hn_ge
      have habs : -|(b⁻¹ * a).re| ≤ (b⁻¹ * a).re := neg_abs_le _
      linarith
    have hc_ge := pochhammer_ratio_ge hs hn1
    have hmul := mul_le_mul hc_ge hlin (by positivity) (le_trans (by positivity) hc_ge)
    have heq : (5 : ℝ) / (72 * (n : ℝ) ^ 2) * ((n : ℝ) / 2) = (5 : ℝ) / 144 * ((1 : ℝ) / (n : ℝ)) := by
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp
      ring
    linarith
  have hsum_lb : (5 : ℝ) / 144 * ((m : ℝ) / 2) ≤
      ∑ n ∈ Finset.Ico N₀ N, (b⁻¹ * summand s a b 1 n).re := by
    calc
      (5 : ℝ) / 144 * ((m : ℝ) / 2)
          ≤ (5 : ℝ) / 144 * ∑ n ∈ Finset.Ico N₀ N, (1 : ℝ) / (n : ℝ) :=
            mul_le_mul_of_nonneg_left (harmonic_tail_ge hN₀ m) (by norm_num)
      _ = ∑ n ∈ Finset.Ico N₀ N, (5 : ℝ) / 144 * ((1 : ℝ) / (n : ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ n ∈ Finset.Ico N₀ N, (b⁻¹ * summand s a b 1 n).re := Finset.sum_le_sum hterm_lb
  have hm_large : M_lim + 1 < (5 : ℝ) / 144 * ((m : ℝ) / 2) := by
    have hceil : 288 * (|M_lim| + 2) ≤ (Nat.ceil (288 * (|M_lim| + 2)) : ℝ) := Nat.le_ceil _
    have hcast : (Nat.ceil (288 * (|M_lim| + 2)) : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast le_max_left _ _
    have habs : M_lim ≤ |M_lim| := le_abs_self M_lim
    linarith
  linarith

/-- At `z = 0`, the partial sums are constantly `a` for `N ≥ 1`. -/
lemma sum_summand_zero (s : ℕ) (a b : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, summand s a b 0 n = a := by
  cases N with
  | zero => omega
  | succ k =>
    rw [Finset.sum_range_succ']
    have htail : ∑ n ∈ Finset.range k, summand s a b 0 (n + 1) = 0 := by
      refine Finset.sum_eq_zero fun n _ => ?_
      simp [summand]
    rw [htail, zero_add]
    simp [summand]

/-- `Complex.I` is algebraic over `ℚ`. -/
lemma isAlgebraic_I : IsAlgebraic ℚ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h0
    have := congrArg (fun p : Polynomial ℚ => p.coeff 2) h0
    simp [Polynomial.coeff_one] at this
  · simp [Complex.I_sq]

/-- Hypothesis `H1` (Lindemann's 1882 Theorem — classical transcendence of `π`):
`(Real.pi : ℂ)` is transcendental over `ℚ`. Equivalent to the `z = 0` case of `mo-344265`. -/
def H1 : Prop :=
  Transcendental ℚ (Real.pi : ℂ)

/-- Hypothesis `H2` (Open Convergent Nonzero Rational Core `-1 ≤ z < 1`, `z ≠ 0`):
for `s ∈ {2, 3, 4, 6}`, algebraic `a, b : ℂ` (`b ≠ 0`), and rational `z ∈ [-1, 1) \ {0}`,
if `∑ summand s a b z n → 1 / π`, then `a / b ∈ ℚ`. -/
def H2 : Prop :=
  ∀ (s : ℕ) (a b : ℂ) (z : ℚ),
    (s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 6) → IsAlgebraic ℚ a → IsAlgebraic ℚ b → b ≠ 0 →
      (-1 : ℚ) ≤ z → z < 1 → z ≠ 0 →
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, summand s a b z n)
        atTop (nhds (1 / (Real.pi : ℂ))) →
          ∃ q : ℚ, (q : ℂ) = a / b

/-- Forward direction: `OMA.S_mo_344265.main` implies both `H1` (Lindemann's theorem!) and `H2`. -/
lemma reduction_mp (h : type_of% @OMA.S_mo_344265.main) : H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro hpi_alg
    have ha_alg : IsAlgebraic ℚ (1 / (Real.pi : ℂ)) := by
      rw [one_div]
      exact hpi_alg.inv
    have hconv : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, summand 2 (1 / (Real.pi : ℂ)) Complex.I 0 n)
        atTop (nhds (1 / (Real.pi : ℂ))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact (sum_summand_zero 2 (1 / (Real.pi : ℂ)) Complex.I hN).symm
    obtain ⟨q, hq⟩ := h 2 (1 / (Real.pi : ℂ)) Complex.I 0 (Or.inl rfl) ha_alg isAlgebraic_I Complex.I_ne_zero hconv
    have him := congrArg Complex.im hq
    have hq_im : (q : ℂ).im = 0 := Complex.ratCast_im q
    have hrhs_im : (1 / (Real.pi : ℂ) / Complex.I).im = -(1 / Real.pi) := by
      rw [div_eq_mul_inv, Complex.inv_I]
      simp
    rw [hq_im, hrhs_im] at him
    have hpi_ne : (1 : ℝ) / Real.pi ≠ 0 := div_ne_zero one_ne_zero Real.pi_ne_zero
    exact hpi_ne (by linarith)
  · intro s a b z hs ha hb hb0 _ _ _ hconv
    exact h s a b z hs ha hb hb0 hconv

/-- Main reduction theorem: Lindemann's theorem `H1` and the nonzero convergent core `H2`
together imply `OMA.S_mo_344265.main`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_344265.main := by
  intro h1 h2 s a b z hs ha hb hb0 hconv
  have habs : |(z : ℝ)| ≤ 1 := abs_z_le_one_of_tendsto hs hb0 hconv
  have hz_ge : (-1 : ℚ) ≤ z := by
    have : (-1 : ℝ) ≤ (z : ℝ) := (abs_le.mp habs).1
    exact_mod_cast this
  have hz_le : z ≤ 1 := by
    have : (z : ℝ) ≤ 1 := (abs_le.mp habs).2
    exact_mod_cast this
  have hz_ne1 : z ≠ 1 := by
    intro hzeq
    subst hzeq
    exact z_ne_one_of_tendsto hs hb0 hconv
  have hz_lt1 : z < 1 := lt_of_le_of_ne hz_le hz_ne1
  by_cases hz0 : z = 0
  · subst hz0
    exfalso
    have hconv_a : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, summand s a b 0 n) atTop (nhds a) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact (sum_summand_zero s a b hN).symm
    have ha_eq : a = 1 / (Real.pi : ℂ) := tendsto_nhds_unique hconv_a hconv
    have hpi_alg : IsAlgebraic ℚ (Real.pi : ℂ) := by
      have hinv : IsAlgebraic ℚ a⁻¹ := ha.inv
      rw [ha_eq, one_div, inv_inv] at hinv
      exact hinv
    exact h1 hpi_alg
  · exact h2 s a b z hs ha hb hb0 hz_ge hz_lt1 hz0 hconv

end OMA.R_mo_344265_R1
