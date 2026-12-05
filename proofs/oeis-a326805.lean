import OMAStatements.S_oeis_a326805

namespace Proof_S_oeis_a326805

open Filter
open scoped BigOperators Nat Real Topology

private noncomputable def term (r x : ℝ) : ℝ :=
  r ^ x / Real.Gamma (x + 1)

private noncomputable def coeff (r : ℝ) (m : ℕ) : ℝ :=
  r ^ m / (m !)

private lemma term_pos {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) : 0 < term r x :=
  div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos (by linarith))

private lemma term_nat (r : ℝ) (m : ℕ) : term r m = coeff r m := by
  rw [term, coeff, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]

private lemma coeff_nonneg {r : ℝ} (hr : 0 ≤ r) (m : ℕ) : 0 ≤ coeff r m := by
  unfold coeff
  positivity

private lemma log_gamma_succ {y : ℝ} (hy : 0 < y) :
    (Real.log ∘ Real.Gamma) (y + 1) = (Real.log ∘ Real.Gamma) y + Real.log y := by
  simp only [Function.comp_apply]
  rw [Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm]

private lemma log_term {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    Real.log (term r x) = x * Real.log r - (Real.log ∘ Real.Gamma) (x + 1) := by
  unfold term
  rw [Real.log_div (Real.rpow_pos_of_pos hr _).ne'
    (Real.Gamma_pos_of_pos (by linarith)).ne', Real.log_rpow hr]
  rfl

-- The two secant bounds for log Gamma give local lower and upper comparisons.
private lemma term_bounds {r t : ℝ} {m : ℕ} (hr : 0 < r) (hm : 0 < m)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    coeff r m * (r / ((m : ℝ) + 1)) ^ t ≤ term r ((m : ℝ) + t) ∧
    term r ((m : ℝ) + t) ≤ coeff r m * (r / (m : ℝ)) ^ t := by
  obtain rfl | ht := eq_or_lt_of_le ht
  · simp [term_nat]
  rw [← term_nat]
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hg₁ := Real.BohrMollerup.f_add_nat_le Real.convexOn_log_Gamma
    log_gamma_succ (Nat.succ_ne_zero m) ht ht'
  have hg₂ := Real.BohrMollerup.f_add_nat_ge Real.convexOn_log_Gamma
    log_gamma_succ (show 2 ≤ m + 1 by omega) ht
  push_cast at hg₁ hg₂
  have harg : (m : ℝ) + 1 + t = (m : ℝ) + t + 1 := by ring
  rw [harg] at hg₁ hg₂
  rw [add_sub_cancel_right] at hg₂
  have hx : 0 ≤ (m : ℝ) + t := by positivity
  have hd₁ : 0 < r / ((m : ℝ) + 1) := by positivity
  have hd₂ : 0 < r / (m : ℝ) := by positivity
  constructor
  · apply (Real.log_le_log_iff (mul_pos (term_pos hr hm'.le)
        (Real.rpow_pos_of_pos hd₁ _)) (term_pos hr hx)).mp
    rw [Real.log_mul (term_pos hr hm'.le).ne' (Real.rpow_pos_of_pos hd₁ _).ne',
      Real.log_rpow hd₁, Real.log_div hr.ne' (by positivity), log_term hr hm'.le, log_term hr hx]
    linarith
  · apply (Real.log_le_log_iff (term_pos hr hx) (mul_pos (term_pos hr hm'.le)
        (Real.rpow_pos_of_pos hd₂ _))).mp
    rw [Real.log_mul (term_pos hr hm'.le).ne' (Real.rpow_pos_of_pos hd₂ _).ne',
      Real.log_rpow hd₂, Real.log_div hr.ne' hm'.ne', log_term hr hm'.le, log_term hr hx]
    linarith

private lemma rpow_bounds {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    min 1 q ≤ q ^ t ∧ q ^ t ≤ max 1 q := by
  by_cases h : q ≤ 1
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq h ht'
    · simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hq h ht
  · have h' := le_of_not_ge h
    rw [min_eq_left h', max_eq_right h']
    constructor
    · simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le h' ht
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h' ht'

private lemma term_error {r t : ℝ} {m : ℕ} (hr : 0 < r) (hm : 0 < m)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (2 * (m : ℝ) + 1) * |term r ((m : ℝ) + t) - coeff r m| ≤
      3 * (|(m : ℝ) - r| + 1) * coeff r m := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm₀ : 0 < (m : ℝ) := by linarith
  have hw : 0 ≤ 2 * (m : ℝ) + 1 := by positivity
  have hp := coeff_nonneg hr.le m
  obtain ⟨hl, hu⟩ := term_bounds hr hm ht ht'
  have hlo := (rpow_bounds (show 0 < r / ((m : ℝ) + 1) by positivity) ht ht').1
  have hhi := (rpow_bounds (show 0 < r / (m : ℝ) by positivity) ht ht').2
  have hl' := (mul_le_mul_of_nonneg_left hlo hp).trans hl
  have hu' := hu.trans (mul_le_mul_of_nonneg_left hhi hp)
  have h₁ : -(3 * (|(m : ℝ) - r| + 1) * coeff r m) ≤
      (2 * (m : ℝ) + 1) * (term r ((m : ℝ) + t) - coeff r m) := by
    rcases min_cases (1 : ℝ) (r / ((m : ℝ) + 1)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, mul_one] at hl'
      exact (neg_nonpos.mpr (by positivity)).trans (mul_nonneg hw (sub_nonneg.mpr hl'))
    · rw [h] at hl'
      have hd : (m : ℝ) + 1 - r ≤ |(m : ℝ) - r| + 1 := by
        linarith [le_abs_self ((m : ℝ) - r)]
      have hfrac : (2 * (m : ℝ) + 1) * (1 - r / ((m : ℝ) + 1)) ≤
          3 * (|(m : ℝ) - r| + 1) := by
        have he : 1 - r / ((m : ℝ) + 1) = ((m : ℝ) + 1 - r) / ((m : ℝ) + 1) := by
          field_simp
        rw [he, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        calc
          _ ≤ (2 * (m : ℝ) + 1) * (|(m : ℝ) - r| + 1) :=
            mul_le_mul_of_nonneg_left hd hw
          _ ≤ _ := by
            have hh := mul_le_mul_of_nonneg_right
              (show 2 * (m : ℝ) + 1 ≤ 3 * ((m : ℝ) + 1) by linarith)
              (show 0 ≤ |(m : ℝ) - r| + 1 by positivity)
            linarith
      have hmul := mul_le_mul_of_nonneg_right hfrac hp
      have hlow := mul_le_mul_of_nonneg_left (sub_le_sub_right hl' (coeff r m)) hw
      linarith
  have h₂ : (2 * (m : ℝ) + 1) * (term r ((m : ℝ) + t) - coeff r m) ≤
      3 * (|(m : ℝ) - r| + 1) * coeff r m := by
    rcases max_cases (1 : ℝ) (r / (m : ℝ)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, mul_one] at hu'
      exact (mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr hu')).trans (by positivity)
    · rw [h] at hu'
      have hd : r - (m : ℝ) ≤ |(m : ℝ) - r| + 1 := by
        linarith [neg_le_abs ((m : ℝ) - r)]
      have hfrac : (2 * (m : ℝ) + 1) * (r / (m : ℝ) - 1) ≤
          3 * (|(m : ℝ) - r| + 1) := by
        have he : r / (m : ℝ) - 1 = (r - (m : ℝ)) / (m : ℝ) := by
          field_simp
        rw [he, ← mul_div_assoc, div_le_iff₀ hm₀]
        calc
          _ ≤ (2 * (m : ℝ) + 1) * (|(m : ℝ) - r| + 1) :=
            mul_le_mul_of_nonneg_left hd hw
          _ ≤ _ := by
            have hh := mul_le_mul_of_nonneg_right
              (show 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ) by linarith)
              (show 0 ≤ |(m : ℝ) - r| + 1 by positivity)
            linarith
      have hmul := mul_le_mul_of_nonneg_right hfrac hp
      have hhigh := mul_le_mul_of_nonneg_left (sub_le_sub_right hu' (coeff r m)) hw
      linarith
  rw [← abs_of_nonneg hw, ← abs_mul]
  exact abs_le.mpr ⟨h₁, h₂⟩

private lemma square_succ (m : ℕ) : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by
  ring

private lemma sqrt_index {m : ℕ} (i : Fin (2 * m + 1)) :
    Nat.sqrt (m ^ 2 + (i : ℕ)) = m := by
  symm
  apply Nat.eq_sqrt'.2
  rw [square_succ]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩

private def squareBlocks : (Σ m : ℕ, Fin (2 * m + 1)) ≃ ℕ where
  toFun p := p.1 ^ 2 + p.2.val
  invFun k := ⟨k.sqrt, ⟨k - k.sqrt ^ 2, by
    have hl := Nat.sqrt_le' k
    have hu := Nat.lt_succ_sqrt' k
    rw [Nat.succ_eq_add_one, square_succ] at hu
    omega⟩⟩
  left_inv := by
    rintro ⟨m, i⟩
    apply Sigma.ext (sqrt_index i)
    rw [Fin.heq_ext_iff (congrArg (fun k : ℕ => 2 * k + 1) (sqrt_index i))]
    change m ^ 2 + (i : ℕ) - (m ^ 2 + (i : ℕ)).sqrt ^ 2 = i.val
    rw [sqrt_index i, Nat.add_sub_cancel_left]
  right_inv k := Nat.add_sub_of_le (Nat.sqrt_le' k)

private lemma sqrt_in_block {m : ℕ} (i : Fin (2 * m + 1)) :
    (m : ℝ) ≤ √((m ^ 2 + (i : ℕ) : ℕ) : ℝ) ∧
      √((m ^ 2 + (i : ℕ) : ℕ) : ℝ) < (m : ℝ) + 1 := by
  have h₁ : m ^ 2 ≤ m ^ 2 + (i : ℕ) := Nat.le_add_right _ _
  have h₂ : m ^ 2 + (i : ℕ) < (m + 1) ^ 2 := by
    rw [square_succ]
    exact Nat.add_lt_add_left i.isLt _
  constructor
  · apply (Real.le_sqrt (by positivity) (by positivity)).2
    exact_mod_cast h₁
  · apply (Real.sqrt_lt' (by positivity)).2
    exact_mod_cast h₂

private noncomputable def block (r : ℝ) (m : ℕ) : ℝ :=
  ∑ i : Fin (2 * m + 1), term r (√((m ^ 2 + (i : ℕ) : ℕ) : ℝ))

private noncomputable def weighted (r : ℝ) (m : ℕ) : ℝ :=
  (2 * (m : ℝ) + 1) * coeff r m

private noncomputable def errorBound (r : ℝ) (m : ℕ) : ℝ :=
  3 * (√r + 1) * coeff r m + (3 / √r) * (((m : ℝ) - r) ^ 2 * coeff r m)

private lemma weighted_term_error {r : ℝ} (hr : 0 < r) {m : ℕ} (i : Fin (2 * m + 1)) :
    (2 * (m : ℝ) + 1) * |term r (√((m ^ 2 + (i : ℕ) : ℕ) : ℝ)) - coeff r m| ≤
      errorBound r m := by
  have hp := coeff_nonneg hr.le m
  have hs := Real.sqrt_pos_of_pos hr
  by_cases hm : m = 0
  · subst m
    have hx : √((0 ^ 2 + (i : ℕ) : ℕ) : ℝ) = ((0 : ℕ) : ℝ) := by simp
    rw [hx, term_nat, sub_self, abs_zero, mul_zero]
    unfold errorBound
    positivity
  have hx := sqrt_in_block i
  let x := √((m ^ 2 + (i : ℕ) : ℕ) : ℝ)
  let t := x - (m : ℝ)
  have hc : (m : ℝ) + t = x := by dsimp [t]; ring
  have ht : 0 ≤ t := sub_nonneg.mpr hx.1
  have ht' : t ≤ 1 := by dsimp [t, x]; linarith [hx.2]
  have he := term_error hr (Nat.pos_of_ne_zero hm) ht ht'
  rw [hc] at he
  apply he.trans
  have hd : |(m : ℝ) - r| ≤ √r + ((m : ℝ) - r) ^ 2 / √r := by
    have h : |(m : ℝ) - r| ≤ (√r * √r + ((m : ℝ) - r) ^ 2) / √r := by
      apply (le_div_iff₀ hs).2
      nlinarith [sq_nonneg (|(m : ℝ) - r| - √r), sq_abs ((m : ℝ) - r)]
    rwa [add_div, mul_div_cancel_right₀ _ hs.ne'] at h
  calc
    _ ≤ 3 * (√r + ((m : ℝ) - r) ^ 2 / √r + 1) * coeff r m := by gcongr
    _ = errorBound r m := by unfold errorBound; ring

private lemma block_error {r : ℝ} (hr : 0 < r) (m : ℕ) :
    |block r m - weighted r m| ≤ errorBound r m := by
  have hw : 0 < 2 * (m : ℝ) + 1 := by positivity
  have hconst (c : ℝ) : (∑ _ : Fin (2 * m + 1), c) = (2 * (m : ℝ) + 1) * c := by
    simp [nsmul_eq_mul]
  rw [block, weighted, ← hconst, ← Finset.sum_sub_distrib]
  apply le_of_mul_le_mul_left _ hw
  calc
    _ ≤ (2 * (m : ℝ) + 1) *
        ∑ i : Fin (2 * m + 1), |term r (√((m ^ 2 + (i : ℕ) : ℕ) : ℝ)) - coeff r m| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw.le
    _ = ∑ i : Fin (2 * m + 1),
        (2 * (m : ℝ) + 1) * |term r (√((m ^ 2 + (i : ℕ) : ℕ) : ℝ)) - coeff r m| :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ _ : Fin (2 * m + 1), errorBound r m :=
      Finset.sum_le_sum fun i _ => weighted_term_error hr i
    _ = _ := hconst _

private lemma coeff_succ (r : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * coeff r (m + 1) = r * coeff r m := by
  rw [coeff, coeff, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hf : 0 < ((m !) : ℝ) := by positivity
  field_simp [hm.ne', hf.ne']

private lemma coeff_sum (r : ℝ) : HasSum (coeff r) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

private lemma coeff_first (r : ℝ) :
    HasSum (fun m : ℕ => (m : ℝ) * coeff r m) (r * Real.exp r) := by
  have h : HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * coeff r (m + 1)) (r * Real.exp r) := by
    simpa only [Nat.cast_add_one, coeff_succ] using (coeff_sum r).mul_left r
  simpa using (hasSum_nat_add_iff (f := fun m : ℕ => (m : ℝ) * coeff r m) 1).mp h

private lemma coeff_second_factorial (r : ℝ) :
    HasSum (fun m : ℕ => (m : ℝ) * ((m : ℝ) - 1) * coeff r m)
      (r * (r * Real.exp r)) := by
  have he (m : ℕ) :
      ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * coeff r (m + 1) =
        r * ((m : ℝ) * coeff r m) := by
    rw [Nat.cast_add_one, add_sub_cancel_right]
    calc
      _ = (m : ℝ) * (((m : ℝ) + 1) * coeff r (m + 1)) := by ring
      _ = _ := by rw [coeff_succ]; ring
  have h : HasSum (fun m : ℕ =>
      ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * coeff r (m + 1))
      (r * (r * Real.exp r)) := by
    simp_rw [he]
    exact (coeff_first r).mul_left r
  simpa using (hasSum_nat_add_iff
    (f := fun m : ℕ => (m : ℝ) * ((m : ℝ) - 1) * coeff r m) 1).mp h

private lemma coeff_centered_square (r : ℝ) :
    HasSum (fun m : ℕ => ((m : ℝ) - r) ^ 2 * coeff r m) (r * Real.exp r) := by
  have h := (((coeff_second_factorial r).add (coeff_first r)).sub
    ((coeff_first r).mul_left (2 * r))).add ((coeff_sum r).mul_left (r ^ 2))
  have hterm (m : ℕ) :
      (m : ℝ) * ((m : ℝ) - 1) * coeff r m + (m : ℝ) * coeff r m -
        2 * r * ((m : ℝ) * coeff r m) + r ^ 2 * coeff r m =
      ((m : ℝ) - r) ^ 2 * coeff r m := by ring
  have htotal :
      r * (r * Real.exp r) + r * Real.exp r - 2 * r * (r * Real.exp r) +
        r ^ 2 * Real.exp r = r * Real.exp r := by ring
  simpa only [hterm, htotal] using h

private lemma weighted_sum (r : ℝ) : HasSum (weighted r) ((2 * r + 1) * Real.exp r) := by
  have hterm (m : ℕ) : 2 * ((m : ℝ) * coeff r m) + coeff r m = weighted r m := by
    unfold weighted
    ring
  have htotal : 2 * (r * Real.exp r) + Real.exp r = (2 * r + 1) * Real.exp r := by ring
  simpa only [hterm, htotal] using (((coeff_first r).mul_left 2).add (coeff_sum r))

private lemma error_sum {r : ℝ} (hr : 0 < r) :
    HasSum (errorBound r) ((6 * √r + 3) * Real.exp r) := by
  have hd : r / √r = √r :=
    (div_eq_iff (Real.sqrt_pos_of_pos hr).ne').2 (Real.mul_self_sqrt hr.le).symm
  have he : (3 / √r) * (r * Real.exp r) = 3 * √r * Real.exp r := by
    calc
      _ = 3 * (r / √r) * Real.exp r := by ring
      _ = _ := by rw [hd]
  have ht : 3 * (√r + 1) * Real.exp r + 3 * √r * Real.exp r =
      (6 * √r + 3) * Real.exp r := by ring
  unfold errorBound
  simpa only [he, ht] using (((coeff_sum r).mul_left (3 * (√r + 1))).add
    ((coeff_centered_square r).mul_left (3 / √r)))

-- Sum the block estimates using the first moment and the centered second moment.
private lemma sum_error {r : ℝ} (hr : 0 < r) :
    |(∑' k : ℕ, term r (√(k : ℝ))) - (2 * r + 1) * Real.exp r| ≤
      (6 * √r + 3) * Real.exp r := by
  have hw := (weighted_sum r).summable
  have he := (error_sum hr).summable
  have hf (k : ℕ) : 0 ≤ term r (√(k : ℝ)) :=
    (term_pos hr (Real.sqrt_nonneg _)).le
  have hb : Summable (block r) :=
    (hw.add he).of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => hf _)
      (fun m => by linarith [(abs_le.mp (block_error hr m)).2])
  let f : (Σ m : ℕ, Fin (2 * m + 1)) → ℝ := fun p => term r (√(squareBlocks p : ℝ))
  have hBlock (m : ℕ) : (∑' i, f ⟨m, i⟩) = block r m := tsum_fintype _
  have hfinite (m : ℕ) : Summable fun i => f ⟨m, i⟩ := (hasSum_fintype _).summable
  have hf' : Summable f := (summable_sigma_of_nonneg (fun p => hf (squareBlocks p))).2
    ⟨hfinite, hb.congr fun m => (hBlock m).symm⟩
  have hsum : (∑' k : ℕ, term r (√(k : ℝ))) = ∑' m : ℕ, block r m := by
    calc
      _ = ∑' p, f p := (squareBlocks.tsum_eq (fun k : ℕ => term r (√(k : ℝ)))).symm
      _ = _ := by
        simpa only [hBlock] using Summable.tsum_sigma' hfinite hf'
  rw [hsum, ← (weighted_sum r).tsum_eq, ← hb.tsum_sub hw, ← (error_sum hr).tsum_eq]
  have habs := (hb.sub hw).abs
  have ht : |∑' m, (block r m - weighted r m)| ≤ ∑' m, |block r m - weighted r m| := by
    simpa only [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm (f := fun m => block r m - weighted r m)
        (by simpa only [Real.norm_eq_abs] using habs))
  exact ht.trans (habs.tsum_le_tsum (block_error hr) he)

private lemma floor_ratio_error {n : ℕ} (hn : 1 ≤ n) :
    |(OMA.S_oeis_a326805.a n : ℝ) / (2 * (n : ℝ) * Real.exp (n : ℝ)) - 1| ≤
      6 / √(n : ℝ) := by
  let r : ℝ := n
  let S := ∑' k : ℕ, term r (√(k : ℝ))
  let A : ℝ := OMA.S_oeis_a326805.a n
  let D := 2 * r * Real.exp r
  change |A / D - 1| ≤ 6 / √r
  have hr₁ : 1 ≤ r := by dsimp [r]; exact_mod_cast hn
  have hr : 0 < r := by linarith
  have hexp : 1 ≤ Real.exp r := Real.one_le_exp hr.le
  have hD : 0 < D := by dsimp [D]; positivity
  have hs := Real.sqrt_pos_of_pos hr
  have hs₁ : 1 ≤ √r := Real.one_le_sqrt.mpr hr₁
  have hS : 0 ≤ S := tsum_nonneg fun _ => (term_pos hr (Real.sqrt_nonneg _)).le
  have hfloor : |A - S| ≤ 1 := by
    have hlo : A ≤ S := Nat.floor_le hS
    have hhi : S < A + 1 := Nat.lt_floor_add_one S
    rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
    linarith
  have hmain := sum_error hr
  change |S - (2 * r + 1) * Real.exp r| ≤ _ at hmain
  have hshift : |(2 * r + 1) * Real.exp r - D| = Real.exp r := by
    rw [show (2 * r + 1) * Real.exp r - D = Real.exp r by dsimp [D]; ring,
      abs_of_pos (Real.exp_pos r)]
  have hdiff : |A - D| ≤ 12 * √r * Real.exp r := by
    calc
      _ ≤ |A - S| + (|S - (2 * r + 1) * Real.exp r| +
          |(2 * r + 1) * Real.exp r - D|) :=
        (abs_sub_le A S D).trans (add_le_add_right (abs_sub_le S _ D) _)
      _ ≤ 1 + ((6 * √r + 3) * Real.exp r + Real.exp r) := by
        rw [hshift]
        exact add_le_add hfloor (add_le_add_left hmain _)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (show 1 ≤ √r by exact hs₁) (Real.exp_pos r).le
        linarith
  have hfrac : A / D - 1 = (A - D) / D := by field_simp [hD.ne']
  rw [hfrac, abs_div, abs_of_pos hD, div_le_iff₀ hD]
  calc
    _ ≤ 12 * √r * Real.exp r := hdiff
    _ = 6 / √r * D := by
      have hd : r / √r = √r := (div_eq_iff hs.ne').2 (Real.mul_self_sqrt hr.le).symm
      calc
        _ = 12 * (r / √r) * Real.exp r := by rw [hd]
        _ = _ := by dsimp [D]; ring

end Proof_S_oeis_a326805

open Filter
open scoped Real Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a326805.main := by
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have hne : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) * Real.exp (n : ℝ) ≠ 0 :=
    hlarge.mono fun n hn => by
      have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      positivity
  apply (Asymptotics.isEquivalent_iff_tendsto_one hne).2
  let q : ℕ → ℝ := fun n =>
    (OMA.S_oeis_a326805.a n : ℝ) / (2 * (n : ℝ) * Real.exp (n : ℝ))
  change Tendsto q atTop (𝓝 1)
  have hs : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hUpper : Tendsto (fun n : ℕ => 6 / √(n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hs.const_mul 6
  have habs : Tendsto (fun n => |q n - 1|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (.of_forall fun _ => abs_nonneg _) (hlarge.mono fun _ hn =>
        Proof_S_oeis_a326805.floor_ratio_error hn)
  have hz : Tendsto (fun n => q n - 1) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  simpa only [sub_add_cancel, zero_add] using hz.add_const 1
