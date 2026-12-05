import OMAStatements.S_oeis_a061871
import Mathlib

/-!
# Alternating decimal digit sums

Credit: @RoaringRagnar. The conjecture is due to Charles R Greathouse IV (OEIS A061871).

Group the digits in pairs. Uniform words give a centered lattice sum. Conditioning on one
fair bit in each pair gives a binomial smoothing estimate, which turns weak Gaussian
convergence into a local limit. Interpolation between fixed-prefix decimal blocks gives
the full counting asymptotic. Inverting the counting function proves the stated limit.
-/
open OMA.S_oeis_a061871 Finset

namespace A061871
def score (n : ℕ) : ℤ := altSum (Nat.digits 10 n)

private theorem alt_append (l r : List ℕ) :
    altSum (l ++ r) = altSum l + (-1 : ℤ)^l.length * altSum r := by
  induction l with
  | nil => simp [altSum]
  | cons a l ih => simp [altSum, ih, pow_succ]; ring

private theorem alt_reverse (l : List ℕ) :
    altSum l.reverse = -(-1 : ℤ)^l.length * altSum l := by
  induction l with
  | nil => simp [altSum]
  | cons a l ih => simp [alt_append, altSum, ih, pow_succ]; ring

theorem isTerm_iff (n : ℕ) : IsTerm n ↔ |score n| = 2 := by
  simp only [IsTerm, score, alt_reverse, abs_mul, abs_neg, abs_pow, abs_one, one_pow, one_mul]
  constructor
  · exact And.right
  · intro h
    refine ⟨Nat.pos_of_ne_zero ?_, h⟩
    rintro rfl
    simp [altSum] at h

private theorem score_cons (n d : ℕ) (hd : d < 10) :
    score (d + 10*n) = d - score n := by
  by_cases h : d ≠ 0 ∨ n ≠ 0
  · simp [score, Nat.digits_add 10 (by decide) d n hd h, altSum]
  · push Not at h
    simp [h.1, h.2, score, altSum]

def offset (d : Fin 100) : ℤ := (d.val % 10 : ℕ) - ((d.val / 10 : ℕ) : ℤ)

theorem score_pair (n : ℕ) (d : Fin 100) :
    score (d.val + 100*n) = score n + offset d := by
  have hd := d.isLt
  have h : d.val + 100*n = d.val % 10 + 10*(d.val / 10 + 10*n) := by omega
  rw [h, score_cons _ _ (Nat.mod_lt _ (by decide)), score_cons _ _ (by omega)]
  unfold offset
  ring

def tally (L p : ℕ) (t : ℤ) : ℕ :=
  ∑ k : Fin L, if score (p*L+k) = t then 1 else 0

def blockCount (w p : ℕ) (t : ℤ) : ℕ := tally (100^w) p t

theorem blockCount_zero (p : ℕ) (t : ℤ) :
    blockCount 0 p t = if score p = t then 1 else 0 := by simp [blockCount, tally]

theorem blockCount_step (w p : ℕ) (t : ℤ) :
    blockCount (w+1) p t = ∑ d : Fin 100, blockCount w p (t-offset d) := by
  unfold blockCount
  rw [pow_succ]
  unfold tally
  rw [← (finProdFinEquiv : Fin (100^w) × Fin 100 ≃ Fin (100^w * 100)).sum_comp
    (fun x => if score (p * (100^w * 100) + x.val) = t then (1 : ℕ) else 0)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro k _
  change (if score (p * (100^w * 100) + (d.val + 100*k.val)) = t then 1 else 0) = _
  rw [show p*(100^w*100)+(d.val+100*k.val) = d.val + 100*(p*100^w+k.val) by ring, score_pair]
  apply if_congr _ rfl rfl
  omega

theorem blockCount_shift (w p : ℕ) (t : ℤ) :
    blockCount w p t = blockCount w 0 (t - score p) := by
  induction w generalizing t with
  | zero =>
    simp only [blockCount_zero]
    have hs : score 0 = 0 := by simp [score, altSum]
    rw [hs]
    apply if_congr _ rfl rfl
    omega
  | succ w ih =>
    rw [blockCount_step, blockCount_step]
    apply Finset.sum_congr rfl
    intro d _
    rw [ih, sub_right_comm]
end A061871
open Finset

namespace A061871

private lemma choose_mono_half {n k j : ℕ} (h : k ≤ j) (hj : j ≤ n/2) :
    n.choose k ≤ n.choose j := by
  induction h with
  | refl => rfl
  | step h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma central_span {n k : ℕ} (hk : 2*k ≤ n) :
    (n-2*k) * n.choose k ≤ 2^n := by
  calc
    _ ≤ (n - k + 1 - k) * n.choose k := Nat.mul_le_mul_right _ (by omega)
    _ = ∑ j ∈ Icc k (n-k), n.choose k := by simp
    _ ≤ ∑ j ∈ Icc k (n-k), n.choose j := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hl,hr⟩ := mem_Icc.mp hj
      by_cases h : j ≤ n/2
      · exact choose_mono_half hl h
      · rw [← Nat.choose_symm (show j ≤ n by omega)]
        exact choose_mono_half (by omega) (by omega)
    _ ≤ ∑ j ∈ range (n+1), n.choose j := by
      apply sum_le_sum_of_subset
      intro j hj
      have := (mem_Icc.mp hj).2
      exact mem_range.mpr (by omega)
    _ = _ := Nat.sum_range_choose n

private lemma weighted_choose (n k : ℕ) :
    |(n : ℤ)-2*k| * (n.choose k : ℤ) ≤ (2:ℤ)^n := by
  by_cases h : k ≤ n
  · by_cases hk : 2*k ≤ n
    · rw [abs_of_nonneg (by omega)]
      simpa [Int.natCast_sub hk] using
        (show (((n-2*k : ℕ) : ℤ) * n.choose k) ≤ (2:ℤ)^n by exact_mod_cast central_span hk)
    · have hb := central_span (n:=n) (k:=n-k) (by omega)
      rw [Nat.choose_symm h] at hb
      have he : n - 2*(n-k) = 2*k-n := by omega
      rw [he] at hb
      have hz : (((2*k-n : ℕ) : ℤ) * n.choose k) ≤ (2:ℤ)^n := by exact_mod_cast hb
      rw [abs_of_nonpos (by omega)]
      convert hz using 2; omega
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]

/-- The central span of a Pascal row bounds the difference of adjacent coefficients. -/
theorem binomial_difference (m k : ℕ) :
    (m+1 : ℤ) * |(m.choose (k+1) : ℤ) - m.choose k| ≤ (2:ℤ)^(m+1) := by
  have h : ((m : ℤ)+1) * m.choose k = ((m+1).choose (k+1) : ℤ) * (k+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m k
  have hs : ((m+1).choose (k+1) : ℤ) = (m.choose k : ℤ) + m.choose (k+1) := by
    exact_mod_cast Nat.choose_succ_succ m k
  have he : ((m : ℤ)+1) * ((m.choose (k+1) : ℤ) - m.choose k) =
      ((m:ℤ)+1 - 2*(k+1)) * (m+1).choose (k+1) := by
    linear_combination -2*h - ((m:ℤ)+1)*hs
  have ha := congrArg abs he
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m:ℤ)+1), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((m+1).choose (k+1):ℤ))] at ha
  rw [ha]
  simpa using weighted_choose (m+1) (k+1)
end A061871
namespace A061871
open Finset
private def kernel (m : ℕ) (j : ℤ) : ℤ := if 0 ≤ j then m.choose j.toNat else 0

private lemma kernel_step (m : ℕ) (j : ℤ) :
    kernel (m+1) j = kernel m j + kernel m (j-1) := by
  cases j with
  | negSucc k => simp [kernel]
  | ofNat k =>
    cases k with
    | zero => simp [kernel]
    | succ k => simp [kernel, Nat.choose_succ_succ, add_comm, show (0:ℤ) ≤ k+1 by positivity]

private lemma kernel_delta (m : ℕ) (j : ℤ) :
    ((m:ℤ)+1) * |kernel m (j+1) - kernel m j| ≤ (2:ℤ)^(m+1) := by
  cases j with
  | ofNat k => simpa [kernel, show (0:ℤ) ≤ k+1 by positivity] using binomial_difference m k
  | negSucc k =>
    cases k with
    | zero =>
      simpa [kernel] using (show (m:ℤ)+1 ≤ (2:ℤ)^(m+1) by
        exact_mod_cast (Nat.lt_two_pow_self (n:=m+1)).le)
    | succ k => simp [kernel, show ¬ 0 ≤ Int.negSucc (k+1)+1 by omega]

private def remShift (r : Fin 50) : ℤ := offset ⟨2*r.val, by omega⟩

private def mix : ℕ → (ℤ → ℤ) → ℤ → ℤ
  | 0, f, t => f t
  | w+1, f, t => ∑ r : Fin 50, mix w f (t-remShift r)

private theorem mix_add_shift (w : ℕ) (f : ℤ → ℤ) (t : ℤ) :
    mix w (fun x => f x + f (x-1)) t = mix w f t + mix w f (t-1) := by
  induction w generalizing t with
  | zero => rfl
  | succ w ih =>
    simp only [mix, ih, sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro r _
    rw [sub_right_comm]

private lemma offset_split (r : Fin 50) (b : Fin 2) :
    offset (finProdFinEquiv (r,b)) = remShift r + b.val := by
  unfold remShift offset
  change (((b.val+2*r.val)%10 : ℕ) : ℤ) - (((b.val+2*r.val)/10 : ℕ) : ℤ) =
    (((2*r.val)%10 : ℕ) : ℤ) - (((2*r.val)/10 : ℕ) : ℤ) + b.val
  have := b.isLt
  omega

private theorem factor_block (w : ℕ) (t : ℤ) :
    (blockCount w 0 t : ℤ) = mix w (kernel w) t := by
  induction w generalizing t with
  | zero =>
    rw [blockCount_zero]
    simp only [score, Nat.digits_zero, OMA.S_oeis_a061871.altSum, mix]
    by_cases ht : t = 0
    · simp [ht, kernel]
    · by_cases h : 0 ≤ t
      · simp [kernel, h, Ne.symm ht, Nat.choose_eq_zero_of_lt (show 0 < t.toNat by omega)]
      · simp [kernel, h, Ne.symm ht]
  | succ w ih =>
    rw [blockCount_step, Nat.cast_sum, ← (finProdFinEquiv : Fin 50 × Fin 2 ≃ Fin 100).sum_comp
      (fun d => (blockCount w 0 (t-offset d) : ℤ)), Fintype.sum_prod_type]
    conv_rhs => rw [mix]
    apply sum_congr rfl
    intro r _
    simp only [Fin.sum_univ_two, offset_split, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, add_zero, ih]
    rw [show kernel (w+1) = fun j => kernel w j + kernel w (j-1) by funext j; exact kernel_step w j,
      mix_add_shift, sub_add_eq_sub_sub]

private theorem mix_delta (w : ℕ) (f : ℤ → ℤ) (a B : ℤ) (ha : 0 ≤ a)
    (h : ∀ j, a * |f (j+1) - f j| ≤ B) (t : ℤ) :
    a * |mix w f (t+1) - mix w f t| ≤ 50^w * B := by
  induction w generalizing t with
  | zero => simpa [mix] using h t
  | succ w ih =>
    simp only [mix, ← sum_sub_distrib]
    calc
      _ ≤ a * ∑ r : Fin 50, |mix w f (t+1-remShift r) - mix w f (t-remShift r)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ha
      _ ≤ ∑ _r : Fin 50, 50^w * B := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro r _
        simpa [show t+1-remShift r = (t-remShift r)+1 by ring] using ih (t-remShift r)
      _ = _ := by simp [pow_succ]; ring

/-- The sign changes between adjacent digit-sum counts are smoothed by one fair bit per pair. -/
theorem block_difference (w : ℕ) (t : ℤ) :
    ((w:ℤ)+1) * |(blockCount w 0 (t+1) : ℤ) - blockCount w 0 t| ≤ 2 * (100:ℤ)^w := by
  simp only [factor_block]
  have h := mix_delta w (kernel w) (w+1) (2^(w+1)) (by positivity) (kernel_delta w) t
  convert h using 1
  rw [pow_succ]
  rw [show (100:ℤ)=50*2 by decide, mul_pow]
  ring
end A061871

namespace A061871
open Finset Filter
open scoped Topology
noncomputable def mass (w : ℕ) (j : ℤ) : ℝ := (blockCount w 0 j : ℝ) / 100^w

theorem mass_lip (w : ℕ) (j : ℤ) :
    |mass w (j+1)-mass w j| ≤ 2/((w:ℝ)+1) := by
  have h : ((w:ℝ)+1) * |(blockCount w 0 (j+1) : ℝ) - blockCount w 0 j| ≤ 2*100^w := by
    exact_mod_cast block_difference w j
  rw [mass, mass, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (100:ℝ)^w),
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem mass_walk (w k : ℕ) (j : ℤ) :
    |mass w (j+k)-mass w j| ≤ k * (2/((w:ℝ)+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ |mass w ((j+k)+1) - mass w (j+k)| + |mass w (j+k)-mass w j| := by
        simpa [Nat.cast_succ, add_assoc] using
          abs_sub_le (mass w (j+k+1)) (mass w (j+k)) (mass w j)
      _ ≤ _ := by have hb := mass_lip w (j+k); push_cast; linarith

noncomputable def width (w : ℕ) (h : ℝ) : ℕ := ⌊h * Real.sqrt w⌋₊ + 1
noncomputable def window (w : ℕ) (h : ℝ) : ℝ :=
  ∑ k ∈ range (width w h), mass w k

theorem scaled_window_error (w : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    |Real.sqrt w * window w h / width w h - Real.sqrt w * mass w 0| ≤ 2*h := by
  have hp : 0 < (width w h : ℝ) := by unfold width; positivity
  rw [show Real.sqrt w * window w h / (width w h : ℝ) - Real.sqrt w * mass w 0 =
      (Real.sqrt w * window w h - (width w h : ℝ)*(Real.sqrt w*mass w 0))/(width w h : ℝ) by
        field_simp, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have hid : Real.sqrt w * window w h - (width w h : ℝ)*(Real.sqrt w*mass w 0) =
      ∑ k ∈ range (width w h), Real.sqrt w * (mass w k - mass w 0) := by
    simp [window, mul_sub, sum_sub_distrib, mul_sum]
  rw [hid]
  calc
    _ ≤ ∑ k ∈ range (width w h), |Real.sqrt w * (mass w k - mass w 0)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range (width w h), 2*h := by
      apply sum_le_sum
      intro k hk
      have hw := mass_walk w k 0
      simp only [zero_add] at hw
      have hk' : (k:ℝ) ≤ h*Real.sqrt w := by
        have hnat : k ≤ ⌊h * Real.sqrt w⌋₊ := by
          simpa [width, Nat.lt_succ_iff] using mem_range.mp hk
        exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc
        _ ≤ Real.sqrt w * (k*(2/((w:ℝ)+1))) := by gcongr
        _ ≤ Real.sqrt w * ((h * Real.sqrt w)*(2/((w:ℝ)+1))) := by gcongr
        _ = 2*h*w/((w:ℝ)+1) := by
          have hs := Real.sq_sqrt (Nat.cast_nonneg w)
          calc
            _ = 2*h*(Real.sqrt (w:ℝ))^2/((w:ℝ)+1) := by ring
            _ = _ := by rw [hs]
        _ ≤ 2*h := by rw [div_le_iff₀ (by positivity)]; nlinarith
    _ = _ := by simp [mul_comm]

end A061871
namespace A061871
open Filter
open scoped Topology

theorem width_asymptotic {h : ℝ} (hh : 0 < h) :
    Tendsto (fun w : ℕ => (width w h : ℝ) / Real.sqrt w) atTop (𝓝 h) := by
  have hInf : Tendsto (fun w : ℕ => Real.sqrt (w:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hInv := tendsto_inv_atTop_zero.comp hInf
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => h)
    (h := fun w : ℕ => h+(Real.sqrt (w:ℝ))⁻¹) tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add hInv)
  · filter_upwards [eventually_ge_atTop 1] with w hw
    have hs : 0 < Real.sqrt (w:ℝ) := by positivity
    rw [le_div_iff₀ hs]
    simpa [width] using (Nat.lt_floor_add_one (h*Real.sqrt w)).le
  · filter_upwards [eventually_ge_atTop 1] with w hw
    have hs : 0 < Real.sqrt (w:ℝ) := by positivity
    rw [div_le_iff₀ hs, add_mul, inv_mul_cancel₀ hs.ne']
    simpa [width] using add_le_add_right (Nat.floor_le (show 0 ≤ h*Real.sqrt w by positivity)) 1

/-- Shrink a Gaussian-scale interval after taking its large-width limit. -/
theorem local_from_windows (G : ℝ → ℝ) (c : ℝ)
    (hwindow : ∀ h, 0 < h → Tendsto (fun w => window w h) atTop (𝓝 (G h)))
    (hdensity : Tendsto (fun h => G h / h) (𝓝[>] (0:ℝ)) (𝓝 c)) :
    Tendsto (fun w : ℕ => Real.sqrt (w:ℝ)*mass w 0) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have near := (Metric.tendsto_nhds.mp hdensity) (ε/3) (by positivity)
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < ε/6 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  have pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h, hpos, hs, hnear⟩ := (pos.and (hsmall.and near)).exists
  change 0 < h at hpos
  have hw := (hwindow h hpos).div (width_asymptotic hpos) hpos.ne'
  have hm := (Metric.tendsto_nhds.mp hw) (ε/3) (by positivity)
  filter_upwards [hm] with w hw
  rw [Real.dist_eq] at hnear hw ⊢
  have herr := scaled_window_error w hpos.le
  have ha : window w h / ((width w h:ℝ)/Real.sqrt w) =
      Real.sqrt w * window w h / width w h := by rw [div_div_eq_mul_div]; ring
  change |window w h / ((width w h:ℝ) / Real.sqrt w) - G h / h| < ε/3 at hw
  rw [ha] at hw
  rw [abs_le] at herr
  rw [abs_lt] at hw hnear ⊢
  constructor <;> linarith
end A061871
namespace A061871
open Finset
def wordScore {w : ℕ} (f : Fin w → Fin 100) : ℤ := ∑ i, offset (f i)

theorem word_count (w : ℕ) (j : ℤ) :
    (∑ f : Fin w → Fin 100, if wordScore f = j then (1:ℕ) else 0) = blockCount w 0 j := by
  induction w generalizing j with
  | zero =>
    simp [blockCount_zero, wordScore, score, OMA.S_oeis_a061871.altSum]
  | succ w ih =>
    rw [blockCount_step, ← (Fin.consEquiv (fun _ : Fin (w+1) => Fin 100)).sum_comp
      (fun f => if wordScore f = j then (1:ℕ) else 0), Fintype.sum_prod_type]
    apply sum_congr rfl
    intro d _
    rw [← ih]
    apply sum_congr rfl
    intro f _
    change (if wordScore (Fin.cons d f) = j then 1 else 0) = _
    simp only [wordScore, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    apply if_congr _ rfl rfl
    omega

theorem window_words (w : ℕ) (h : ℝ) :
    window w h = (∑ f : Fin w → Fin 100,
      if 0 ≤ wordScore f ∧ wordScore f < (width w h : ℤ) then (1:ℝ) else 0) / 100^w := by
  unfold window mass
  rw [← sum_div]
  congr 1
  simp only [← word_count, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  by_cases hh : 0 ≤ wordScore f ∧ wordScore f < width w h
  · rw [if_pos hh, sum_eq_single (wordScore f).toNat]
    · simp [Int.toNat_of_nonneg hh.1]
    · intro b hb hne
      rw [if_neg (by intro he; apply hne; rw [he]; simp)]
    · intro hout
      exact (hout (mem_range.mpr (by omega))).elim
  · rw [if_neg hh]
    apply sum_eq_zero
    intro b hb
    have := mem_range.mp hb
    exact if_neg (by omega)
end A061871

namespace A061871
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
noncomputable section
private abbrev digitMeasure := (PMF.uniformOfFintype (Fin 100)).toMeasure
private def sigma : ℝ := Real.sqrt (33/2)
private lemma sigma_pos : 0 < sigma := Real.sqrt_pos.2 (by norm_num)
private lemma sigma_sq : sigma^2 = 33/2 := Real.sq_sqrt (by norm_num)
private def stdDigit (d : Fin 100) : ℝ := offset d / sigma
private def stdWord {w : ℕ} (f : Fin w → Fin 100) : ℝ :=
  (Real.sqrt w)⁻¹ * ∑ i, stdDigit (f i)

private abbrev wordMeasure (w : ℕ) := (PMF.uniformOfFintype (Fin w → Fin 100)).toMeasure
private def scaledLaw (w : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(wordMeasure w).map stdWord, Measure.isProbabilityMeasure_map
    (Measurable.of_discrete.aemeasurable (f := @stdWord w))⟩

set_option maxRecDepth 8000 in
private theorem digit_moments :
    (∫ d, stdDigit d ∂digitMeasure) = 0 ∧
    (∫ d, (stdDigit d)^2 ∂digitMeasure) = 1 := by
  have h₁ : ∑ d : Fin 100, offset d = 0 := by decide
  have h₂ : ∑ d : Fin 100, (offset d)^2 = 1650 := by decide
  have hr₁ : ∑ d : Fin 100, (offset d : ℝ) = 0 := by exact_mod_cast h₁
  have hr₂ : ∑ d : Fin 100, (offset d : ℝ)^2 = 1650 := by exact_mod_cast h₂
  simp only [PMF.integral_eq_sum, PMF.uniformOfFintype_apply, Fintype.card_fin,
    ENNReal.toReal_inv, smul_eq_mul, stdDigit, ← mul_sum,
    ← sum_div, div_pow, hr₁, hr₂, sigma_sq]
  norm_num

private theorem char_uniform {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) (t : ℝ) :
    charFun ((PMF.uniformOfFintype α).toMeasure.map f) t =
      (∑ x, Complex.exp ((t:ℂ) * (f x:ℝ) * Complex.I)) / (Fintype.card α : ℂ) := by
  rw [charFun_apply_real, integral_map (Measurable.of_discrete.aemeasurable) (by fun_prop),
    PMF.integral_eq_sum]
  simp [PMF.uniformOfFintype_apply, Complex.real_smul, div_eq_inv_mul, ← mul_sum]

private theorem char_scaled (w : ℕ) (t : ℝ) :
    charFun (scaledLaw w) t = (charFun (digitMeasure.map stdDigit) ((Real.sqrt w)⁻¹*t))^w := by
  change charFun ((wordMeasure w).map stdWord) t = _
  rw [char_uniform, char_uniform, div_pow]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  rw [Finset.sum_pow']
  simp only [Fintype.piFinset_univ]
  apply sum_congr rfl
  intro f _
  rw [← Complex.exp_sum]
  congr 1
  simp only [stdWord, Complex.ofReal_mul, Complex.ofReal_sum, ← mul_sum, ← sum_mul]
  ring

private theorem gaussian_convergence :
    Tendsto scaledLaw atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  simp only [char_scaled]
  have h := tendsto_charFun_inv_sqrt_mul_pow (P := digitMeasure) (X := stdDigit)
    Measurable.of_discrete.aemeasurable digit_moments.1 digit_moments.2 t
  simpa [charFun_gaussianReal, neg_div] using h
end
end A061871
namespace A061871
open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped Topology
noncomputable section

private theorem stdWord_eq {w : ℕ} (f : Fin w → Fin 100) :
    stdWord f = (wordScore f : ℝ)/(Real.sqrt w * sigma) := by
  simp [stdWord, stdDigit, wordScore, ← sum_mul, div_eq_mul_inv]
  ring

private theorem window_event {h : ℝ} (hh : 0 < h) {w : ℕ} (hw : 0 < w) (f : Fin w → Fin 100) :
    stdWord f ∈ Set.Icc 0 (h / sigma) ↔ 0 ≤ wordScore f ∧ wordScore f < width w h := by
  have hs := sigma_pos
  have hr : 0 < Real.sqrt (w:ℝ) := by positivity
  rw [stdWord_eq, Set.mem_Icc, le_div_iff₀ (mul_pos hr hs), div_le_div_iff₀ (mul_pos hr hs) hs,
    zero_mul, show h * (√(w:ℝ)*sigma) = (h*√(w:ℝ))*sigma by ring,
    mul_le_mul_iff_left₀ hs]
  norm_cast
  by_cases hn : 0 ≤ wordScore f
  · have hfloor := Nat.le_floor_iff (a:=h*√(w:ℝ)) (n:=(wordScore f).toNat) (by positivity)
    rw [show (((wordScore f).toNat : ℕ) : ℝ) = wordScore f by exact_mod_cast Int.toNat_of_nonneg hn] at hfloor
    simp only [hn, true_and, ← hfloor, width]
    omega
  · simp [hn]

private def gaussianWindow (h : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Icc 0 (h/sigma))

private theorem gaussian_windows (h : ℝ) (hh : 0 < h) :
    Tendsto (fun w => window w h) atTop (𝓝 (gaussianWindow h)) := by
  classical
  have hs := sigma_pos
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hb : (gaussianReal 0 1) (frontier (Set.Icc 0 (h/sigma))) = 0 := by
    rw [frontier_Icc (by positivity)]
    exact ((Set.countable_singleton _).insert _).measure_zero _
  have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' gaussian_convergence hb
  have ht := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Set.Icc 0 (h/sigma)))).comp hp
  apply ht.congr' (f₂ := fun w => window w h)
  filter_upwards [eventually_ge_atTop 1] with w hw
  change (((wordMeasure w).map stdWord) (Set.Icc 0 (h/sigma))).toReal = _
  rw [Measure.map_apply Measurable.of_discrete measurableSet_Icc,
    PMF.toMeasure_uniformOfFintype_apply _ (Measurable.of_discrete measurableSet_Icc), window_words]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  rw [Fintype.card_subtype]
  simp [Finset.sum_boole, window_event hh (by omega : 0 < w)]

end
end A061871
namespace A061871
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

def centralDensity : ℝ := gaussianPDFReal 0 1 0 / sigma
theorem centralDensity_pos : 0 < centralDensity :=
  div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) sigma_pos

private theorem gaussian_density :
    Tendsto (fun h => gaussianWindow h / h) (𝓝[>] (0:ℝ)) (𝓝 centralDensity) := by
  let f := gaussianPDFReal 0 1
  have hcont : Continuous f := by unfold f gaussianPDFReal; fun_prop
  have hf : HasDerivAt (fun u => ∫ x in (0:ℝ)..u, f x) (f 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hg : HasDerivAt (fun u : ℝ => ∫ x in (0:ℝ)..(u/sigma), f x) (f 0/sigma) 0 := by
    have h := (hasDerivAt_id (0:ℝ)).div_const sigma
    have hf' : HasDerivAt (fun u => ∫ x in (0:ℝ)..u, f x) (f 0) (0/sigma) := by simpa using hf
    simpa [Function.comp_def, div_eq_mul_inv] using hf'.comp 0 h
  apply hg.tendsto_slope_zero_right.congr'
  filter_upwards [show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin] with h hh
  have hh' := (div_pos hh sigma_pos).le
  simp only [zero_add, zero_div, intervalIntegral.integral_same, sub_zero, smul_eq_mul]
  rw [gaussianWindow, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg _ _ x)),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hh']
  ring

theorem center_limit : Tendsto (fun w : ℕ => Real.sqrt (w:ℝ)*mass w 0) atTop (𝓝 centralDensity) :=
  local_from_windows gaussianWindow centralDensity gaussian_windows gaussian_density
end
end A061871
namespace A061871
open Finset Filter
open scoped Topology
noncomputable section

theorem shifted_center_limit (j : ℤ) : Tendsto (fun w : ℕ => Real.sqrt (w:ℝ)*mass w j) atTop
    (𝓝 centralDensity) := by
  have hw (w : ℕ) : |mass w j-mass w 0| ≤ (j.natAbs:ℝ)*(2/((w:ℝ)+1)) := by
    cases j with
    | ofNat k => simpa using mass_walk w k 0
    | negSucc k =>
      have ha := mass_walk w (k+1) (Int.negSucc k)
      rw [show Int.negSucc k + ((k+1 : ℕ):ℤ) = 0 by omega, abs_sub_comm] at ha
      simpa using ha
  have hInv := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hd : Tendsto (fun w : ℕ => Real.sqrt (w:ℝ)*(mass w j-mass w 0)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun w : ℕ => (2*j.natAbs:ℝ) * (Real.sqrt (w:ℝ))⁻¹)
    · filter_upwards [eventually_ge_atTop 1] with w hwpos
      have hs : 0 < Real.sqrt (w:ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs]
      calc
        _ ≤ Real.sqrt w * (j.natAbs * (2/((w:ℝ)+1))) :=
          mul_le_mul_of_nonneg_left (hw _) hs.le
        _ ≤ _ := by
          rw [← div_eq_mul_inv]
          field_simp
          nlinarith [(Nat.cast_nonneg j.natAbs : 0 ≤ (j.natAbs:ℝ)),
            congrArg (fun r : ℝ => r * (j.natAbs:ℝ)) (Real.sq_sqrt (Nat.cast_nonneg w))]
    · simpa using hInv.const_mul (2*j.natAbs:ℝ)
  simpa [mul_sub] using hd.add center_limit

def countBelow (N : ℕ) : ℕ :=
  ∑ n ∈ range N, if |score n| = 2 then 1 else 0

theorem count_grid (p w : ℕ) : countBelow (p*100^w) =
    ∑ i : Fin p, (blockCount w i 2 + blockCount w i (-2)) := by
  unfold countBelow
  rw [← Fin.sum_univ_eq_sum_range, ← (finProdFinEquiv :
    Fin p × Fin (100^w) ≃ Fin (p*100^w)).sum_comp
      (fun k => if |score k.val| = 2 then (1:ℕ) else 0), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [blockCount, tally, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  change (if |score (k.val+100^w*i.val)| = 2 then 1 else 0) = _
  rw [show k.val+100^w*i.val = i.val*100^w+k.val by ring]
  rw [abs_eq_max_neg]
  split_ifs <;> omega

theorem grid_limit (p : ℕ) :
    Tendsto (fun w : ℕ => Real.sqrt (w:ℝ) * (countBelow (p*100^w) : ℝ) / 100^w)
      atTop (𝓝 (p*(2*centralDensity))) := by
  have ht : Tendsto (fun w : ℕ => ∑ i : Fin p,
      (Real.sqrt (w:ℝ)*mass w (2-score i) + Real.sqrt w*mass w (-2-score i))) atTop
      (𝓝 (∑ _i : Fin p, (centralDensity+centralDensity))) := by
    exact tendsto_finsetSum _ (fun i _ => (shifted_center_limit _).add (shifted_center_limit _))
  convert ht using 1
  · funext w
    simp only [count_grid, Nat.cast_sum, Nat.cast_add, Finset.mul_sum, Finset.sum_div,
      mass, ← mul_div_assoc, ← add_div, ← mul_add]
    apply sum_congr rfl
    intro i _
    rw [blockCount_shift w i 2, blockCount_shift w i (-2)]
  · simp [two_mul, mul_add]

end
end A061871
open Filter
open scoped Topology

namespace A061871
/-- Monotonicity transfers the grid asymptotic to all integer cutoffs. -/
theorem interpolate_grid (F : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hm : Monotone F)
    (hg : ∀ p : ℕ, 0 < p →
      Tendsto (fun w : ℕ => F (p*100^w) / (100:ℝ)^w) atTop (𝓝 (c*p))) :
    Tendsto (fun n : ℕ => F n / n) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt ((c+1)/ε)
  have hMpos : 0 < M := by
    exact_mod_cast (lt_trans (by positivity : 0 < (c+1)/ε) hM)
  have hMε := (div_lt_iff₀ hε).mp hM
  have hev : ∀ᶠ w : ℕ in atTop, ∀ p : Fin (100*M+1), 0 < p.val →
      |F (p.val*100^w)/(100:ℝ)^w - c*p.val| < 1 := by
    rw [Filter.eventually_all]
    intro p
    by_cases hp : 0 < p.val
    · filter_upwards [(Metric.tendsto_nhds.mp (hg _ hp)) 1 one_pos] with w hw _
      exact hw
    · exact Eventually.of_forall (fun _ hp' => (hp hp').elim)
  obtain ⟨W,hW⟩ := eventually_atTop.1 hev
  filter_upwards [eventually_ge_atTop (100^W*M)] with n hn
  let w := Nat.log 100 (n/M)
  let D := 100^w
  have hD : 0 < D := by dsimp [D]; positivity
  have hq : 100^W ≤ n/M := (Nat.le_div_iff_mul_le hMpos).mpr hn
  have hqpos : 0 < n/M := lt_of_lt_of_le (by positivity) hq
  have hw : W ≤ w := Nat.le_log_of_pow_le (by decide) hq
  have hlo : D*M ≤ n := (Nat.le_div_iff_mul_le hMpos).mp (Nat.pow_log_le_self 100 hqpos.ne')
  have hhi : n < 100*D*M := by
    apply (Nat.div_lt_iff_lt_mul hMpos).mp
    simpa [D,w,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 100) (n/M)
  let p := n/D
  have hp : M ≤ p := (Nat.le_div_iff_mul_le hD).mpr (by simpa [Nat.mul_comm] using hlo)
  have hp' : p < 100*M := (Nat.div_lt_iff_lt_mul hD).mpr (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hhi)
  have hnlo : p*D ≤ n := Nat.div_mul_le_self _ _
  have hnhi : n < (p+1)*D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self p)
  have hmlo := hm hnlo
  have hmhi := hm hnhi.le
  have lo := hW w hw ⟨p,by omega⟩ (by change 0 < p; omega)
  have hi := hW w hw ⟨p+1,by omega⟩ (by change 0 < p+1; omega)
  have dval : (D:ℝ) = (100:ℝ)^w := by simp [D]
  change |F (p*D)/(100:ℝ)^w - c*p| < 1 at lo
  change |F ((p+1)*D)/(100:ℝ)^w - c*((p+1:ℕ):ℝ)| < 1 at hi
  rw [← dval,abs_lt] at lo hi
  have dpos : 0 < (D:ℝ) := by exact_mod_cast hD
  have npos : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (Nat.mul_pos hD hMpos) hlo)
  have hlo' : (p:ℝ)*D ≤ n := by exact_mod_cast hnlo
  have hhi' : (n:ℝ) ≤ ((p:ℝ)+1)*D := by exact_mod_cast hnhi.le
  have hMD : (M:ℝ)*D ≤ n := by exact_mod_cast (by simpa [Nat.mul_comm] using hlo : M*D ≤ n)
  have hE : (c+1)*(D:ℝ) < ε*n := calc
    _ < ((M:ℝ)*ε)*D := mul_lt_mul_of_pos_right hMε dpos
    _ = ε*((M:ℝ)*D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hMD hε.le
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ npos, div_lt_iff₀ npos]
  have h₁ := (lt_div_iff₀ dpos).mp (show c*p-1 < F (p*D)/D by linarith [lo.1])
  have h₂ := (div_lt_iff₀ dpos).mp (show F ((p+1)*D)/D < c*((p:ℝ)+1)+1 by push_cast at hi; linarith [hi.2])
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hlo' hc, mul_le_mul_of_nonneg_left hhi' hc]
end A061871
namespace A061871
open Filter Finset
open scoped Topology
noncomputable section
def rate : ℝ := (2*centralDensity) * Real.sqrt (Real.log 100)
theorem rate_pos : 0 < rate := by
  have := centralDensity_pos
  have : 0 < Real.log 100 := Real.log_pos (by norm_num)
  unfold rate
  positivity

private theorem log_grid (p : ℕ) (hp : 0 < p) :
    Tendsto (fun w : ℕ => Real.sqrt (Real.log ((p*100^w:ℕ):ℝ)) / Real.sqrt w)
      atTop (𝓝 (Real.sqrt (Real.log 100))) := by
  have hz : Tendsto (fun w : ℕ => Real.log p / (w:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := (hz.add (tendsto_const_nhds (x := Real.log 100))).sqrt
  apply (show Tendsto _ _ (𝓝 (Real.sqrt (Real.log 100))) by simpa using ht).congr'
  filter_upwards [eventually_ge_atTop 1] with w hw
  rw [← Real.sqrt_div (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p*100^w from
    Nat.mul_pos hp (by positivity : 0 < 100^w))))]
  congr 1
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  field_simp

private theorem count_mono : Monotone countBelow := by
  intro a b hab
  exact sum_le_sum_of_subset (range_mono hab)

/-- The counting asymptotic for arbitrary positive cutoffs. -/
theorem counting_limit : Tendsto (fun n : ℕ => (countBelow n : ℝ)*Real.sqrt (Real.log n)/n)
    atTop (𝓝 rate) := by
  apply interpolate_grid _ _ rate_pos.le
  · intro m n hmn
    dsimp
    by_cases hm : m=0
    · simp [hm, countBelow]
      positivity
    · apply mul_le_mul (Nat.cast_le.mpr (count_mono hmn)) _ (Real.sqrt_nonneg _) (by positivity)
      exact Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by exact_mod_cast hmn))
  · intro p hp
    have h := (grid_limit p).mul (log_grid p hp)
    rw [show rate * p = (p * (2 * centralDensity)) * Real.sqrt (Real.log 100) by unfold rate; ring]
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hs : 0 < Real.sqrt (w:ℝ) := by positivity
    field_simp
end
end A061871
namespace A061871
open Filter Finset OMA.S_oeis_a061871
open scoped Topology
noncomputable section
private def rankAt (n : ℕ) : ℝ := (countBelow n : ℝ)+1
private theorem rank_pos (n : ℕ) : 0 < rankAt n := by unfold rankAt; positivity

private theorem rank_limit :
    Tendsto (fun n : ℕ => rankAt n * Real.sqrt (Real.log n) / n) atTop (𝓝 rate) := by
  have hInv := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hsmall : Tendsto (fun n : ℕ => Real.sqrt (Real.log n)/(n:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ hInv
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n:ℝ) := by positivity
    have hs : 0 < Real.sqrt (n:ℝ) := by positivity
    change Real.sqrt (Real.log n)/(n:ℝ) ≤ (Real.sqrt (n:ℝ))⁻¹
    rw [← one_div, div_le_div_iff₀ hn' hs, one_mul]
    calc
      _ ≤ Real.sqrt (n:ℝ) * Real.sqrt n := by
        apply mul_le_mul_of_nonneg_right _ hs.le
        exact Real.sqrt_le_sqrt (Real.log_le_self hn'.le)
      _ = _ := Real.mul_self_sqrt hn'.le
  convert counting_limit.add hsmall using 1
  · funext n; unfold rankAt; ring
  · simp

private theorem log_rank_limit :
    Tendsto (fun n : ℕ => Real.log (rankAt n)/Real.log n) atTop (𝓝 1) := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlog := (rank_limit.log rate_pos.ne').div_atTop hL
  have hloglog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have h := (hlog.sub (hloglog.div_const 2)).add (tendsto_const_nhds (x:=(1:ℝ)))
  rw [show (0:ℝ)-0/2+1 = 1 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  change Real.log (rankAt n*√(Real.log n)/n)/Real.log n -
    Real.log (Real.log n)/Real.log n/2 + 1 = _
  rw [Real.log_div (mul_pos (rank_pos n) (Real.sqrt_pos.2 hl)).ne' hn'.ne', Real.log_mul (rank_pos n).ne' (by positivity),
    Real.log_sqrt hl.le]
  field_simp
  ring

private theorem countBelow_eq (n : ℕ) [DecidablePred IsTerm] : countBelow n = Nat.count IsTerm n := by
  simp [countBelow, Nat.count_eq_card_filter_range, ← isTerm_iff]

private theorem infiniteTerms : (Set.ofPred IsTerm).Infinite := by
  let f (n : ℕ) := 2*100^n
  have h : StrictMono f := strictMono_nat_of_lt_succ (fun n => by
    dsimp [f]
    rw [pow_succ]
    have : 0 < (100:ℕ)^n := by positivity
    omega)
  apply (Set.infinite_range_of_injective h.injective).mono
  rintro _ ⟨n,rfl⟩
  change IsTerm (f n)
  rw [isTerm_iff]
  suffices score (f n) = 2 by simp [this]
  induction n with
  | zero => decide
  | succ n ih =>
    have he : f (n+1) = (0 : Fin 100).val + 100*f n := by simp [f,pow_succ]; ring
    rw [he, score_pair, ih]; decide

/-- The rank of a sequence term is exactly its index. Taking logarithms preserves the leading scale. -/
theorem inverse_limit : ∃ k : ℝ, 0 < k ∧ Tendsto
    (fun n : ℕ => (a n:ℝ)/(k*n*Real.sqrt (Real.log n))) atTop (𝓝 1) := by
  classical
  have ha : Tendsto a atTop atTop := by
    apply (Nat.nth_strictMono infiniteTerms).tendsto_atTop.comp
    exact tendsto_atTop.2 (fun b => (eventually_ge_atTop (b+1)).mono (fun n hn => by omega))
  have he : ∀ᶠ n : ℕ in atTop, rankAt (a n) = (n:ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [rankAt, countBelow_eq, a, Nat.count_nth_of_infinite infiniteTerms]
    exact_mod_cast (show n-1+1=n by omega)
  have h₁ := (rank_limit.comp ha).inv₀ rate_pos.ne'
  have h₂ := (log_rank_limit.comp ha).sqrt
  have h₃ := h₁.div h₂ (by norm_num)
  refine ⟨rate⁻¹, inv_pos.mpr rate_pos, ?_⟩
  have h₄ := h₃.div_const (rate⁻¹)
  rw [Real.sqrt_one, div_one, div_self (inv_ne_zero rate_pos.ne')] at h₄
  apply h₄.congr'
  filter_upwards [he, ha.eventually_ge_atTop 2, eventually_ge_atTop 2] with n hn hA hN
  have hAn : 0 < (a n:ℝ) := by positivity
  have hl : 0 < Real.log (a n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a n by omega))
  change (rankAt (a n)*√(Real.log (a n:ℝ))/(a n:ℝ))⁻¹ /
    √(Real.log (rankAt (a n))/Real.log (a n:ℝ)) / rate⁻¹ = _
  rw [hn, Real.sqrt_div (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))]
  field_simp [rate_pos.ne', (Real.sqrt_pos.2 hl).ne']
end
end A061871

theorem OMA.solution : type_of% @OMA.S_oeis_a061871.main := A061871.inverse_limit
