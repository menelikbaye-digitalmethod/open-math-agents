import OMAStatements.S_mo_121148

open Complex Filter Set MeasureTheory
open scoped Topology Interval

namespace OMA.Mo121148

noncomputable abbrev p (n : ℕ) : ℕ := Nat.nth Nat.Prime n

lemma p_mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma p_two (n : ℕ) : 2 ≤ p n := Nat.add_two_le_nth_prime n |>.trans' (by omega)

noncomputable def l (n : ℕ) : ℝ := Real.log (p n)

lemma l_pos (n : ℕ) : 0 < l n := Real.log_pos (by
  have := p_two n
  simpa using (show 1 < (p n : ℕ) by omega : 1 < (p n : ℕ)))

lemma l_mono : StrictMono l := by
  intro i j h
  exact Real.log_lt_log (by exact_mod_cast (Nat.zero_lt_of_lt (show 1 < p i from by
    have := p_two i; omega))) (by exact_mod_cast p_mono h)

noncomputable def factor (s : ℂ) (x : ℝ) : ℂ := 1 - Complex.exp (-s * x)

lemma norm_exp_bound {s : ℂ} {x : ℝ} (hs : 0 < s.re) (hx : 0 < x) :
    ‖Complex.exp (-s * x)‖ < 1 := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.neg_re, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs) hx

lemma factor_slit {s : ℂ} {x : ℝ} (hs : 0 < s.re) (hx : 0 < x) :
    factor s x ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_of_norm_lt_one (z := -Complex.exp (-s * x))
    (by simpa using norm_exp_bound hs hx)

lemma factor_ne {s : ℂ} {x : ℝ} (hs : 0 < s.re) (hx : 0 < x) : factor s x ≠ 0 :=
  Complex.slitPlane_ne_zero (factor_slit hs hx)

noncomputable def g (s : ℂ) (x : ℝ) : ℂ := Complex.log (factor s x)

noncomputable def ker (s : ℂ) (x : ℝ) : ℂ := s * Complex.exp (-s * x) / factor s x

lemma g_hasDerivAt {s : ℂ} {x : ℝ} (hs : 0 < s.re) (hx : 0 < x) :
    HasDerivAt (g s) (ker s x) x := by
  have he := ((Complex.hasDerivAt_exp (-s * (x : ℂ))).comp (x : ℂ)
    ((hasDerivAt_id (x : ℂ)).const_mul (-s))).comp_ofReal
  have hf : HasDerivAt (factor s) (s * Complex.exp (-s * x)) x := by
    convert he.const_sub (1 : ℂ) using 1 <;> try rfl
    simp [mul_comm]
  convert (Complex.hasDerivAt_log (factor_slit hs hx)).scomp x hf using 1
  all_goals rfl

lemma ker_continuousOn {s : ℂ} (hs : 0 < s.re) :
    ContinuousOn (ker s) (Ioi (0 : ℝ)) := by
  unfold ker
  refine ContinuousOn.div (by fun_prop) (by unfold factor; fun_prop) ?_
  exact fun _ hx => factor_ne hs hx

lemma g_sub_integral {s : ℂ} {u v : ℝ} (hs : 0 < s.re) (hu : 0 < u) (huv : u ≤ v) :
    g s v - g s u = ∫ x in u..v, ker s x := by
  have hsub : [[u, v]] ⊆ Ioi 0 := by
    rw [uIcc_of_le huv]
    exact fun _ hx => hu.trans_le hx.1
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hx => g_hasDerivAt hs (hsub hx))
    ((ker_continuousOn hs).mono hsub |>.intervalIntegrable)

noncomputable def pair (k j : ℕ) (s : ℂ) : ℂ :=
  g s (l (2*j+k+1)) - g s (l (2*j+k))

noncomputable def logProd (k : ℕ) (s : ℂ) : ℂ := ∑' j, pair k j s

lemma pair_diff (k j : ℕ) {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (pair k j) s := by
  unfold pair g factor
  apply DifferentiableAt.sub
  all_goals
    apply DifferentiableAt.clog
    · fun_prop
    · exact factor_slit hs (l_pos _)

lemma norm_ker_le {d B : ℝ} {s : ℂ} {x : ℝ} (hd : 0 < d) (hs : d ≤ s.re)
    (hB : ‖s‖ ≤ B) (hx : l 0 ≤ x) :
    ‖ker s x‖ ≤ (B / (1 - Real.exp (-d * l 0))) * Real.exp (-d * x) := by
  have hx' := (l_pos 0).trans_le hx
  have hnorm : ‖Complex.exp (-s * x)‖ ≤ Real.exp (-d * x) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.neg_re]
    gcongr
  have hlim : Real.exp (-d * x) ≤ Real.exp (-d * l 0) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hd.le))
  have hd' : 0 < 1 - Real.exp (-d * l 0) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [l_pos 0]))
  have hfac : 1 - Real.exp (-d * l 0) ≤ ‖factor s x‖ := by
    calc
      _ ≤ ‖(1 : ℂ)‖ - ‖Complex.exp (-s * x)‖ := by
        rw [norm_one]
        linarith [hnorm.trans hlim]
      _ ≤ _ := norm_sub_norm_le _ _
  rw [ker, norm_div, norm_mul]
  calc
    _ ≤ B * Real.exp (-d * x) / (1 - Real.exp (-d * l 0)) :=
      div_le_div₀ (mul_nonneg ((norm_nonneg s).trans hB) (Real.exp_nonneg _))
        (mul_le_mul hB hnorm (norm_nonneg _) (le_trans (norm_nonneg s) hB))
        hd' hfac
    _ = _ := by ring

lemma pair_bound {d B : ℝ} {s : ℂ} (hd : 0 < d) (hs : d ≤ s.re)
    (hB : ‖s‖ ≤ B) (k j : ℕ) :
    ‖pair k j s‖ ≤ (B / (1 - Real.exp (-d * l 0)) / d) *
      (Real.exp (-d * l (2*j+k)) - Real.exp (-d * l (2*j+k+1))) := by
  let u := l (2*j+k)
  let v := l (2*j+k+1)
  have huv : u ≤ v := l_mono.monotone (by omega)
  rw [pair, g_sub_integral (hd.trans_le hs) (l_pos _) huv]
  have hh (x : ℝ) : HasDerivAt
      (fun t : ℝ => -(B / (1 - Real.exp (-d * l 0)) / d) * Real.exp (-d * t))
      (B / (1 - Real.exp (-d * l 0)) * Real.exp (-d * x)) x := by
    convert (((Real.hasDerivAt_exp (-d * x)).comp x ((hasDerivAt_id x).const_mul (-d))).const_mul
      (-(B / (1 - Real.exp (-d * l 0)) / d))) using 1 <;> try rfl
    let C := B / (1 - Real.exp (-d * l 0))
    change C * Real.exp (-d * x) = -(C / d) * (Real.exp (-d * x) * (-d * 1))
    rw [show -(C / d) * (Real.exp (-d * x) * (-d * 1)) =
      (C / d * d) * Real.exp (-d * x) by ring, div_mul_cancel₀ _ hd.ne']
  have hi : IntervalIntegrable
      (fun x : ℝ => B / (1 - Real.exp (-d * l 0)) * Real.exp (-d * x)) volume u v :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  calc
    _ ≤ ∫ x in u..v, B / (1 - Real.exp (-d * l 0)) * Real.exp (-d * x) :=
      intervalIntegral.norm_integral_le_of_norm_le huv
        (by
          apply Eventually.of_forall
          intro x hx
          exact norm_ker_le hd hs hB ((l_mono.monotone (Nat.zero_le _)).trans hx.1.le)) hi
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ => hh _) hi]
      ring

lemma exp_sub_summable {d : ℝ} (hd : 0 < d) :
    Summable (fun j : ℕ => Real.exp (-d * l j) - Real.exp (-d * l (j+1))) := by
  have hm : Antitone (fun j : ℕ => Real.exp (-d * l j)) := by
    intro i j hij
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (l_mono.monotone hij) (neg_nonpos.mpr hd.le))
  apply summable_of_sum_range_le (c := Real.exp (-d * l 0))
  · exact fun n => sub_nonneg.mpr (hm (Nat.le_succ n))
  · intro n
    rw [Finset.sum_range_sub']
    exact sub_le_self _ (Real.exp_nonneg _)

lemma pair_norm_summable (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun j => ‖pair k j s‖) := by
  have h := ((exp_sub_summable hs).comp_injective
    (show Function.Injective (fun j : ℕ => 2*j+k) from by intro i j h; dsimp at h; omega)).mul_left
    (‖s‖ / (1 - Real.exp (-s.re * l 0)) / s.re)
  exact h.of_nonneg_of_le (fun _ => norm_nonneg _) (pair_bound hs le_rfl le_rfl k)

lemma logProd_diff (k : ℕ) {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (logProd k) s := by
  let d := s.re / 2
  let B := ‖s‖ + 1
  let U : Set ℂ := {z | d < z.re} ∩ {z | ‖z‖ < B}
  have hd : 0 < d := by dsimp [d]; positivity
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := by
    constructor <;> dsimp [U, d, B] <;> linarith
  apply DifferentiableOn.differentiableAt _ (hU.mem_nhds hsU)
  apply Complex.differentiableOn_tsum_of_summable_norm
    (((exp_sub_summable hd).comp_injective
      (show Function.Injective (fun j : ℕ => 2*j+k) from by intro i j h; dsimp at h; omega)).mul_left
      (B / (1 - Real.exp (-d * l 0)) / d))
  · exact fun j z hz => (pair_diff k j (hd.trans hz.1)).differentiableWithinAt
  · exact hU
  · exact fun j z hz => pair_bound hd hz.1.le hz.2.le k j

end OMA.Mo121148

namespace OMA.Mo121148

noncomputable def realKer (t x : ℝ) : ℝ := t / (Real.exp (t*x) - 1)

lemma ker_ofReal {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    ker (t : ℂ) x = (realKer t x : ℂ) := by
  have h : Real.exp (t*x) ≠ 1 := ne_of_gt (Real.one_lt_exp_iff.mpr (mul_pos ht hx))
  unfold ker factor realKer
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    neg_mul, Real.exp_neg, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_one]
  have h' : (Complex.ofReal (Real.exp (t*x))) ≠ 0 := by simp
  have h'' : (Complex.ofReal (Real.exp (t*x))) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (ofReal_ne_one.mpr h)
  field_simp

lemma realKer_int {t u v : ℝ} (ht : 0 < t) (hu : 0 < u) (huv : u ≤ v) :
    IntervalIntegrable (realKer t) volume u v := by
  apply ContinuousOn.intervalIntegrable
  refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
  intro x hx
  rw [uIcc_of_le huv] at hx
  exact sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht (hu.trans_le hx.1))).ne'

lemma pair_re_integral (k j : ℕ) {t : ℝ} (ht : 0 < t) :
    (pair k j (t : ℂ)).re = ∫ x in l (2*j+k)..l (2*j+k+1), realKer t x := by
  let u := l (2*j+k)
  let v := l (2*j+k+1)
  have huv : u ≤ v := l_mono.monotone (by omega)
  have ht' : 0 < (t : ℂ).re := by simpa
  have hsub : [[u, v]] ⊆ Ioi 0 := by
    rw [uIcc_of_le huv]
    exact fun _ hx => (l_pos _).trans_le hx.1
  rw [pair, g_sub_integral ht' (l_pos _) huv]
  change Complex.reCLM (∫ x in u..v, ker (t : ℂ) x) = _
  rw [← Complex.reCLM.intervalIntegral_comp_comm
    ((ker_continuousOn ht').mono hsub |>.intervalIntegrable)]
  apply intervalIntegral.integral_congr
  intro x hx
  change Complex.reCLM (ker (t : ℂ) x) = realKer t x
  rw [ker_ofReal ht (hsub hx)]
  rfl

lemma pair_ofReal_im (k j : ℕ) {t : ℝ} (ht : 0 < t) :
    (pair k j (t : ℂ)).im = 0 := by
  have hg (x : ℝ) (hx : 0 < x) : (g (t : ℂ) x).im = 0 := by
    unfold g factor
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_log]
    · rfl
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ht.le) hx.le))
  simp only [pair, Complex.sub_im, hg _ (l_pos _), sub_self]

lemma realKer_le {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    realKer t x ≤ 1 / x := by
  have hp : 0 < Real.exp (t*x) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht hx))
  apply (div_le_div_iff₀ hp hx).mpr
  linarith [Real.add_one_le_exp (t*x)]

lemma realKer_nonneg {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    0 ≤ realKer t x :=
  div_nonneg ht.le (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ht.le hx.le)))

lemma inv_sub_realKer_le {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    1 / x - realKer t x ≤ t := by
  have hy : 0 < t*x := mul_pos ht hx
  have he : 0 < Real.exp (t*x) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)
  have h₁ : 1 / x * Real.exp (-(t*x)) ≤ realKer t x := by
    rw [realKer, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hx he, Real.exp_neg]
    rw [inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
    have h := Real.add_one_le_exp (-(t*x))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
    nlinarith
  have h₂ : 1 / x - t ≤ 1 / x * Real.exp (-(t*x)) := by
    rw [show 1 / x - t = (1 - t*x) / x by field_simp, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (-(t*x))]) hx.le
  linarith [h₂.trans h₁]

lemma realKer_gap {t x : ℝ} (ht : 0 < t) (hx : 0 < x) (htx : t*x ≤ 1) :
    t / 5 ≤ 1 / x - realKer t x := by
  have hy : 0 < t*x := mul_pos ht hx
  have hm : t*x + (t*x)^2/4 ≤ Real.exp (t*x)-1 := by
    have h := Real.add_one_le_exp (t*x/2)
    have hp : 0 ≤ t*x/2+1 := by positivity
    have hsq := mul_le_mul h h hp (Real.exp_nonneg _)
    rw [← Real.exp_add, show t*x/2+t*x/2 = t*x by ring] at hsq
    nlinarith
  have hp : 0 < t*x + (t*x)^2/4 := by positivity
  have h₁ : realKer t x ≤ t / (t*x + (t*x)^2/4) :=
    div_le_div_of_nonneg_left ht.le hp hm
  have h₂ : t / (t*x + (t*x)^2/4) ≤ 1 / x - t/5 := by
    rw [div_le_iff₀ hp]
    have heq : (1 / x - t/5) * (t*x + (t*x)^2/4) - t = t*(t*x)*(1-t*x)/20 := by
      field_simp
      <;> ring
    have : 0 ≤ t*(t*x)*(1-t*x)/20 := by positivity
    linarith
  linarith [h₁.trans h₂]

end OMA.Mo121148

namespace OMA.Mo121148

noncomputable def gap (k j : ℕ) : ℝ := l (2*j+k+1) - l (2*j+k)

lemma gap_nonneg (k j : ℕ) : 0 ≤ gap k j :=
  sub_nonneg.mpr (l_mono.monotone (by omega))

noncomputable def primeEquiv : ℕ ≃ Nat.Primes :=
  Equiv.ofBijective (fun n => ⟨p n, Nat.prime_nth_prime n⟩)
    ⟨fun i j h => p_mono.injective (congrArg Subtype.val h), fun q => by
      have hq : q.val ∈ Set.range (Nat.nth Nat.Prime) := by
        rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
        exact q.prop
      obtain ⟨n, hn⟩ := hq
      exact ⟨n, Subtype.ext hn⟩⟩

lemma reciprocal_not_summable (k : ℕ) :
    ¬ Summable (fun j : ℕ => (1 : ℝ) / (p (2*j+k+1) : ℝ)) := by
  intro h
  let f : ℕ → ℝ := fun n => 1 / (p n : ℝ)
  have hanti : Antitone f := by
    intro i j hij
    exact one_div_le_one_div_of_le (by exact_mod_cast (Nat.zero_lt_of_lt (show 1 < p i by
      have := p_two i; omega))) (by exact_mod_cast p_mono.monotone hij)
  have he : Summable (fun j : ℕ => f (2*j)) := by
    apply (summable_nat_add_iff (k+1)).mp
    exact h.of_nonneg_of_le (fun _ => by dsimp [f]; positivity)
      (fun j => hanti (by omega))
  have ho : Summable (fun j : ℕ => f (2*j+1)) :=
    he.of_nonneg_of_le (fun _ => by dsimp [f]; positivity) (fun _ => hanti (Nat.le_succ _))
  have hf := he.even_add_odd ho
  apply not_summable_one_div_on_primes
  apply summable_subtype_iff_indicator.mp
  exact primeEquiv.summable_iff.mp hf

lemma gap_not_summable (k : ℕ) : ¬ Summable (gap k) := by
  intro h
  apply reciprocal_not_summable k
  apply h.of_nonneg_of_le (fun _ => by positivity)
  intro j
  let a : ℝ := p (2*j+k)
  let b : ℝ := p (2*j+k+1)
  have ha : 0 < a := by
    change (0 : ℝ) < (p (2*j+k) : ℝ)
    have := p_two (2*j+k)
    exact_mod_cast (show 0 < p (2*j+k) by omega : (0 : ℕ) < p (2*j+k))
  have hab : a + 1 ≤ b := by
    change (p (2*j+k) : ℝ) + 1 ≤ (p (2*j+k+1) : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (p_mono (show 2*j+k < 2*j+k+1 by omega)))
  have hb : 0 < b := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hlog
  have hdiv : a / b ≤ 1 - 1/b := by
    rw [le_sub_iff_add_le, ← add_div, div_le_one hb]
    exact hab
  change 1/b ≤ Real.log b - Real.log a
  linarith

noncomputable def zeroTerm (k j : ℕ) : ℝ :=
  ∫ x in l (2*j+k)..l (2*j+k+1), 1 / x

noncomputable def realTerm (k : ℕ) (t : ℝ) (j : ℕ) : ℝ := (pair k j (t : ℂ)).re

lemma realTerm_summable (k : ℕ) {t : ℝ} (ht : 0 < t) : Summable (realTerm k t) :=
  Complex.reCLM.summable ((pair_norm_summable k (by simpa using ht)).of_norm)

lemma realTerm_sum (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑' j, realTerm k t j = (logProd k (t : ℂ)).re :=
  (Complex.reCLM.map_tsum ((pair_norm_summable k (by simpa using ht)).of_norm)).symm

lemma realTerm_nonneg (k j : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ realTerm k t j := by
  rw [realTerm, pair_re_integral k j ht]
  exact intervalIntegral.integral_nonneg (l_mono.monotone (by omega))
    (fun _ hx => realKer_nonneg ht ((l_pos _).trans_le hx.1))

lemma subTerm_eq (k j : ℕ) {t : ℝ} (ht : 0 < t) :
    zeroTerm k j - realTerm k t j =
      ∫ x in l (2*j+k)..l (2*j+k+1), (1 / x - realKer t x) := by
  have hle : l (2*j+k) ≤ l (2*j+k+1) := l_mono.monotone (by omega)
  rw [realTerm, pair_re_integral k j ht, zeroTerm, intervalIntegral.integral_sub]
  · apply ContinuousOn.intervalIntegrable
    refine continuousOn_const.div continuousOn_id ?_
    rw [uIcc_of_le hle]
    exact fun x hx => ((l_pos _).trans_le hx.1).ne'
  · exact realKer_int ht (l_pos _) hle

lemma subTerm_nonneg (k j : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ zeroTerm k j - realTerm k t j := by
  rw [subTerm_eq k j ht]
  exact intervalIntegral.integral_nonneg (l_mono.monotone (by omega))
    (fun _ hx => sub_nonneg.mpr (realKer_le ht ((l_pos _).trans_le hx.1)))

lemma subTerm_bound (k j : ℕ) {t : ℝ} (ht : 0 < t) :
    zeroTerm k j - realTerm k t j ≤ t * gap k j := by
  have hle : l (2*j+k) ≤ l (2*j+k+1) := l_mono.monotone (by omega)
  rw [subTerm_eq k j ht, gap, show t * (l (2*j+k+1) - l (2*j+k)) =
    ∫ _ in l (2*j+k)..l (2*j+k+1), t by simp [intervalIntegral.integral_const, mul_comm] ]
  apply intervalIntegral.integral_mono_on hle
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hle]
    refine (continuousOn_const.div continuousOn_id
      (fun x hx => ((l_pos _).trans_le hx.1).ne')).sub ?_
    exact (by fun_prop : Continuous (fun x : ℝ => (t : ℝ))).continuousOn.div (by fun_prop)
      (fun x hx => sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr
        (mul_pos ht ((l_pos _).trans_le hx.1))).ne')
  · exact intervalIntegrable_const
  · exact fun x hx => inv_sub_realKer_le ht ((l_pos _).trans_le hx.1)

lemma subTerm_lower (k j : ℕ) {t : ℝ} (ht : 0 < t) (htx : t * l (2*j+k+1) ≤ 1) :
    (t / 5) * gap k j ≤ zeroTerm k j - realTerm k t j := by
  have hle : l (2*j+k) ≤ l (2*j+k+1) := l_mono.monotone (by omega)
  rw [subTerm_eq k j ht, gap, show (t/5) * (l (2*j+k+1)-l (2*j+k)) =
    ∫ _ in l (2*j+k)..l (2*j+k+1), t/5 by rw [intervalIntegral.integral_const]; simp [smul_eq_mul]; ring]
  apply intervalIntegral.integral_mono_on hle intervalIntegrable_const
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hle]
    refine (continuousOn_const.div continuousOn_id
      (fun x hx => ((l_pos _).trans_le hx.1).ne')).sub ?_
    exact (by fun_prop : Continuous (fun x : ℝ => (t : ℝ))).continuousOn.div (by fun_prop)
      (fun x hx => sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr
        (mul_pos ht ((l_pos _).trans_le hx.1))).ne')
  · exact fun x hx => realKer_gap ht ((l_pos _).trans_le hx.1)
      ((mul_le_mul_of_nonneg_left hx.2 ht.le).trans htx)

lemma no_deriv (k : ℕ) (G : ℝ → ℝ) (G' : ℝ) (hG : HasDerivAt G G' 0)
    (heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), G t = (logProd k (t : ℂ)).re) : False := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have hfin (n : ℕ) :
      Tendsto (fun t : ℝ => ∑ j ∈ Finset.range n, realTerm k t j) (𝓝[>] 0)
        (𝓝 (∑ j ∈ Finset.range n, zeroTerm k j)) := by
    apply tendsto_finsetSum
    intro j hj
    have ht : Tendsto (fun t : ℝ => t * gap k j) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).mono_left
        nhdsWithin_le_nhds).mul_const (gap k j)
    have hs := tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0 : ℝ))) ht
      (hpos.mono (fun _ h => subTerm_nonneg k j h))
      (hpos.mono (fun _ h => subTerm_bound k j h))
    simpa using (tendsto_const_nhds (x := zeroTerm k j)).sub hs
  have hGlim : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (G 0)) :=
    hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hfinle (n : ℕ) : (∑ j ∈ Finset.range n, zeroTerm k j) ≤ G 0 := by
    refine le_of_tendsto_of_tendsto (hfin n) hGlim ?_
    filter_upwards [hpos, heq] with t ht h
    rw [h, ← realTerm_sum k ht]
    exact (realTerm_summable k ht).sum_le_tsum _ (fun j _ => realTerm_nonneg k j ht)
  have hz : Summable (zeroTerm k) := by
    apply summable_of_sum_range_le (c := G 0) _ hfinle
    intro j
    have h := subTerm_nonneg k j zero_lt_one
    linarith [realTerm_nonneg k j zero_lt_one]
  have hzG : (∑' j, zeroTerm k j) = G 0 := by
    refine le_antisymm (hz.tsum_le_of_sum_range_le hfinle) ?_
    apply le_of_tendsto hGlim
    filter_upwards [hpos, heq] with t ht h
    rw [h, ← realTerm_sum k ht]
    exact (realTerm_summable k ht).tsum_le_tsum (fun j => sub_nonneg.mp (subTerm_nonneg k j ht)) hz
  apply gap_not_summable k
  apply summable_of_sum_range_le (c := 5 * (1 - G')) (gap_nonneg k)
  intro n
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, (G 0 - G t) / t ≤ -G' + 1 := by
    have hs := hG.tendsto_slope_zero_right.neg
    have hh := hs.eventually_le_const (show -G' < -G' + 1 by linarith)
    filter_upwards [hh] with t ht
    rw [← neg_sub, neg_div]
    simpa [div_eq_inv_mul] using ht
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 0, t * l (2*n+k+1) ≤ 1 := by
    have ht : Tendsto (fun t : ℝ => t * l (2*n+k+1)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).mono_left
        nhdsWithin_le_nhds).mul_const (l (2*n+k+1))
    exact ht.eventually_le_const zero_lt_one
  obtain ⟨t, ht, he, hb', hl'⟩ := (hpos.and (heq.and (hb.and hl))).exists
  have hsum : (t/5) * (∑ j ∈ Finset.range n, gap k j) ≤ G 0 - G t := by
    rw [Finset.mul_sum, ← hzG, he, ← realTerm_sum k ht, ← hz.tsum_sub (realTerm_summable k ht)]
    refine le_trans (Finset.sum_le_sum fun j hj => subTerm_lower k j ht ?_)
      ((hz.sub (realTerm_summable k ht)).sum_le_tsum _ (fun j _ => subTerm_nonneg k j ht))
    exact (mul_le_mul_of_nonneg_left (l_mono.monotone (by
      have := Finset.mem_range.mp hj
      omega)) ht.le).trans hl'
  rw [div_le_iff₀ ht] at hb'
  apply le_of_mul_le_mul_left _ ht
  linarith

end OMA.Mo121148

namespace OMA.Mo121148

noncomputable def prod (k : ℕ) (s : ℂ) : ℂ := Complex.exp (logProd k s)

lemma prod_ne (k : ℕ) (s : ℂ) : prod k s ≠ 0 := Complex.exp_ne_zero _

lemma prod_diff (k : ℕ) {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (prod k) s :=
  (logProd_diff k hs).cexp

lemma g_atTop {s : ℂ} (hs : 0 < s.re) : Tendsto (fun n => g s (l n)) atTop (𝓝 0) := by
  have hl : Tendsto l atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp p_mono.tendsto_atTop)
  have he : Tendsto (fun n => Complex.exp (-s * (l n : ℂ))) atTop (𝓝 0) := by
    rw [Complex.tendsto_exp_nhds_zero_iff]
    simpa [Complex.mul_re] using hl.const_mul_atTop_of_neg (neg_neg_of_pos hs)
  have hf : Tendsto (fun n => factor s (l n)) atTop (𝓝 1) := by
    simpa [factor] using he.const_sub (1 : ℂ)
  simpa [g] using hf.clog (by simp : (1 : ℂ) ∈ slitPlane)

lemma logProd_add {s : ℂ} (hs : 0 < s.re) :
    logProd 0 s + logProd 1 s = -g s (l 0) := by
  have hs₀ := pair_norm_summable 0 hs
  have hs₁ := pair_norm_summable 1 hs
  have h := (hs₀.of_norm.hasSum.add hs₁.of_norm.hasSum).tendsto_sum_nat
  have ht : Tendsto (fun j : ℕ => g s (l (2*j)) - g s (l 0)) atTop
      (𝓝 (-g s (l 0))) := by
    have hj : StrictMono (fun j : ℕ => 2*j) := by intro i j h; dsimp; omega
    simpa only [zero_sub, Function.comp_def] using ((g_atTop hs).comp hj.tendsto_atTop).sub_const _
  apply tendsto_nhds_unique h
  apply ht.congr
  intro n
  rw [← Finset.sum_range_sub (fun j : ℕ => g s (l (2*j))) n]
  apply Finset.sum_congr rfl
  intro j _
  simp only [pair, Nat.add_zero, show 2*(j+1) = 2*j+1+1 by omega]
  ring

lemma prod_mul {s : ℂ} (hs : 0 < s.re) : prod 0 s * prod 1 s = (factor s (l 0))⁻¹ := by
  rw [prod, prod, ← Complex.exp_add, logProd_add hs, Complex.exp_neg,
    g, Complex.exp_log (factor_ne hs (l_pos 0))]

lemma factor_eq_cpow (s : ℂ) (n : ℕ) : factor s (l n) = 1 - (p n : ℂ) ^ (-s) := by
  have hp : p n ≠ 0 := by have := p_two n; omega
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp)]
  simp [factor, l, Complex.natCast_log, mul_comm]

lemma g_summable {s : ℂ} (hs : 1 < s.re) : Summable (fun n => g s (l n)) := by
  have h := (summable_riemannZetaSummand hs).of_norm.comp_injective p_mono.injective
  have hh := Complex.summable_log_one_add_of_summable h.neg
  simpa [g, factor_eq_cpow, sub_eq_add_neg, Function.comp_def, riemannZetaSummandHom] using hh

lemma exp_all_prime_logs {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (∑' j, g s (l j)) = (riemannZeta s)⁻¹ := by
  unfold g
  rw [Complex.cexp_tsum_eq_tprod (fun j => factor_ne (zero_lt_one.trans hs) (l_pos j))
    (g_summable hs)]
  calc
    _ = (∏' j, (1 - ((primeEquiv j : Nat.Primes) : ℂ) ^ (-s))) := by
      apply tprod_congr
      intro n
      change factor s (l n) = 1 - (p n : ℂ) ^ (-s)
      exact factor_eq_cpow s n
    _ = (∏' q : Nat.Primes, (1 - (q : ℂ) ^ (-s))) :=
      primeEquiv.tprod_eq (fun q : Nat.Primes => 1 - (q : ℂ) ^ (-s))
    _ = _ := by
      simpa only [inv_inv] using ((riemannZeta_eulerProduct_hasProd hs).inv₀
        (riemannZeta_ne_zero_of_one_lt_re hs)).tprod_eq

lemma zeta0_sq_eq {s : ℂ} (hs : 1 < s.re) :
    OMA.S_mo_121148.zeta0 s ^ 2 = riemannZeta s * prod 0 s := by
  have hs' : 0 < s.re := zero_lt_one.trans hs
  let a : ℕ → ℂ := fun j => g s (l j)
  have he : Summable (fun j : ℕ => a (2*j)) :=
    (g_summable hs).comp_injective (by intro i j h; change 2*i = 2*j at h; omega)
  have ho : Summable (fun j : ℕ => a (2*j+1)) :=
    (g_summable hs).comp_injective (by intro i j h; change 2*i+1 = 2*j+1 at h; omega)
  have hsum : logProd 0 s = (∑' j : ℕ, a (2*j+1)) - ∑' j : ℕ, a (2*j) :=
    ho.tsum_sub he
  have hAll : (∑' j : ℕ, a (2*j)) + (∑' j : ℕ, a (2*j+1)) = ∑' j, a j :=
    tsum_even_add_odd he ho
  have hProd : Complex.exp (∑' j, a j) = (riemannZeta s)⁻¹ := exp_all_prime_logs hs
  have hOdd : Complex.exp (-(∑' j : ℕ, a (2*j))) = OMA.S_mo_121148.zeta0 s := by
    have hh := Complex.hasProd_of_hasSum_log (fun j : ℕ => factor_ne hs' (l_pos (2*j)))
      he.hasSum
    rw [Complex.exp_neg]
    have hp : HasProd (fun j : ℕ => (1 - (p (2*j) : ℂ) ^ (-s))⁻¹)
        (Complex.exp (∑' j : ℕ, a (2*j)))⁻¹ :=
      HasProd.congr_fun (hh.inv₀ (Complex.exp_ne_zero _)) (fun j => by
        change _ = (factor s (l (2*j)))⁻¹
        rw [factor_eq_cpow])
    exact hp.tprod_eq.symm
  rw [← hOdd, ← Complex.exp_nat_mul, prod, hsum]
  norm_num only [Nat.cast_ofNat]
  have hh := congrArg Complex.exp hAll
  rw [Complex.exp_add, hProd] at hh
  rw [show (2 : ℂ) * -(∑' j : ℕ, a (2*j)) =
    ((∑' j : ℕ, a (2*j+1)) - (∑' j : ℕ, a (2*j))) -
      ((∑' j : ℕ, a (2*j)) + (∑' j : ℕ, a (2*j+1))) by ring]
  rw [Complex.exp_sub, Complex.exp_add, hh, div_inv_eq_mul, mul_comm]

lemma zeta_meromorphic (s : ℂ) : MeromorphicAt riemannZeta s := by
  by_cases h : s = 1
  · subst s
    let f : ℂ → ℂ := fun s => (s-1) * riemannZeta s
    let g := Function.update f 1 1
    have hg : AnalyticAt ℂ g 1 := by
      apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      · filter_upwards [eventually_mem_nhdsWithin] with z hz
        have hz' : z ≠ 1 := hz
        have hne : {1}ᶜ ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds hz
        have he : g =ᶠ[𝓝 z] f :=
          (eventually_mem_nhds_iff.2 hne).mono (fun w hw =>
            Function.update_of_ne (show w ≠ 1 from mem_of_mem_nhds hw) _ _)
        exact ((differentiableAt_id.sub_const (1:ℂ)).mul
          (differentiableAt_riemannZeta hz')).congr_of_eventuallyEq he
      · exact continuousAt_update_same.mpr riemannZeta_residue_one
    have hmer : MeromorphicAt (fun z : ℂ => g z / (z-1)) 1 :=
      hg.meromorphicAt.fun_div ((analyticAt_id.sub analyticAt_const).meromorphicAt)
    apply hmer.congr
    filter_upwards [eventually_mem_nhdsWithin] with z (hz : z ≠ 1)
    simpa [g, f, Function.update_of_ne hz, sub_ne_zero.mpr hz]
  · exact (analyticOn_riemannZeta s h).meromorphicAt

lemma positive_real_tendsto :
    Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by
      have h : ContinuousAt (fun t : ℝ => (t : ℂ)) (0 : ℝ) := Complex.continuous_ofReal.continuousAt
      simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    (eventually_mem_nhdsWithin.mono (fun t (ht : 0 < t) => ofReal_ne_zero.mpr ht.ne'))

lemma cont_at_zero
    {A : ℂ → ℂ} (hA : AnalyticAt ℂ A 0) (k : ℕ)
    (he : ∀ᶠ t : ℝ in 𝓝[>] 0, A (t : ℂ) = prod k (t : ℂ)) : False := by
  let f : ℝ → ℝ := fun t => (A (t : ℂ)).re
  have hf : DifferentiableAt ℝ f 0 := by
    have h := hA.differentiableAt.hasDerivAt
    have hh := (show HasDerivAt A (deriv A 0) ((0 : ℝ) : ℂ) by simpa using h).comp_ofReal
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hh).differentiableAt
  have hfe : ∀ᶠ t : ℝ in 𝓝[>] 0, f t = Real.exp ((logProd k (t : ℂ)).re) := by
    filter_upwards [he, eventually_mem_nhdsWithin] with t ht (hp : 0 < t)
    have him : (logProd k (t : ℂ)).im = 0 := by
      rw [logProd]
      change Complex.imCLM _ = 0
      rw [Complex.imCLM.map_tsum ((pair_norm_summable k (by simpa using hp)).of_norm)]
      simp [pair_ofReal_im k _ hp]
    rw [show f t = (A (t : ℂ)).re by rfl, ht, prod, Complex.exp_re, him, Real.cos_zero, mul_one]
  have hf0 : 1 ≤ f 0 := by
    apply ge_of_tendsto (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    filter_upwards [hfe, eventually_mem_nhdsWithin] with t ht (hp : 0 < t)
    rw [ht, Real.one_le_exp_iff, ← realTerm_sum k hp]
    exact tsum_nonneg (fun j => realTerm_nonneg k j hp)
  apply no_deriv k (fun t => Real.log (f t)) _
    ((Real.hasDerivAt_log (by linarith : f 0 ≠ 0)).comp 0 hf.hasDerivAt)
  filter_upwards [hfe] with t ht
  rw [ht, Real.log_exp]

lemma factor_order :
    meromorphicOrderAt (fun s => factor s (l 0)) (0 : ℂ) = 1 := by
  have ha : AnalyticAt ℂ (fun s => factor s (l 0)) 0 := by unfold factor; fun_prop
  have hd : HasDerivAt (fun s => factor s (l 0)) (l 0 : ℂ) 0 := by
    have hh := ((Complex.hasDerivAt_exp ((-(0 : ℂ)) * (l 0 : ℂ))).comp (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).neg.mul_const (l 0 : ℂ))).const_sub 1
    simpa [factor] using hh
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero]
  · rfl
  · simp [factor]
  · rw [hd.deriv]
    exact ofReal_ne_zero.mpr (l_pos 0).ne'

end OMA.Mo121148

open OMA.Mo121148

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121148.main) := by
  intro ⟨F, hF, hFval⟩
  let H : ℂ → ℂ := fun s => F s - riemannZeta s * prod 0 s
  let U : Set ℂ := {s | 0 < s.re}
  let V : Set ℂ := {s | 1 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hV : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hz (s : ℂ) (hs : s ∈ U) : AnalyticAt ℂ (prod 0) s := by
    apply DifferentiableOn.analyticAt (s := U) _
      (hU.mem_nhds hs)
    exact fun z hz => (prod_diff 0 hz).differentiableWithinAt
  have hm : MeromorphicOn H U :=
    fun s hs => (hF s (mem_univ _)).fun_sub ((zeta_meromorphic s).fun_mul (hz s hs).meromorphicAt)
  have ht : meromorphicOrderAt H 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [eventually_mem_nhds_iff.mpr (hV.mem_nhds (by norm_num [V] : (2 : ℂ) ∈ V))]
      with s hns
    have hmem : s ∈ V := mem_of_mem_nhds hns
    have hs : 1 < s.re := hmem
    simp [H, hFval s hs, zeta0_sq_eq hs]
  have hg (s : ℂ) (hs : s ∈ U) : H =ᶠ[𝓝[≠] s] 0 := by
    apply meromorphicOrderAt_eq_top_iff.mp
    by_contra hn
    exact (hm.meromorphicOrderAt_ne_top_of_isPreconnected hc hs (by norm_num [U]) hn) ht
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, F (t : ℂ) = riemannZeta (t : ℂ) * prod 0 (t : ℂ) := by
    have hFnear := positive_real_tendsto.eventually
      ((hF 0 (mem_univ 0)).eventually_analyticAt)
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually_lt_const zero_lt_one
    filter_upwards [hFnear, eventually_mem_nhdsWithin, hsmall]
      with t ht (hp : 0 < t) hlt
    have hζ := (differentiableAt_riemannZeta (s := (t : ℂ)) (ofReal_ne_one.mpr hlt.ne)).continuousAt
    have hcont : ContinuousAt H (t : ℂ) :=
      ht.continuousAt.sub (hζ.mul (prod_diff 0 (by simpa using hp)).continuousAt)
    have hv := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (t : ℂ) ≤ 𝓝 (t : ℂ))
    have := tendsto_nhds_unique hv (tendsto_const_nhds.congr' (hg (t : ℂ) (by simpa [U] using hp)).symm)
    exact sub_eq_zero.mp this
  let A : ℂ → ℂ := fun s => F s / riemannZeta s
  let B : ℂ → ℂ := fun s => (factor s (l 0) * A s)⁻¹
  have hA : MeromorphicAt A 0 := (hF 0 (mem_univ _)).fun_div (zeta_meromorphic 0)
  have hFac : MeromorphicAt (fun s => factor s (l 0)) 0 := by unfold factor; fun_prop
  have hB : MeromorphicAt B 0 := (hFac.fun_mul hA).fun_inv
  have hAeq : ∀ᶠ t : ℝ in 𝓝[>] 0, A (t : ℂ) = prod 0 (t : ℂ) := by
    have hζ := (differentiableAt_riemannZeta (s := 0) (by norm_num)).continuousAt.eventually_ne
      (by norm_num [riemannZeta_zero] : riemannZeta 0 ≠ 0)
    filter_upwards [hnear, positive_real_tendsto.eventually (hζ.filter_mono nhdsWithin_le_nhds)]
      with t ht hne
    simp [A, ht, hne]
  have hBeq : ∀ᶠ t : ℝ in 𝓝[>] 0, B (t : ℂ) = prod 1 (t : ℂ) := by
    filter_upwards [hAeq, eventually_mem_nhdsWithin] with t ht (hp : 0 < t)
    have hp' : 0 < (t : ℂ).re := by simpa
    have hm := prod_mul hp'
    have hn := factor_ne hp' (l_pos 0)
    simp only [B, ht, ← one_div]
    apply (div_eq_iff (mul_ne_zero hn (prod_ne 0 _))).mpr
    calc
      1 = factor (t : ℂ) (l 0) * (factor (t : ℂ) (l 0))⁻¹ := (mul_inv_cancel₀ hn).symm
      _ = _ := by rw [← hm]; ring
  by_cases hnon : 0 ≤ meromorphicOrderAt A 0
  · obtain ⟨G, hG, he⟩ := hA.meromorphicOrderAt_nonneg_iff.mp hnon
    apply cont_at_zero hG 0
    filter_upwards [positive_real_tendsto.eventually he, hAeq] with t h₁ h₂
    exact h₁.symm.trans h₂
  · have hnon' : 0 ≤ meromorphicOrderAt B 0 := by
      have hl : meromorphicOrderAt A 0 < 0 := lt_of_not_ge hnon
      have hnt : meromorphicOrderAt A 0 ≠ ⊤ := ne_top_of_lt hl
      lift meromorphicOrderAt A 0 to ℤ using hnt with a ha
      change 0 ≤ meromorphicOrderAt ((fun s => factor s (l 0)) * A)⁻¹ 0
      rw [meromorphicOrderAt_inv, meromorphicOrderAt_mul hFac hA, factor_order, ← ha,
        ← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
        ← WithTop.coe_zero, WithTop.coe_le_coe]
      have : a < 0 := by exact_mod_cast hl
      omega
    obtain ⟨G, hG, he⟩ := hB.meromorphicOrderAt_nonneg_iff.mp hnon'
    apply cont_at_zero hG 1
    filter_upwards [positive_real_tendsto.eventually he, hBeq] with t h₁ h₂
    exact h₁.symm.trans h₂

