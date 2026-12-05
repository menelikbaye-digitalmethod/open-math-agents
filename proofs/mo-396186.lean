import OMAStatements.S_mo_396186
import Mathlib

open Filter Set
open scoped Topology BigOperators

namespace CarlsonCounterexample

noncomputable section

private def term (j : ℕ) (z : ℂ) : ℂ := 1 / (z - (j : ℂ)) ^ 2

private def series (s : Set ℕ) (z : ℂ) : ℂ := by
  classical
  exact ∑' j : ℕ, if j ∈ s then term j z else 0

private def f (z : ℂ) : ℂ := ∑' j : ℕ, term j z

private def remainder (m : ℕ) (z : ℂ) : ℂ := series {j | j ≠ m} z

private lemma tail_distance {z : ℂ} {j : ℕ} (h : 2 * ‖z‖ ≤ j) :
    (j : ℝ) / 2 ≤ ‖z - (j : ℂ)‖ := by
  have ht := norm_add_le ((j : ℂ) - z) z
  rw [sub_add_cancel, norm_sub_rev, Complex.norm_natCast] at ht
  linarith

private lemma summable_envelope (a : ℝ) (N p : ℕ) (hp : 1 < p) :
    Summable (fun j : ℕ => if j < N then a else (2 : ℝ) ^ p * (1 / (j : ℝ) ^ p)) := by
  apply Summable.congr_atTop
    ((Real.summable_one_div_nat_pow.mpr hp).mul_left ((2 : ℝ) ^ p))
  filter_upwards [eventually_ge_atTop N] with j hj
  simp [not_lt.mpr hj]

private lemma reciprocal_pow_bound_pos {z : ℂ} {j : ℕ} {a : ℝ} (p : ℕ)
    (ha : 0 < a) (h : a ≤ ‖z - (j : ℂ)‖) :
    ‖(1 : ℂ) / (z - (j : ℂ)) ^ p‖ ≤ 1 / a ^ p := by
  rw [norm_div, norm_one, norm_pow]
  exact one_div_le_one_div_of_le (pow_pos ha _) (pow_le_pow_left₀ ha.le h _)

private lemma tail_bound {z : ℂ} {j : ℕ} (p : ℕ)
    (hj : 0 < j) (h : 2 * ‖z‖ ≤ j) :
    ‖(1 : ℂ) / (z - (j : ℂ)) ^ p‖ ≤ (2 : ℝ) ^ p * (1 / (j : ℝ) ^ p) := by
  calc
    _ ≤ 1 / ((j : ℝ) / 2) ^ p :=
      reciprocal_pow_bound_pos p (by positivity) (tail_distance h)
    _ = _ := by rw [div_pow, one_div_div]; ring

private lemma summable_terms (z : ℂ) : Summable (fun j : ℕ => ‖term j z‖) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖z‖)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (f := fun j => if j < N then ‖term j z‖ else (2 : ℝ)^2 * (1 / (j : ℝ)^2))
  · intro j
    split_ifs with hj
    · exact le_rfl
    · have hNj : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_of_not_gt hj)
      exact tail_bound 2 (by
        have : (0 : ℝ) ≤ 2 * ‖z‖ := by positivity
        exact_mod_cast (show (0 : ℝ) < (j : ℝ) by linarith)) (by linarith)
  · apply Summable.congr_atTop
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left (2^2))
    filter_upwards [eventually_ge_atTop N] with j hj
    simp [not_lt.mpr hj]

private lemma poles_closed (s : Set ℕ) : IsClosed ((fun j : ℕ => (j : ℂ)) '' s) := by
  have h := Complex.isClosedEmbedding_intCast.isClosedMap
    ((fun j : ℕ => (j : ℤ)) '' s) (isClosed_discrete _)
  simpa [Set.image_image, Function.comp_def] using h

private lemma local_series (s : Set ℕ) (c : ℂ) (hc : ∀ j ∈ s, c ≠ (j : ℂ)) :
    DifferentiableAt ℂ (series s) c := by
  classical
  have hn : c ∈ (((fun j : ℕ => (j : ℂ)) '' s)ᶜ) := by
    rintro ⟨j, hj, h⟩
    exact hc j hj h.symm
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (poles_closed s).isOpen_compl c hn
  -- A smaller ball is uniformly separated from the selected poles.
  let r : ℝ := min (ε / 2) 1
  have hr : 0 < r := lt_min (by linarith) zero_lt_one
  have hrε : r ≤ ε / 2 := min_le_left _ _
  have hr1 : r ≤ 1 := min_le_right _ _
  have hdist (z : ℂ) (hz : z ∈ Metric.ball c r) (j : ℕ) (hj : j ∈ s) :
      r ≤ ‖z - (j : ℂ)‖ := by
    have hnball : (j : ℂ) ∉ Metric.ball c ε :=
      fun h => hball h ⟨j, hj, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnball
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have ht := norm_add_le ((j : ℂ) - z) (z - c)
    rw [sub_add_sub_cancel, norm_sub_rev (j : ℂ) z] at ht
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (‖c‖ + 1))
  have hsmall (z : ℂ) (hz : z ∈ Metric.ball c r) : ‖z‖ ≤ ‖c‖ + 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have ht := norm_add_le (z - c) c
    rw [sub_add_cancel] at ht
    linarith
  let g' (j : ℕ) (z : ℂ) : ℂ := if j ∈ s then -2 / (z - (j : ℂ)) ^ 3 else 0
  have hg (j : ℕ) (z : ℂ) (hz : z ∈ Metric.ball c r) :
      HasDerivAt (fun y => if j ∈ s then term j y else 0) (g' j z) z := by
    by_cases hj : j ∈ s
    · have hne : z - (j : ℂ) ≠ 0 := norm_pos_iff.mp (hr.trans_le (hdist z hz j hj))
      have hd := (hasDerivAt_zpow (-2 : ℤ) (z - (j : ℂ)) (Or.inl hne)).comp z
        ((hasDerivAt_id z).sub_const (j : ℂ))
      norm_num [g', hj, term, zpow_neg, one_div, Function.comp_def, id] at hd ⊢
      simpa [div_eq_mul_inv, zpow_neg] using hd
    · simpa [g', hj] using (hasDerivAt_const z (0 : ℂ))
  have hbound (j : ℕ) (z : ℂ) (hz : z ∈ Metric.ball c r) :
      ‖g' j z‖ ≤ 2 * (if j < N then 1 / r ^ 3 else (2 : ℝ)^3 * (1 / (j : ℝ)^3)) := by
    by_cases hj : j ∈ s
    · have he : g' j z = (-2 : ℂ) * (1 / (z - (j : ℂ)) ^ 3) := by
        change (if j ∈ s then -2 / (z - (j : ℂ)) ^ 3 else 0) = _
        rw [if_pos hj, mul_one_div]
      rw [he, norm_mul, norm_neg, Complex.norm_ofNat]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      split_ifs with hjN
      · exact reciprocal_pow_bound_pos 3 hr (hdist z hz j hj)
      · have hNj : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_of_not_gt hjN)
        exact tail_bound 3 (by
          have := norm_nonneg c
          exact_mod_cast (show (0 : ℝ) < (j : ℝ) by linarith)) (by linarith [hsmall z hz])
    · simp only [g', hj, if_false, norm_zero]
      split_ifs <;> positivity
  have hs : Summable (fun j : ℕ => if j ∈ s then term j c else 0) :=
    Summable.of_norm_bounded (summable_terms c) (fun j => by
      split_ifs <;> simp)
  have hcball := Metric.mem_ball_self hr (x := c)
  exact (hasDerivAt_tsum_of_isPreconnected
    ((summable_envelope (1 / r^3) N 3 (by decide)).mul_left 2)
    Metric.isOpen_ball (convex_ball c r).isPreconnected hg hbound hcball hs hcball).differentiableAt

private lemma f_diff {z : ℂ} (hz : ∀ j : ℕ, z ≠ (j : ℂ)) : DifferentiableAt ℂ f z := by
  have h : series univ = f := by
    funext w
    unfold series f
    exact tsum_congr (fun j => if_pos (mem_univ j))
  rw [← h]
  exact local_series univ z (fun j _ => hz j)

private lemma remainder_cont (m : ℕ) : ContinuousAt (remainder m) (m : ℂ) :=
  (local_series {j | j ≠ m} (m : ℂ) (fun j hj h => hj (by exact_mod_cast h.symm))).continuousAt

private lemma split_pole (m : ℕ) (z : ℂ) : f z = term m z + remainder m z := by
  rw [f, (summable_terms z).of_norm.tsum_eq_add_tsum_ite m]
  congr 1
  apply tsum_congr
  intro j
  by_cases h : j = m <;> simp [h]

open OMA.S_mo_396186 (upper hasOrder poleData)

private lemma upper_ne_real {z : ℂ} (hz : z ∈ upper) (x : ℝ) : z ≠ (x : ℂ) := by
  rintro rfl
  simp [upper] at hz

private lemma upper_filter (x : ℝ) : (𝓝[upper] (x : ℂ)).NeBot := by
  have h : Tendsto (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ)) (𝓝[upper] (x : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : ContinuousAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) 0 := by
        fun_prop
      simpa using (hcont.continuousWithinAt (s := Ioi 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [upper, Complex.mul_im] using ht
  exact h.neBot

private lemma sub_tendsto (x : ℝ) :
    Tendsto (fun z : ℂ => z - (x : ℂ)) (𝓝[upper] (x : ℂ)) (𝓝 0) := by
  simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
    Tendsto (id : ℂ → ℂ) (𝓝[upper] (x : ℂ)) (𝓝 (x : ℂ))).sub_const (x : ℂ)

private lemma no_order_lt {g : ℂ → ℂ} {x a b : ℝ}
    (ha : hasOrder g x a) (hb : hasOrder g x b) : ¬ a < b := by
  intro hab
  let := upper_filter x
  obtain ⟨u, hu, hau⟩ := ha
  obtain ⟨v, _, hbv⟩ := hb
  have hre : 0 < (((b : ℂ) - (a : ℂ))).re := by
    simpa using sub_pos.mpr hab
  have he : (b : ℂ) - (a : ℂ) ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hre
    exact (lt_irrefl 0) hre
  have hpower : Tendsto (fun z : ℂ => (z - (x : ℂ)) ^ ((b : ℂ) - (a : ℂ)))
      (𝓝[upper] (x : ℂ)) (𝓝 0) := by
    have hc := Complex.continuousAt_cpow_const_of_re_pos (z := 0) (Or.inl (by simp)) hre
    simpa [Function.comp_def, Complex.zero_cpow he] using hc.tendsto.comp (sub_tendsto x)
  have hzero : Tendsto (fun z : ℂ => g z / (z - (x : ℂ)) ^ (a : ℂ))
      (𝓝[upper] (x : ℂ)) (𝓝 0) := by
    apply (show Tendsto _ _ (𝓝 (v * 0)) from hbv.mul hpower).congr' ?_ |>.trans (by simp)
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z - (x : ℂ) ≠ 0 := sub_ne_zero.mpr (upper_ne_real hz x)
    rw [Complex.cpow_sub _ _ hn]
    have hpow : (z - (x : ℂ)) ^ (b : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn)
    rw [div_mul_div_comm, mul_comm ((z - (x : ℂ)) ^ (b : ℂ)) ((z - (x : ℂ)) ^ (a : ℂ)),
      mul_div_mul_right _ _ hpow]
  exact hu (tendsto_nhds_unique hau hzero)

private lemma unique_order {x a b : ℝ} (ha : hasOrder f x a) (hb : hasOrder f x b) :
    b = a := le_antisymm (le_of_not_gt (no_order_lt ha hb)) (le_of_not_gt (no_order_lt hb ha))

private lemma nonpole_ne_zero (x : ℝ) (hx : ∀ j : ℕ, (x : ℂ) ≠ (j : ℂ)) :
    f (x : ℂ) ≠ 0 := by
  have hre (j : ℕ) : (term j (x : ℂ)).re = 1 / (x - (j : ℝ)) ^ 2 := by
    unfold term
    rw [show (j : ℂ) = ((j : ℝ) : ℂ) by norm_cast]
    norm_cast
  have hsum := Complex.re_tsum ((summable_terms (x : ℂ)).of_norm)
  have hpos : 0 < (f (x : ℂ)).re := by
    rw [f, hsum]
    have hne : x ≠ 0 := by
      intro h
      exact hx 0 (by simp [h])
    have h₀ : 0 < (term 0 (x : ℂ)).re := by
      rw [hre]
      simp only [Nat.cast_zero, sub_zero]
      exact one_div_pos.mpr (sq_pos_of_ne_zero hne)
    refine h₀.trans_le ?_
    exact (Complex.reCLM.summable ((summable_terms (x : ℂ)).of_norm)).le_tsum 0
      (fun j _ => by change 0 ≤ (term j (x : ℂ)).re; rw [hre]; positivity)
  intro h
  rw [h, Complex.zero_re] at hpos
  exact (lt_irrefl 0) hpos

private lemma nonpole_order (x : ℝ) (hx : ∀ j : ℕ, (x : ℂ) ≠ (j : ℂ)) :
    hasOrder f x 0 := by
  refine ⟨f (x : ℂ), nonpole_ne_zero x hx, ?_⟩
  simpa using ((f_diff hx).continuousAt.continuousWithinAt (s := upper)).tendsto

private lemma double_pole_limit (m : ℕ) :
    Tendsto (fun z : ℂ => (z - (m : ℂ)) ^ 2 * f z)
      (𝓝[upper] (m : ℂ)) (𝓝 1) := by
  have hm := sub_tendsto (m : ℝ)
  push_cast at hm
  have hlim := ((hm.pow 2).mul ((remainder_cont m).continuousWithinAt (s := upper)).tendsto).const_add 1
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z - (m : ℂ) ≠ 0 := sub_ne_zero.mpr (upper_ne_real hz (m : ℝ))
  rw [split_pole m z, term, mul_add, mul_one_div_cancel (pow_ne_zero _ hn)]

private lemma pole_order (m : ℕ) : hasOrder f (m : ℝ) (-2) := by
  refine ⟨1, one_ne_zero, ?_⟩
  simpa [Complex.cpow_neg, Complex.cpow_ofNat, div_inv_eq_mul, mul_comm] using double_pole_limit m

private lemma simple_poleData (x : ℝ) :
    poleData f x 1 0 ↔ ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun z : ℂ => (z - (x : ℂ)) * f z - c / (z - (x : ℂ)))
        (𝓝[upper] (x : ℂ)) (𝓝 0) := by
  constructor
  · rintro ⟨b, hb, hb1, h⟩
    exact ⟨b 0, hb, by simpa [Finset.sum_range_succ, hb1] using h⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨fun j => if j = 0 then c else 0, by simpa, by simp, ?_⟩
    simpa [Finset.sum_range_succ] using h

private lemma natural_poleData (m : ℕ) : poleData f (m : ℝ) 1 0 := by
  refine (simple_poleData _).mpr ⟨1, one_ne_zero, ?_⟩
  have hm := sub_tendsto (m : ℝ)
  push_cast at hm ⊢
  have hlim := hm.mul ((remainder_cont m).continuousWithinAt (s := upper)).tendsto
  rw [zero_mul] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z - (m : ℂ) ≠ 0 := sub_ne_zero.mpr (upper_ne_real hz (m : ℝ))
  rw [split_pole m z, term, mul_add, sq]
  field_simp [hn]
  ring

private lemma negative_nonpole : ∀ j : ℕ, ((-1 : ℝ) : ℂ) ≠ (j : ℂ) := by
  intro j h
  have he := congrArg Complex.re h
  simp at he
  linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma negative_no_poleData : ¬ poleData f (-1) 1 0 := by
  intro h
  let := upper_filter (-1)
  obtain ⟨c, hc, h⟩ := (simple_poleData _).mp h
  have hd := sub_tendsto (-1)
  have hzero : Tendsto (fun z : ℂ => (z - ((-1 : ℝ) : ℂ)) ^ 2 * f z)
      (𝓝[upper] ((-1 : ℝ) : ℂ)) (𝓝 0) := by
    simpa using (hd.pow 2).mul ((f_diff negative_nonpole).continuousAt.continuousWithinAt
      (s := upper)).tendsto
  have hcLim : Tendsto (fun z : ℂ => (z - ((-1 : ℝ) : ℂ)) ^ 2 * f z)
      (𝓝[upper] ((-1 : ℝ) : ℂ)) (𝓝 c) := by
    have hlim := (hd.mul h).add_const c
    simp only [zero_mul, zero_add] at hlim
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z - ((-1 : ℝ) : ℂ) ≠ 0 := sub_ne_zero.mpr (upper_ne_real hz (-1))
    have hcancel : (z - ((-1 : ℝ) : ℂ)) * (c / (z - ((-1 : ℝ) : ℂ))) = c := by
      field_simp
    rw [mul_sub, hcancel]
    ring
  exact hc (tendsto_nhds_unique hcLim hzero)

-- Translate by the floor of the real part to use a fixed summable bound.
private def latticeBound (n : ℤ) : ℝ := if n = 0 then 1 else 4 * (1 / (n : ℝ)^2)

private lemma latticeBound_nonneg (n : ℤ) : 0 ≤ latticeBound n := by
  unfold latticeBound
  split_ifs <;> positivity

private lemma latticeBound_summable : Summable latticeBound := by
  have hs := (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left (4 : ℝ)
  have hsingle : Summable (fun n : ℤ => if n = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by simp)
  apply (hs.add hsingle).congr
  intro n
  by_cases h : n = 0 <;> simp [latticeBound, h]

private lemma term_le_latticeBound (z : ℂ) (hz : 1 ≤ z.im) (j : ℕ) :
    ‖term j z‖ ≤ latticeBound ((j : ℤ) - ⌊z.re⌋) := by
  have hnorm : 1 ≤ ‖z - (j : ℂ)‖ := by
    have habs := Complex.abs_im_le_norm (z - (j : ℂ))
    exact hz.trans (by simpa [abs_of_nonneg (zero_le_one.trans hz)] using habs)
  unfold latticeBound
  split_ifs with hj
  · simpa [term] using reciprocal_pow_bound_pos 2 zero_lt_one hnorm
  · have hdist : |(((j : ℤ) - ⌊z.re⌋ : ℤ) : ℝ)| / 2 ≤ ‖z - (j : ℂ)‖ := by
      have h₁ : |z.re - (j : ℝ)| ≤ ‖z - (j : ℂ)‖ := by
        simpa using Complex.abs_re_le_norm (z - (j : ℂ))
      have h₂ : |z.re - (⌊z.re⌋ : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
        linarith [Int.lt_floor_add_one z.re]
      push_cast
      have h₃ := abs_sub_le (j : ℝ) z.re (⌊z.re⌋ : ℝ)
      rw [abs_sub_comm (j : ℝ) z.re] at h₃
      linarith
    have ha : 0 < |(((j : ℤ) - ⌊z.re⌋ : ℤ) : ℝ)| / 2 := by
      have hn : (((j : ℤ) - ⌊z.re⌋ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hj
      positivity
    calc
      _ ≤ 1 / (|(((j : ℤ) - ⌊z.re⌋ : ℤ) : ℝ)| / 2) ^ 2 :=
        reciprocal_pow_bound_pos 2 ha hdist
      _ = _ := by rw [div_pow, sq_abs, one_div_div]; ring

private lemma f_bounded (z : ℂ) (hz : 1 ≤ z.im) : ‖f z‖ ≤ ∑' n : ℤ, latticeBound n := by
  have hinj : Function.Injective (fun j : ℕ => (j : ℤ) - ⌊z.re⌋) := by
    intro a b h
    exact_mod_cast (show (a : ℤ) = (b : ℤ) from sub_left_injective h)
  exact (norm_tsum_le_tsum_norm (summable_terms z)).trans
    ((summable_terms z).tsum_le_tsum_of_inj _ hinj (fun _ _ => latticeBound_nonneg _)
      (term_le_latticeBound z hz) latticeBound_summable)

private lemma decay :
    Tendsto (fun z : ℂ => f z / z ^ ((1 : ℝ) : ℂ))
      (comap (fun z : ℂ => ‖z‖) atTop ⊓ principal {z : ℂ | 1 ≤ z.im}) (𝓝 0) := by
  let l := comap (fun z : ℂ => ‖z‖) atTop ⊓ principal {z : ℂ | 1 ≤ z.im}
  let M := ∑' n : ℤ, latticeBound n
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) l atTop :=
    (tendsto_comap : Tendsto (fun z : ℂ => ‖z‖) _ _).mono_left inf_le_left
  have hdecay : Tendsto (fun z : ℂ => M / ‖z‖) l (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hnorm).const_mul M
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_ hdecay
  have hh : ∀ᶠ z : ℂ in l, 1 ≤ z.im :=
    (show l ≤ principal {z : ℂ | 1 ≤ z.im} from inf_le_right) (by simp)
  filter_upwards [hh] with z hz
  simp only [Complex.ofReal_one, Complex.cpow_one, norm_div]
  exact div_le_div_of_nonneg_right (f_bounded z hz) (norm_nonneg z)

end
end CarlsonCounterexample

open CarlsonCounterexample in
theorem OMA.solution : type_of% @OMA.S_mo_396186.main := by
  intro h
  have hdiff : DifferentiableOn ℂ f OMA.S_mo_396186.upper := by
    intro z hz
    exact (f_diff (fun j => by simpa using upper_ne_real hz (j : ℝ))).differentiableWithinAt
  have hord : ∀ x : ℝ, ∃ m : ℤ, OMA.S_mo_396186.hasOrder f x (m : ℝ) ∧
      ∀ t : ℝ, OMA.S_mo_396186.hasOrder f x t → t = (m : ℝ) := by
    intro x
    by_cases hx : ∃ j : ℕ, (x : ℂ) = (j : ℂ)
    · obtain ⟨j, hj⟩ := hx
      have he : x = (j : ℝ) := by exact_mod_cast hj
      subst x
      have h := pole_order j
      exact ⟨-2, by simpa using h, fun t ht => by simpa using unique_order h ht⟩
    · have h := nonpole_order x (fun j hj => hx ⟨j, hj⟩)
      exact ⟨0, by simpa using h, fun t ht => by simpa using unique_order h ht⟩
  exact negative_no_poleData (by
    simpa using h f hdiff hord ⟨1, zero_lt_one, decay⟩ 1 0 natural_poleData (-1) (by decide))
