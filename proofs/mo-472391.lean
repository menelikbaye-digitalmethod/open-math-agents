import OMAStatements.S_mo_472391

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace MO472391

/-! ### Section 1: Parameterized Cantor map and Cantor sets -/

noncomputable def cantorTerm (r : ℝ) (b : ℕ → Bool) (m : ℕ) : ℝ :=
  (if b m then 1 - r else 0) * r ^ m

noncomputable def cantorMap (r : ℝ) (b : ℕ → Bool) : ℝ :=
  ∑' m, cantorTerm r b m

def cantorSet (r : ℝ) : Set ℝ :=
  Set.range (cantorMap r)

lemma cantorTerm_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (b : ℕ → Bool) (m : ℕ) :
    0 ≤ cantorTerm r b m := by
  unfold cantorTerm
  split_ifs
  · exact mul_nonneg (sub_nonneg.mpr hr1) (pow_nonneg hr0 m)
  · simp

lemma cantorTerm_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (b : ℕ → Bool) (m : ℕ) :
    cantorTerm r b m ≤ (1 - r) * r ^ m := by
  unfold cantorTerm
  split_ifs
  · exact le_rfl
  · rw [zero_mul]
    exact mul_nonneg (sub_nonneg.mpr hr1) (pow_nonneg hr0 m)

lemma summable_cantorTerm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : ℕ → Bool) :
    Summable (cantorTerm r b) := by
  have hgeom : Summable (fun m : ℕ => (1 - r) * r ^ m) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (1 - r)
  exact Summable.of_nonneg_of_le (cantorTerm_nonneg hr0 hr1.le b) (cantorTerm_le hr0 hr1.le b) hgeom

lemma tsum_geom_scaled {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' m : ℕ, (1 - r) * r ^ m) = 1 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  exact mul_inv_cancel₀ hne

lemma cantorMap_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : ℕ → Bool) :
    0 ≤ cantorMap r b :=
  tsum_nonneg (cantorTerm_nonneg hr0 hr1.le b)

lemma cantorMap_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : ℕ → Bool) :
    cantorMap r b ≤ 1 := by
  calc
    cantorMap r b ≤ ∑' m : ℕ, (1 - r) * r ^ m :=
      (summable_cantorTerm hr0 hr1 b).tsum_le_tsum (cantorTerm_le hr0 hr1.le b)
        ((summable_geometric_of_lt_one hr0 hr1).mul_left (1 - r))
    _ = 1 := tsum_geom_scaled hr0 hr1

lemma cantorMap_false {r : ℝ} : cantorMap r (fun _ => false) = 0 := by
  simp [cantorMap, cantorTerm]

lemma cantorMap_true {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    cantorMap r (fun _ => true) = 1 := by
  simpa [cantorMap, cantorTerm] using tsum_geom_scaled hr0 hr1

lemma cantorMap_tail_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : ℕ → Bool) (N : ℕ) :
    0 ≤ ∑' m, cantorTerm r b (m + N) :=
  tsum_nonneg fun m => cantorTerm_nonneg hr0 hr1.le b (m + N)

lemma cantorMap_tail_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : ℕ → Bool) (N : ℕ) :
    (∑' m, cantorTerm r b (m + N)) ≤ r ^ N := by
  have hsum : Summable (fun m => cantorTerm r b (m + N)) :=
    (summable_cantorTerm hr0 hr1 b).comp_injective (add_left_injective N)
  have hdom : Summable (fun m : ℕ => ((1 - r) * r ^ N) * r ^ m) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  calc
    (∑' m, cantorTerm r b (m + N)) ≤ ∑' m : ℕ, ((1 - r) * r ^ N) * r ^ m := by
      refine hsum.tsum_le_tsum (fun m => ?_) hdom
      have := cantorTerm_le hr0 hr1.le b (m + N)
      rw [pow_add] at this
      linarith
    _ = ((1 - r) * r ^ N) * (1 - r)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    _ = r ^ N := by
      have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
      field_simp [hne]

lemma cantorMap_eq_sum_add_tail {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : ℕ → Bool) (N : ℕ) :
    cantorMap r b = (∑ i ∈ Finset.range N, cantorTerm r b i) + ∑' m, cantorTerm r b (m + N) :=
  ((summable_cantorTerm hr0 hr1 b).sum_add_tsum_nat_add N).symm

lemma continuous_cantorMap {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (cantorMap r) := by
  rw [continuous_iff_continuousAt]
  intro b
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have htend : Tendsto (fun N : ℕ => r ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  have hopen : IsOpen { b' : ℕ → Bool | ∀ i < N, b' i = b i } := by
    have : { b' : ℕ → Bool | ∀ i < N, b' i = b i } =
        ⋂ i ∈ Finset.range N, { b' : ℕ → Bool | b' i = b i } := by
      ext b'
      simp [Finset.mem_range]
    rw [this]
    refine isOpen_biInter_finset fun i _ => ?_
    exact (isOpen_discrete ({b i} : Set Bool)).preimage (continuous_apply (A := fun _ : ℕ => Bool) i)
  filter_upwards [hopen.mem_nhds (fun _ _ => rfl)] with b' hb'
  rw [Real.dist_eq, cantorMap_eq_sum_add_tail hr0 hr1 b' N, cantorMap_eq_sum_add_tail hr0 hr1 b N]
  have hsum_eq : ∑ i ∈ Finset.range N, cantorTerm r b' i = ∑ i ∈ Finset.range N, cantorTerm r b i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [cantorTerm, hb' i (Finset.mem_range.mp hi)]
  rw [hsum_eq, add_sub_add_left_eq_sub]
  have h1 := cantorMap_tail_nonneg hr0 hr1 b' N
  have h2 := cantorMap_tail_le hr0 hr1 b' N
  have h3 := cantorMap_tail_nonneg hr0 hr1 b N
  have h4 := cantorMap_tail_le hr0 hr1 b N
  rw [abs_lt]
  constructor <;> linarith

lemma isCompact_cantorSet {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsCompact (cantorSet r) := by
  simpa [cantorSet] using isCompact_range (continuous_cantorMap hr0 hr1)

lemma isClosed_cantorSet {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsClosed (cantorSet r) :=
  (isCompact_cantorSet hr0 hr1).isClosed

lemma exists_first_diff {b b' : ℕ → Bool} (hne : b ≠ b') :
    ∃ m : ℕ, (∀ i < m, b i = b' i) ∧ b m ≠ b' m := by
  classical
  have hex : ∃ n : ℕ, b n ≠ b' n := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  intro i hi
  by_contra h
  exact Nat.find_min hex hi h

lemma cantorMap_diff_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {b b' : ℕ → Bool} {m : ℕ}
    (hpre : ∀ i < m, b i = b' i) (hbm : b m = false) (hb'm : b' m = true) :
    (1 - 2 * r) * r ^ m ≤ cantorMap r b' - cantorMap r b ∧
      cantorMap r b' - cantorMap r b ≤ r ^ m := by
  rw [cantorMap_eq_sum_add_tail hr0 hr1 b' (m + 1), cantorMap_eq_sum_add_tail hr0 hr1 b (m + 1)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hsum_eq : ∑ i ∈ Finset.range m, cantorTerm r b' i = ∑ i ∈ Finset.range m, cantorTerm r b i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [cantorTerm, (hpre i (Finset.mem_range.mp hi)).symm]
  rw [hsum_eq]
  have htm : cantorTerm r b m = 0 := by simp [cantorTerm, hbm]
  have ht'm : cantorTerm r b' m = (1 - r) * r ^ m := by simp [cantorTerm, hb'm]
  rw [htm, ht'm]
  have h1 := cantorMap_tail_nonneg hr0 hr1 b' (m + 1)
  have h2 := cantorMap_tail_le hr0 hr1 b' (m + 1)
  have h3 := cantorMap_tail_nonneg hr0 hr1 b (m + 1)
  have h4 := cantorMap_tail_le hr0 hr1 b (m + 1)
  rw [pow_succ'] at h2 h4
  constructor <;> linarith

lemma cantorMap_injective {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    Function.Injective (cantorMap r) := by
  intro b b' hEq
  by_contra hne
  obtain ⟨m, hpre, hdiff⟩ := exists_first_diff hne
  have hr1 : r < 1 := by linarith
  have hpos : 0 < (1 - 2 * r) * r ^ m := mul_pos (by linarith) (pow_pos hr0 m)
  cases hbm : b m <;> cases hb'm : b' m
  · exact hdiff (by rw [hbm, hb'm])
  · have ⟨hlo, _⟩ := cantorMap_diff_bounds hr0.le hr1 hpre hbm hb'm
    linarith
  · have ⟨hlo, _⟩ := cantorMap_diff_bounds hr0.le hr1 (fun i hi => (hpre i hi).symm) hb'm hbm
    linarith
  · exact hdiff (by rw [hbm, hb'm])

lemma cantorMap_half_le_of_le {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) {b b' : ℕ → Bool}
    (hle : cantorMap r b ≤ cantorMap r b') :
    cantorMap (1 / 2) b ≤ cantorMap (1 / 2) b' := by
  by_cases hEq : b = b'
  · rw [hEq]
  · obtain ⟨m, hpre, hdiff⟩ := exists_first_diff hEq
    have hr1 : r < 1 := by linarith
    cases hbm : b m <;> cases hb'm : b' m
    · exact False.elim (hdiff (by rw [hbm, hb'm]))
    · have ⟨hlo, _⟩ := cantorMap_diff_bounds (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) hpre hbm hb'm
      linarith
    · have ⟨hlo, _⟩ := cantorMap_diff_bounds hr0.le hr1 (fun i hi => (hpre i hi).symm) hb'm hbm
      have hpos : 0 < (1 - 2 * r) * r ^ m := mul_pos (by linarith) (pow_pos hr0 m)
      linarith
    · exact False.elim (hdiff (by rw [hbm, hb'm]))

noncomputable def binRem (y : ℝ) : ℕ → ℝ
  | 0 => y
  | n + 1 => if (1 / 2 : ℝ) ≤ binRem y n then 2 * binRem y n - 1 else 2 * binRem y n

noncomputable def binDigits (y : ℝ) (n : ℕ) : Bool :=
  if (1 / 2 : ℝ) ≤ binRem y n then true else false

lemma binRem_spec {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∀ n : ℕ, 0 ≤ binRem y n ∧ binRem y n ≤ 1 ∧
      (∑ i ∈ Finset.range n, cantorTerm (1 / 2) (binDigits y) i) +
        binRem y n * (1 / 2 : ℝ) ^ n = y := by
  intro n
  induction n with
  | zero =>
    simp [binRem, hy0, hy1]
  | succ n ih =>
    rcases ih with ⟨h0, h1, hsum⟩
    rw [Finset.sum_range_succ]
    by_cases hhalf : (1 / 2 : ℝ) ≤ binRem y n
    · have hrem : binRem y (n + 1) = 2 * binRem y n - 1 := by simp only [binRem, if_pos hhalf]
      have hterm : cantorTerm (1 / 2) (binDigits y) n = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
        simp only [cantorTerm, binDigits, if_pos hhalf, ↓reduceIte]
        ring
      rw [hrem, hterm, pow_succ']
      exact ⟨by linarith, by linarith, by linarith⟩
    · have hrem : binRem y (n + 1) = 2 * binRem y n := by simp only [binRem, if_neg hhalf]
      have hterm : cantorTerm (1 / 2) (binDigits y) n = 0 := by
        simp only [cantorTerm, binDigits, if_neg hhalf, Bool.false_eq_true, ↓reduceIte, zero_mul]
      rw [hrem, hterm, pow_succ']
      exact ⟨by linarith, by linarith, by linarith⟩

lemma Icc_subset_range_cantorMap_half :
    Set.Icc (0 : ℝ) 1 ⊆ Set.range (cantorMap (1 / 2)) := by
  intro y hy
  refine ⟨binDigits y, ?_⟩
  have hsum : HasSum (cantorTerm (1 / 2) (binDigits y)) (cantorMap (1 / 2) (binDigits y)) :=
    (summable_cantorTerm (by norm_num) (by norm_num) _).hasSum
  have ht1 : Tendsto (fun n => ∑ i ∈ Finset.range n, cantorTerm (1 / 2) (binDigits y) i)
      atTop (𝓝 (cantorMap (1 / 2) (binDigits y))) := hsum.tendsto_sum_nat
  have ht2 : Tendsto (fun n => ∑ i ∈ Finset.range n, cantorTerm (1 / 2) (binDigits y) i)
      atTop (𝓝 y) := by
    have hrem_tend : Tendsto (fun n : ℕ => binRem y n * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => ?_) (fun n => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      · have ⟨h0, _, _⟩ := binRem_spec hy.1 hy.2 n
        exact mul_nonneg h0 (by positivity)
      · have ⟨_, h1, _⟩ := binRem_spec hy.1 hy.2 n
        calc
          binRem y n * (1 / 2 : ℝ) ^ n ≤ 1 * (1 / 2 : ℝ) ^ n := by gcongr
          _ = (1 / 2 : ℝ) ^ n := one_mul _
    have hsub : Tendsto (fun n : ℕ => y - binRem y n * (1 / 2 : ℝ) ^ n) atTop (𝓝 (y - 0)) :=
      tendsto_const_nhds.sub hrem_tend
    rw [sub_zero] at hsub
    refine hsub.congr fun n => ?_
    have ⟨_, _, hs⟩ := binRem_spec hy.1 hy.2 n
    linarith
  exact tendsto_nhds_unique ht1 ht2

lemma ediam_Icc_le (u v : ℝ) :
    Metric.ediam (Set.Icc u v) ≤ ENNReal.ofReal (v - u) := by
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma hausdorffMeasure_cantorSet_eq_zero {r d : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hd0 : 0 < d)
    (hdim : 2 * r ^ d < 1) :
    Measure.hausdorffMeasure d (cantorSet r) = 0 := by
  let p : ∀ n : ℕ, (Fin n → Bool) → ℝ :=
    fun n w => ∑ i : Fin n, (if w i then 1 - r else 0) * r ^ (i : ℕ)
  let t : ∀ n : ℕ, (Fin n → Bool) → Set ℝ :=
    fun n w => Set.Icc (p n w) (p n w + r ^ n)
  let rad : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (r ^ n)
  have hrad : Tendsto rad atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
    simpa [rad, Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
  have ht : ∀ᶠ n in atTop, ∀ w : Fin n → Bool, Metric.ediam (t n w) ≤ rad n := by
    refine Eventually.of_forall fun n w => ?_
    have h := ediam_Icc_le (p n w) (p n w + r ^ n)
    simp only [add_sub_cancel_left] at h
    exact h
  have hst : ∀ᶠ n in atTop, cantorSet r ⊆ ⋃ w : Fin n → Bool, t n w := by
    refine Eventually.of_forall fun n x hx => ?_
    rcases hx with ⟨b, rfl⟩
    refine Set.mem_iUnion.mpr ⟨fun i : Fin n => b i, ?_⟩
    rw [cantorMap_eq_sum_add_tail hr0.le hr1 b n]
    have hpeq : p n (fun i : Fin n => b i) = ∑ i ∈ Finset.range n, cantorTerm r b i := by
      simpa [p, cantorTerm] using Fin.sum_univ_eq_sum_range (fun i => cantorTerm r b i) n
    change _ ∈ Set.Icc (p n (fun i : Fin n => b i)) (p n (fun i : Fin n => b i) + r ^ n)
    rw [hpeq]
    exact ⟨by linarith [cantorMap_tail_nonneg hr0.le hr1 b n],
      by linarith [cantorMap_tail_le hr0.le hr1 b n]⟩
  have hbound := Measure.hausdorffMeasure_le_liminf_sum d (cantorSet r) rad hrad t ht hst
  have hsum_le : ∀ n : ℕ,
      (∑ w : Fin n → Bool, Metric.ediam (t n w) ^ d) ≤ ENNReal.ofReal ((2 * r ^ d) ^ n) := by
    intro n
    have hterm : ∀ w : Fin n → Bool,
        Metric.ediam (t n w) ^ d ≤ ENNReal.ofReal ((r ^ d) ^ n) := by
      intro w
      have h1 : Metric.ediam (t n w) ≤ ENNReal.ofReal (r ^ n) := by
        have h := ediam_Icc_le (p n w) (p n w + r ^ n)
        simp only [add_sub_cancel_left] at h
        exact h
      calc
        Metric.ediam (t n w) ^ d ≤ (ENNReal.ofReal (r ^ n)) ^ d :=
          ENNReal.rpow_le_rpow h1 hd0.le
        _ = ENNReal.ofReal ((r ^ n) ^ d) := ENNReal.ofReal_rpow_of_pos (pow_pos hr0 n)
        _ = ENNReal.ofReal ((r ^ d) ^ n) := by
          congr 1
          rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr0.le, mul_comm,
            Real.rpow_mul hr0.le, Real.rpow_natCast]
    calc
      (∑ w : Fin n → Bool, Metric.ediam (t n w) ^ d)
          ≤ ∑ _w : Fin n → Bool, ENNReal.ofReal ((r ^ d) ^ n) :=
        Finset.sum_le_sum fun w _ => hterm w
      _ = (Fintype.card (Fin n → Bool) : ℝ≥0∞) * ENNReal.ofReal ((r ^ d) ^ n) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal ((r ^ d) ^ n) := by
        simp [Fintype.card_bool, Fintype.card_fin]
      _ = ENNReal.ofReal ((2 * r ^ d) ^ n) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  have htend0 : Tendsto (fun n : ℕ => ENNReal.ofReal ((2 * r ^ d) ^ n)) atTop (𝓝 0) := by
    have h0 : 0 ≤ 2 * r ^ d := by positivity
    have h1 : Tendsto (fun n : ℕ => (2 * r ^ d) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h0 hdim
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
  have hlim0 : liminf (fun n => ∑ w : Fin n → Bool, Metric.ediam (t n w) ^ d) atTop = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      liminf (fun n => ∑ w : Fin n → Bool, Metric.ediam (t n w) ^ d) atTop
          ≤ liminf (fun n => ENNReal.ofReal ((2 * r ^ d) ^ n)) atTop :=
        liminf_le_liminf (Eventually.of_forall hsum_le)
      _ = 0 := htend0.liminf_eq
  exact le_antisymm (hbound.trans hlim0.le) bot_le

open Classical in
noncomputable def cantorProj (x : ℝ) : ℝ :=
  if h : x ∈ cantorSet (1 / 3) then cantorMap (1 / 2) h.choose else 0

lemma cantorProj_cantorMap (b : ℕ → Bool) :
    cantorProj (cantorMap (1 / 3) b) = cantorMap (1 / 2) b := by
  have hmem : cantorMap (1 / 3) b ∈ cantorSet (1 / 3) := ⟨b, rfl⟩
  simp only [cantorProj, hmem, ↓reduceDIte]
  have hinj := cantorMap_injective (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1 / 2)
  rw [hinj hmem.choose_spec]

lemma holderOnWith_cantorProj :
    HolderOnWith (2 : ℝ≥0) (1 / 2 : ℝ≥0) cantorProj (cantorSet (1 / 3)) := by
  intro x hx y hy
  rcases hx with ⟨b, rfl⟩
  rcases hy with ⟨b', rfl⟩
  rw [cantorProj_cantorMap, cantorProj_cantorMap]
  by_cases hEq : b = b'
  · subst hEq
    simp
  · obtain ⟨m, hpre, hdiff⟩ := exists_first_diff hEq
    have hbound : dist (cantorMap (1 / 2) b) (cantorMap (1 / 2) b') ≤
        2 * (dist (cantorMap (1 / 3) b) (cantorMap (1 / 3) b')) ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      have hdist_le : ∀ {u v : ℕ → Bool}, (∀ i < m, u i = v i) → u m = false → v m = true →
          |cantorMap (1 / 2) v - cantorMap (1 / 2) u| ≤
            2 * |cantorMap (1 / 3) v - cantorMap (1 / 3) u| ^ (1 / 2 : ℝ) := by
        intro u v hp hu hv
        have ⟨hlo2, hhi2⟩ := cantorMap_diff_bounds (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) hp hu hv
        have ⟨hlo3, _⟩ := cantorMap_diff_bounds (by norm_num : (0 : ℝ) ≤ 1 / 3)
          (by norm_num : (1 / 3 : ℝ) < 1) hp hu hv
        have habs2 : |cantorMap (1 / 2) v - cantorMap (1 / 2) u| ≤ (1 / 2 : ℝ) ^ m := by
          rw [abs_of_nonneg (by linarith)]
          exact hhi2
        have h3pos : (0 : ℝ) ≤ (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ m := by positivity
        have habs3 : (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ m ≤ |cantorMap (1 / 3) v - cantorMap (1 / 3) u| := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        have hsq : ((1 / 2 : ℝ) ^ m) ^ 2 ≤ 4 * |cantorMap (1 / 3) v - cantorMap (1 / 3) u| := by
          have hpow : ((1 / 2 : ℝ) ^ m) ^ 2 = (1 / 4 : ℝ) ^ m := by
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
          have hpow_le : (1 / 4 : ℝ) ^ m ≤ (1 / 3 : ℝ) ^ m :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) m
          calc
            ((1 / 2 : ℝ) ^ m) ^ 2 = (1 / 4 : ℝ) ^ m := hpow
            _ ≤ (1 / 3 : ℝ) ^ m := hpow_le
            _ ≤ 4 * ((1 / 3 : ℝ) * (1 / 3 : ℝ) ^ m) := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) m]
            _ ≤ 4 * |cantorMap (1 / 3) v - cantorMap (1 / 3) u| := by linarith
        have hsqrt : (1 / 2 : ℝ) ^ m ≤ 2 * |cantorMap (1 / 3) v - cantorMap (1 / 3) u| ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          have hle_sqrt := Real.sqrt_le_sqrt hsq
          rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num)] at hle_sqrt
          have hsqrt4 : Real.sqrt 4 = 2 := by norm_num
          rwa [hsqrt4] at hle_sqrt
        exact habs2.trans hsqrt
      rw [Real.dist_eq, Real.dist_eq]
      have hhalf_coe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      rw [hhalf_coe]
      cases hbm : b m <;> cases hb'm : b' m
      · exact False.elim (hdiff (by rw [hbm, hb'm]))
      · rw [abs_sub_comm (cantorMap (1 / 2) b), abs_sub_comm (cantorMap (1 / 3) b)]
        exact hdist_le hpre hbm hb'm
      · exact hdist_le (fun i hi => (hpre i hi).symm) hb'm hbm
      · exact False.elim (hdiff (by rw [hbm, hb'm]))
    rw [edist_dist, edist_dist]
    have hcoe : ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have hhalf_nn : (0 : ℝ) ≤ ((1 / 2 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    rw [hcoe, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hhalf_nn,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hbound

lemma hausdorffMeasure_half_cantorSet_third_ne_zero :
    Measure.hausdorffMeasure (1 / 2 : ℝ) (cantorSet (1 / 3)) ≠ 0 := by
  have himg : Set.Icc (0 : ℝ) 1 ⊆ cantorProj '' cantorSet (1 / 3) := by
    intro y hy
    obtain ⟨b, rfl⟩ := Icc_subset_range_cantorMap_half hy
    exact ⟨cantorMap (1 / 3) b, ⟨b, rfl⟩, cantorProj_cantorMap b⟩
  have h1 : (1 : ℝ≥0∞) ≤ Measure.hausdorffMeasure 1 (cantorProj '' cantorSet (1 / 3)) := by
    calc
      (1 : ℝ≥0∞) = volume (Set.Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
      _ = Measure.hausdorffMeasure 1 (Set.Icc (0 : ℝ) 1) := by rw [hausdorffMeasure_real]
      _ ≤ Measure.hausdorffMeasure 1 (cantorProj '' cantorSet (1 / 3)) := measure_mono himg
  have h2 := holderOnWith_cantorProj.hausdorffMeasure_image_le
    (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1)
  have h3 : (1 : ℝ≥0∞) ≤ ((2 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) *
      Measure.hausdorffMeasure (1 / 2 : ℝ) (cantorSet (1 / 3)) := by
    have := h1.trans h2
    simpa using this
  intro hzero
  rw [hzero, mul_zero] at h3
  exact one_ne_zero (le_antisymm h3 bot_le)

/-! ### Section 2: Devil's staircase `g` for `cantorSet (1 / 9)` -/

noncomputable def g (x : ℝ) : ℝ :=
  if x < 0 then 0 else sSup (cantorMap (1 / 2) '' { b | cantorMap (1 / 9) b ≤ x })

lemma g_set_nonempty {x : ℝ} (hx : 0 ≤ x) :
    (cantorMap (1 / 2) '' { b | cantorMap (1 / 9) b ≤ x }).Nonempty :=
  ⟨cantorMap (1 / 2) (fun _ => false), fun _ => false, by simpa [cantorMap_false] using hx, rfl⟩

lemma g_set_bddAbove (x : ℝ) :
    BddAbove (cantorMap (1 / 2) '' { b | cantorMap (1 / 9) b ≤ x }) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨b, _, rfl⟩
  exact cantorMap_le_one (by norm_num) (by norm_num) b

lemma g_nonneg (x : ℝ) : 0 ≤ g x := by
  unfold g
  split_ifs with h
  · exact le_rfl
  · push Not at h
    refine le_csSup_of_le (g_set_bddAbove x) ?_ (le_refl 0)
    exact ⟨fun _ => false, by simpa [cantorMap_false] using h, cantorMap_false⟩

lemma g_le_one (x : ℝ) : g x ≤ 1 := by
  unfold g
  split_ifs with h
  · norm_num
  · push Not at h
    refine csSup_le (g_set_nonempty h) ?_
    rintro _ ⟨b, _, rfl⟩
    exact cantorMap_le_one (by norm_num) (by norm_num) b

lemma g_mono : Monotone g := by
  intro x y hxy
  unfold g
  split_ifs with hx hy hy
  · exact le_rfl
  · push Not at hy
    refine le_csSup_of_le (g_set_bddAbove y) ?_ (le_refl 0)
    exact ⟨fun _ => false, by simpa [cantorMap_false] using hy, cantorMap_false⟩
  · linarith
  · push Not at hx hy
    refine csSup_le_csSup (g_set_bddAbove y) (g_set_nonempty hx) ?_
    refine Set.image_mono fun b hb => hb.trans hxy

lemma g_cantorMap (b : ℕ → Bool) :
    g (cantorMap (1 / 9) b) = cantorMap (1 / 2) b := by
  have h0 : 0 ≤ cantorMap (1 / 9) b := cantorMap_nonneg (by norm_num) (by norm_num) b
  unfold g
  rw [if_neg (not_lt.mpr h0)]
  refine le_antisymm ?_ ?_
  · refine csSup_le (g_set_nonempty h0) ?_
    rintro _ ⟨b', hb', rfl⟩
    exact cantorMap_half_le_of_le (by norm_num) (by norm_num) hb'
  · exact le_csSup (g_set_bddAbove _)
      ⟨b, (le_rfl : cantorMap (1 / 9) b ≤ cantorMap (1 / 9) b), rfl⟩

lemma g_zero : g 0 = 0 := by
  simpa [cantorMap_false] using g_cantorMap (fun _ => false)

lemma g_one : g 1 = 1 := by
  have h9 : cantorMap (1 / 9) (fun _ => true) = 1 := cantorMap_true (by norm_num) (by norm_num)
  have h2 : cantorMap (1 / 2) (fun _ => true) = 1 := cantorMap_true (by norm_num) (by norm_num)
  have h := g_cantorMap (fun _ => true)
  rw [h9, h2] at h
  exact h

lemma Icc_subset_range_g : Set.Icc (0 : ℝ) 1 ⊆ Set.range g := by
  intro y hy
  obtain ⟨b, rfl⟩ := Icc_subset_range_cantorMap_half hy
  exact ⟨cantorMap (1 / 9) b, g_cantorMap b⟩

lemma continuous_g : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hup : ∃ δ₂ > 0, ∀ t, t < x + δ₂ → g t < g x + ε := by
    by_cases htop : 1 < g x + ε
    · exact ⟨1, one_pos, fun t _ => (g_le_one t).trans_lt htop⟩
    · push Not at htop
      have hmem : g x + ε / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [g_nonneg x], by linarith⟩
      obtain ⟨t₂, ht₂⟩ := Icc_subset_range_g hmem
      have hxt₂ : x < t₂ := by
        by_contra hle
        push Not at hle
        have := g_mono hle
        linarith
      refine ⟨t₂ - x, sub_pos.mpr hxt₂, fun t ht => ?_⟩
      have hle : g t ≤ g t₂ := g_mono (by linarith)
      linarith
  have hlo : ∃ δ₁ > 0, ∀ t, x - δ₁ < t → g x - ε < g t := by
    by_cases hbot : g x - ε < 0
    · exact ⟨1, one_pos, fun t _ => hbot.trans_le (g_nonneg t)⟩
    · push Not at hbot
      have hmem : g x - ε / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [g_le_one x]⟩
      obtain ⟨t₁, ht₁⟩ := Icc_subset_range_g hmem
      have ht₁x : t₁ < x := by
        by_contra hle
        push Not at hle
        have := g_mono hle
        linarith
      refine ⟨x - t₁, sub_pos.mpr ht₁x, fun t ht => ?_⟩
      have hle : g t₁ ≤ g t := g_mono (by linarith)
      linarith
  rcases hlo with ⟨δ₁, hδ₁, hlo⟩
  rcases hup with ⟨δ₂, hδ₂, hup⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht => ?_⟩
  rw [Real.dist_eq] at ht ⊢
  rw [abs_lt] at ht ⊢
  constructor
  · have := hlo t (by linarith [min_le_left δ₁ δ₂])
    linarith
  · have := hup t (by linarith [min_le_right δ₁ δ₂])
    linarith

lemma hasDerivAt_g_zero {x : ℝ} (hx0 : 0 < x) (hxC : x ∉ cantorSet (1 / 9)) :
    HasDerivAt g 0 x := by
  have hopen : IsOpen ((cantorSet (1 / 9))ᶜ ∩ Set.Ioi 0) :=
    (isClosed_cantorSet (by norm_num) (by norm_num)).isOpen_compl.inter isOpen_Ioi
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x ⟨hxC, hx0⟩
  have hconst : g =ᶠ[𝓝 x] fun _ => g x := by
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
    have hysub := hball hy
    have hy0 : 0 < y := hysub.2
    unfold g
    rw [if_neg (not_lt.mpr hy0.le), if_neg (not_lt.mpr hx0.le)]
    congr 2
    ext b
    change cantorMap (1 / 9) b ≤ y ↔ cantorMap (1 / 9) b ≤ x
    constructor <;> intro hb
    · by_contra hgt
      have hgt' : x < cantorMap (1 / 9) b := not_le.mp hgt
      have hdist : dist (cantorMap (1 / 9) b) x < δ := by
        rw [Real.dist_eq, abs_lt]
        have hyb := Metric.mem_ball.mp hy
        rw [Real.dist_eq, abs_lt] at hyb
        constructor <;> linarith
      exact (hball hdist).1 ⟨b, rfl⟩
    · by_contra hgt
      have hgt' : y < cantorMap (1 / 9) b := not_le.mp hgt
      have hdist : dist (cantorMap (1 / 9) b) x < δ := by
        rw [Real.dist_eq, abs_lt]
        have hyb := Metric.mem_ball.mp hy
        rw [Real.dist_eq, abs_lt] at hyb
        constructor <;> linarith
      exact (hball hdist).1 ⟨b, rfl⟩
  exact (hasDerivAt_const x (g x)).congr_of_eventuallyEq hconst

/-! ### Section 3: Piecewise rescaling `gapFn a b` on an open interval `(a, b)` -/

noncomputable def gapN (a b : ℝ) : ℕ :=
  Nat.ceil (2 / (b - a)) + 1

noncomputable def gapPt (a b : ℝ) (r : ℕ) : ℝ :=
  ((b - a) * (gapN a b : ℝ)) / (2 * ((gapN a b : ℝ) + (r : ℝ)))

noncomputable def subFn (u v x : ℝ) : ℝ :=
  u + (v - u) * g ((x - u) / (v - u))

noncomputable def gapIdx (a b t : ℝ) : ℕ :=
  Nat.floor (((b - a) * (gapN a b : ℝ)) / (2 * t) - (gapN a b : ℝ))

noncomputable def gapFn (a b x : ℝ) : ℝ :=
  if x ≤ (a + b) / 2 then
    let r := gapIdx a b (x - a)
    subFn (a + gapPt a b (r + 1)) (a + gapPt a b r) x
  else
    let r := gapIdx a b (b - x)
    subFn (b - gapPt a b r) (b - gapPt a b (r + 1)) x

def badGap (a b : ℝ) : Set ℝ :=
  {(a + b) / 2} ∪
    ⋃ r : ℕ, {a + gapPt a b r, b - gapPt a b r} ∪
      ((fun t => (a + gapPt a b (r + 1)) + (gapPt a b r - gapPt a b (r + 1)) * t) '' cantorSet (1 / 9)) ∪
      ((fun t => (b - gapPt a b r) + (gapPt a b r - gapPt a b (r + 1)) * t) '' cantorSet (1 / 9))

lemma gapN_pos (a b : ℝ) : (0 : ℝ) < (gapN a b : ℝ) := by
  unfold gapN
  positivity

lemma two_le_len_mul_gapN {a b : ℝ} (hab : a < b) :
    2 ≤ (b - a) * (gapN a b : ℝ) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hceil : 2 / (b - a) ≤ (gapN a b : ℝ) := by
    unfold gapN
    push_cast
    linarith [Nat.le_ceil (2 / (b - a))]
  calc
    (2 : ℝ) = (b - a) * (2 / (b - a)) := by field_simp [hL.ne']
    _ ≤ (b - a) * (gapN a b : ℝ) := mul_le_mul_of_nonneg_left hceil hL.le

lemma gapPt_pos {a b : ℝ} (hab : a < b) (r : ℕ) : 0 < gapPt a b r := by
  unfold gapPt
  have hL : 0 < b - a := sub_pos.mpr hab
  have hN : (0 : ℝ) < (gapN a b : ℝ) := gapN_pos a b
  positivity

lemma gapPt_zero {a b : ℝ} : gapPt a b 0 = (b - a) / 2 := by
  unfold gapPt
  have hN : (gapN a b : ℝ) ≠ 0 := (gapN_pos a b).ne'
  simp only [Nat.cast_zero, add_zero]
  field_simp [hN]

lemma gapPt_strictAnti {a b : ℝ} (hab : a < b) : StrictAnti (gapPt a b) := by
  intro r s hrs
  unfold gapPt
  have hL : 0 < b - a := sub_pos.mpr hab
  have hN : (0 : ℝ) < (gapN a b : ℝ) := gapN_pos a b
  have hnum : 0 < (b - a) * (gapN a b : ℝ) := mul_pos hL hN
  have hden1 : 0 < 2 * ((gapN a b : ℝ) + (r : ℝ)) := by positivity
  have hden2 : 2 * ((gapN a b : ℝ) + (r : ℝ)) < 2 * ((gapN a b : ℝ) + (s : ℝ)) := by
    have : (r : ℝ) < (s : ℝ) := Nat.cast_lt.mpr hrs
    linarith
  exact div_lt_div_of_pos_left hnum hden1 hden2

lemma gapPt_diff_le_two_mul_sq {a b : ℝ} (hab : a < b) (r : ℕ) :
    gapPt a b r - gapPt a b (r + 1) ≤ 2 * (gapPt a b (r + 1)) ^ 2 := by
  unfold gapPt
  have hL : 0 < b - a := sub_pos.mpr hab
  have hN1 : (1 : ℝ) ≤ (gapN a b : ℝ) := by
    unfold gapN
    push_cast
    linarith
  have hN : (0 : ℝ) < (gapN a b : ℝ) := by linarith
  have hLN : 2 ≤ (b - a) * (gapN a b : ℝ) := two_le_len_mul_gapN hab
  have hd1 : 0 < (gapN a b : ℝ) + (r : ℝ) := by positivity
  have hd2 : 0 < (gapN a b : ℝ) + ((r + 1 : ℕ) : ℝ) := by positivity
  have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hd2 ⊢
  set M := (b - a) * (gapN a b : ℝ)
  set D1 := (gapN a b : ℝ) + (r : ℝ)
  have hD2 : 0 < D1 + 1 := by linarith
  have h1 : M / (2 * D1) - M / (2 * (D1 + 1)) = M / (2 * D1 * (D1 + 1)) := by
    field_simp [hd1.ne', hD2.ne']
    ring
  have h2 : 2 * (M / (2 * (D1 + 1))) ^ 2 = M ^ 2 / (2 * (D1 + 1) ^ 2) := by
    field_simp [hD2.ne']
  rw [show (gapN a b : ℝ) + ((r : ℝ) + 1) = D1 + 1 by ring]
  rw [h1, h2, div_le_div_iff₀ (by positivity) (by positivity)]
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hD1 : 1 ≤ D1 := by linarith
  have hstep : D1 + 1 ≤ M * D1 := by nlinarith
  have hpos : 0 ≤ 2 * M * (D1 + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hstep hpos]

lemma gapIdx_spec {a b t : ℝ} (hab : a < b) (ht0 : 0 < t) (ht1 : t ≤ (b - a) / 2) :
    gapPt a b (gapIdx a b t + 1) < t ∧ t ≤ gapPt a b (gapIdx a b t) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hN : (0 : ℝ) < (gapN a b : ℝ) := gapN_pos a b
  have hnonneg : 0 ≤ ((b - a) * (gapN a b : ℝ)) / (2 * t) - (gapN a b : ℝ) := by
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    nlinarith
  have hfl1 : (gapIdx a b t : ℝ) ≤ ((b - a) * (gapN a b : ℝ)) / (2 * t) - (gapN a b : ℝ) :=
    Nat.floor_le hnonneg
  have hfl2 : ((b - a) * (gapN a b : ℝ)) / (2 * t) - (gapN a b : ℝ) < (gapIdx a b t : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  constructor
  · unfold gapPt
    have hden : 0 < 2 * ((gapN a b : ℝ) + ((gapIdx a b t + 1 : ℕ) : ℝ)) := by positivity
    rw [div_lt_iff₀ hden]
    have hlt : ((b - a) * (gapN a b : ℝ)) / (2 * t) <
        (gapN a b : ℝ) + ((gapIdx a b t + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    rw [div_lt_iff₀ (by positivity)] at hlt
    linarith
  · unfold gapPt
    have hden : 0 < 2 * ((gapN a b : ℝ) + (gapIdx a b t : ℝ)) := by positivity
    rw [le_div_iff₀ hden]
    have hle : (gapN a b : ℝ) + (gapIdx a b t : ℝ) ≤ ((b - a) * (gapN a b : ℝ)) / (2 * t) := by
      linarith
    rw [le_div_iff₀ (by positivity)] at hle
    linarith

lemma gapIdx_eq_of_mem {a b t : ℝ} (hab : a < b) (r : ℕ)
    (hlo : gapPt a b (r + 1) < t) (hhi : t ≤ gapPt a b r) :
    gapIdx a b t = r := by
  have ht0 : 0 < t := (gapPt_pos hab (r + 1)).trans hlo
  have ht1 : t ≤ (b - a) / 2 := by
    calc
      t ≤ gapPt a b r := hhi
      _ ≤ gapPt a b 0 := (gapPt_strictAnti hab).antitone (Nat.zero_le r)
      _ = (b - a) / 2 := gapPt_zero
  have ⟨h1, h2⟩ := gapIdx_spec hab ht0 ht1
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : gapIdx a b t + 1 ≤ r := hlt
    have := (gapPt_strictAnti hab).antitone hle
    linarith
  · have hle : r + 1 ≤ gapIdx a b t := hgt
    have := (gapPt_strictAnti hab).antitone hle
    linarith

lemma subFn_left (u v : ℝ) : subFn u v u = u := by
  unfold subFn
  simp [g_zero]

lemma subFn_right {u v : ℝ} (huv : u < v) : subFn u v v = v := by
  unfold subFn
  have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
  rw [div_self hne, g_one]
  ring

lemma subFn_sub_self_le {u v x : ℝ} (huv : u < v) (hux : u ≤ x) (hxv : x ≤ v) :
    |subFn u v x - x| ≤ v - u := by
  unfold subFn
  have h0 : 0 ≤ g ((x - u) / (v - u)) := g_nonneg _
  have h1 : g ((x - u) / (v - u)) ≤ 1 := g_le_one _
  have hvu : 0 < v - u := sub_pos.mpr huv
  rw [abs_le]
  constructor <;> nlinarith

lemma continuous_subFn {u v : ℝ} : Continuous (subFn u v) := by
  unfold subFn
  exact continuous_const.add (continuous_const.mul
    (continuous_g.comp ((continuous_id.sub continuous_const).div_const _)))

lemma hasDerivAt_subFn_zero {u v x : ℝ} (huv : u < v) (hux : u < x)
    (hnot : (x - u) / (v - u) ∉ cantorSet (1 / 9)) :
    HasDerivAt (subFn u v) 0 x := by
  have hvu : 0 < v - u := sub_pos.mpr huv
  have ht0 : 0 < (x - u) / (v - u) := div_pos (sub_pos.mpr hux) hvu
  have hg : HasDerivAt g 0 ((x - u) / (v - u)) := hasDerivAt_g_zero ht0 hnot
  have hlin : HasDerivAt (fun y : ℝ => (y - u) / (v - u)) (1 / (v - u)) x :=
    ((hasDerivAt_id x).sub_const u).div_const (v - u)
  have hcomp : HasDerivAt (g ∘ fun y : ℝ => (y - u) / (v - u)) (0 * (1 / (v - u))) x :=
    HasDerivAt.comp x hg hlin
  have hmul : HasDerivAt (fun y : ℝ => u + (v - u) * g ((y - u) / (v - u)))
      ((v - u) * (0 * (1 / (v - u)))) x :=
    (hcomp.const_mul (v - u)).const_add u
  have hzero : (v - u) * (0 * (1 / (v - u))) = 0 := by ring
  rw [hzero] at hmul
  exact hmul

lemma gapFn_sub_self_le {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Ioo a b) :
    |gapFn a b x - x| ≤ 2 * (min (x - a) (b - x)) ^ 2 := by
  unfold gapFn
  split_ifs with hmid
  · have hmin : min (x - a) (b - x) = x - a := min_eq_left (by linarith)
    rw [hmin]
    have ht0 : 0 < x - a := sub_pos.mpr hx.1
    have ht1 : x - a ≤ (b - a) / 2 := by linarith
    set r := gapIdx a b (x - a) with hr_def
    have ⟨hlo, hhi⟩ := gapIdx_spec hab ht0 ht1
    rw [← hr_def] at hlo hhi
    have huv : a + gapPt a b (r + 1) < a + gapPt a b r := by
      linarith [gapPt_strictAnti hab (Nat.lt_succ_self r)]
    have h1 := subFn_sub_self_le (x := x) huv (by linarith) (by linarith)
    have h2 := gapPt_diff_le_two_mul_sq hab r
    have h3 : (gapPt a b (r + 1)) ^ 2 ≤ (x - a) ^ 2 :=
      pow_le_pow_left₀ (gapPt_pos hab (r + 1)).le hlo.le 2
    linarith
  · push Not at hmid
    have hmin : min (x - a) (b - x) = b - x := min_eq_right (by linarith)
    rw [hmin]
    have ht0 : 0 < b - x := sub_pos.mpr hx.2
    have ht1 : b - x ≤ (b - a) / 2 := by linarith
    set r := gapIdx a b (b - x) with hr_def
    have ⟨hlo, hhi⟩ := gapIdx_spec hab ht0 ht1
    rw [← hr_def] at hlo hhi
    have huv : b - gapPt a b r < b - gapPt a b (r + 1) := by
      linarith [gapPt_strictAnti hab (Nat.lt_succ_self r)]
    have h1 := subFn_sub_self_le (x := x) huv (by linarith) (by linarith)
    have h2 := gapPt_diff_le_two_mul_sq hab r
    have h3 : (gapPt a b (r + 1)) ^ 2 ≤ (b - x) ^ 2 :=
      pow_le_pow_left₀ (gapPt_pos hab (r + 1)).le hlo.le 2
    linarith

lemma gapFn_eq_left {a b x : ℝ} (hab : a < b) (r : ℕ)
    (hlo : a + gapPt a b (r + 1) < x) (hhi : x ≤ a + gapPt a b r) :
    gapFn a b x = subFn (a + gapPt a b (r + 1)) (a + gapPt a b r) x := by
  have hmid : x ≤ (a + b) / 2 := by
    have h0 : gapPt a b r ≤ gapPt a b 0 := (gapPt_strictAnti hab).antitone (Nat.zero_le r)
    rw [gapPt_zero] at h0
    linarith
  unfold gapFn
  rw [if_pos hmid]
  have hidx : gapIdx a b (x - a) = r := gapIdx_eq_of_mem hab r (by linarith) (by linarith)
  simp [hidx]

lemma gapFn_eq_right {a b x : ℝ} (hab : a < b) (r : ℕ)
    (hlo : b - gapPt a b r ≤ x) (hhi : x < b - gapPt a b (r + 1))
    (hgt : (a + b) / 2 < x) :
    gapFn a b x = subFn (b - gapPt a b r) (b - gapPt a b (r + 1)) x := by
  unfold gapFn
  rw [if_neg (not_le.mpr hgt)]
  have hidx : gapIdx a b (b - x) = r := gapIdx_eq_of_mem hab r (by linarith) (by linarith)
  simp [hidx]

lemma continuousOn_gapFn {a b : ℝ} (hab : a < b) :
    ContinuousOn (gapFn a b) (Set.Ioo a b) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hmid : x < (a + b) / 2
  · have ht0 : 0 < x - a := sub_pos.mpr hx.1
    have ht1 : x - a ≤ (b - a) / 2 := by linarith
    set r := gapIdx a b (x - a) with hr_def
    have ⟨hlo, hhi⟩ := gapIdx_spec hab ht0 ht1
    rw [← hr_def] at hlo hhi
    rcases lt_or_eq_of_le hhi with hlt | heq
    · have hev : gapFn a b =ᶠ[𝓝 x] subFn (a + gapPt a b (r + 1)) (a + gapPt a b r) := by
        filter_upwards [Ioo_mem_nhds (by linarith : a + gapPt a b (r + 1) < x)
          (by linarith : x < a + gapPt a b r)] with y hy
        exact gapFn_eq_left hab r hy.1 hy.2.le
      exact continuous_subFn.continuousAt.congr hev.symm
    · have hrpos : 0 < r := by
        by_contra hr0
        have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
        rw [hr0', gapPt_zero] at heq
        linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
      have hxval : x = a + gapPt a b (k + 1) := by rw [hk] at heq; linarith
      have hlt_k : a + gapPt a b (k + 1) < a + gapPt a b k := by
        linarith [gapPt_strictAnti hab (Nat.lt_succ_self k)]
      have hlt_k1 : a + gapPt a b (k + 2) < a + gapPt a b (k + 1) := by
        linarith [gapPt_strictAnti hab (Nat.lt_succ_self (k + 1))]
      have hleft : ContinuousWithinAt (gapFn a b) (Set.Iic x) x := by
        have hsub : ContinuousWithinAt (subFn (a + gapPt a b (k + 2)) (a + gapPt a b (k + 1)))
            (Set.Iic x) x := continuous_subFn.continuousWithinAt
        refine hsub.congr_of_eventuallyEq ?_ ?_
        · have hmem : Set.Ioc (a + gapPt a b (k + 2)) x ∈ 𝓝[≤] x :=
            Ioc_mem_nhdsLE (hxval ▸ hlt_k1)
          filter_upwards [hmem] with y hy
          exact gapFn_eq_left hab (k + 1) hy.1 (hxval ▸ hy.2)
        · exact gapFn_eq_left hab (k + 1) (hxval ▸ hlt_k1) (hxval ▸ le_rfl)
      have hright : ContinuousWithinAt (gapFn a b) (Set.Ici x) x := by
        have hsub : ContinuousWithinAt (subFn (a + gapPt a b (k + 1)) (a + gapPt a b k))
            (Set.Ici x) x := continuous_subFn.continuousWithinAt
        have hval : gapFn a b x = subFn (a + gapPt a b (k + 1)) (a + gapPt a b k) x := by
          rw [gapFn_eq_left hab (k + 1) (hxval ▸ hlt_k1) (hxval ▸ le_rfl), hxval,
            subFn_right hlt_k1, subFn_left]
        refine hsub.congr_of_eventuallyEq ?_ hval
        have hmem : Set.Ico x (a + gapPt a b k) ∈ 𝓝[≥] x := Ico_mem_nhdsGE (hxval ▸ hlt_k)
        filter_upwards [hmem] with y hy
        rcases eq_or_lt_of_le hy.1 with rfl | hxy
        · exact hval
        · exact gapFn_eq_left hab k (hxval ▸ hxy) hy.2.le
      exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
  · push Not at hmid
    rcases eq_or_lt_of_le hmid with hxmid | hgt
    · have hxval : x = (a + b) / 2 := hxmid.symm
      have h0l : a + gapPt a b 0 = (a + b) / 2 := by rw [gapPt_zero]; ring
      have h0r : b - gapPt a b 0 = (a + b) / 2 := by rw [gapPt_zero]; ring
      have hlt_l : a + gapPt a b 1 < a + gapPt a b 0 := by
        linarith [gapPt_strictAnti hab zero_lt_one]
      have hlt_r : b - gapPt a b 0 < b - gapPt a b 1 := by
        linarith [gapPt_strictAnti hab zero_lt_one]
      have hleft : ContinuousWithinAt (gapFn a b) (Set.Iic x) x := by
        have hsub : ContinuousWithinAt (subFn (a + gapPt a b 1) (a + gapPt a b 0))
            (Set.Iic x) x := continuous_subFn.continuousWithinAt
        refine hsub.congr_of_eventuallyEq ?_ ?_
        · have hmem : Set.Ioc (a + gapPt a b 1) x ∈ 𝓝[≤] x :=
            Ioc_mem_nhdsLE (by linarith)
          filter_upwards [hmem] with y hy
          exact gapFn_eq_left hab 0 hy.1 (by linarith [hy.2])
        · exact gapFn_eq_left hab 0 (by linarith) (by linarith)
      have hright : ContinuousWithinAt (gapFn a b) (Set.Ici x) x := by
        have hsub : ContinuousWithinAt (subFn (b - gapPt a b 0) (b - gapPt a b 1))
            (Set.Ici x) x := continuous_subFn.continuousWithinAt
        have hval : gapFn a b x = subFn (b - gapPt a b 0) (b - gapPt a b 1) x := by
          rw [gapFn_eq_left hab 0 (by linarith) (by linarith), hxval, ← h0l, subFn_right hlt_l,
            h0l, ← h0r, subFn_left]
        refine hsub.congr_of_eventuallyEq ?_ hval
        have hmem : Set.Ico x (b - gapPt a b 1) ∈ 𝓝[≥] x := Ico_mem_nhdsGE (by linarith)
        filter_upwards [hmem] with y hy
        rcases eq_or_lt_of_le hy.1 with rfl | hxy
        · exact hval
        · exact gapFn_eq_right hab 0 (by linarith) hy.2 (by linarith)
      exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
    · have ht0 : 0 < b - x := sub_pos.mpr hx.2
      have ht1 : b - x ≤ (b - a) / 2 := by linarith
      set r := gapIdx a b (b - x) with hr_def
      have ⟨hlo, hhi⟩ := gapIdx_spec hab ht0 ht1
      rw [← hr_def] at hlo hhi
      rcases lt_or_eq_of_le hhi with hlt | heq
      · have hev : gapFn a b =ᶠ[𝓝 x] subFn (b - gapPt a b r) (b - gapPt a b (r + 1)) := by
          have h1 : max ((a + b) / 2) (b - gapPt a b r) < x := max_lt hgt (by linarith)
          filter_upwards [Ioo_mem_nhds h1 (by linarith : x < b - gapPt a b (r + 1))] with y hy
          exact gapFn_eq_right hab r ((le_max_right _ _).trans hy.1.le) hy.2
            ((le_max_left _ _).trans_lt hy.1)
        exact continuous_subFn.continuousAt.congr hev.symm
      · have hrpos : 0 < r := by
          by_contra hr0
          have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
          rw [hr0', gapPt_zero] at heq
          linarith
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
        have hxval : x = b - gapPt a b (k + 1) := by rw [hk] at heq; linarith
        have hlt_k : b - gapPt a b k < b - gapPt a b (k + 1) := by
          linarith [gapPt_strictAnti hab (Nat.lt_succ_self k)]
        have hlt_k1 : b - gapPt a b (k + 1) < b - gapPt a b (k + 2) := by
          linarith [gapPt_strictAnti hab (Nat.lt_succ_self (k + 1))]
        have hleft : ContinuousWithinAt (gapFn a b) (Set.Iic x) x := by
          have hsub : ContinuousWithinAt (subFn (b - gapPt a b k) (b - gapPt a b (k + 1)))
              (Set.Iic x) x := continuous_subFn.continuousWithinAt
          have hval : gapFn a b x = subFn (b - gapPt a b k) (b - gapPt a b (k + 1)) x := by
            rw [gapFn_eq_right hab (k + 1) (hxval ▸ le_rfl) (hxval ▸ hlt_k1) hgt, hxval,
              subFn_left, subFn_right hlt_k]
          refine hsub.congr_of_eventuallyEq ?_ hval
          have h1 : max ((a + b) / 2) (b - gapPt a b k) < x := max_lt hgt (hxval ▸ hlt_k)
          have hmem : Set.Ioc (max ((a + b) / 2) (b - gapPt a b k)) x ∈ 𝓝[≤] x :=
            Ioc_mem_nhdsLE h1
          filter_upwards [hmem] with y hy
          rcases eq_or_lt_of_le hy.2 with rfl | hyx
          · exact hval
          · exact gapFn_eq_right hab k ((le_max_right _ _).trans hy.1.le) (hxval ▸ hyx)
              ((le_max_left _ _).trans_lt hy.1)
        have hright : ContinuousWithinAt (gapFn a b) (Set.Ici x) x := by
          have hsub : ContinuousWithinAt (subFn (b - gapPt a b (k + 1)) (b - gapPt a b (k + 2)))
              (Set.Ici x) x := continuous_subFn.continuousWithinAt
          refine hsub.congr_of_eventuallyEq ?_ ?_
          · have hmem : Set.Ico x (b - gapPt a b (k + 2)) ∈ 𝓝[≥] x :=
              Ico_mem_nhdsGE (hxval ▸ hlt_k1)
            filter_upwards [hmem] with y hy
            exact gapFn_eq_right hab (k + 1) (hxval ▸ hy.1) hy.2 (hgt.trans_le hy.1)
          · exact gapFn_eq_right hab (k + 1) (hxval ▸ le_rfl) (hxval ▸ hlt_k1) hgt
        exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩

lemma hasDerivAt_gapFn_zero {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Ioo a b)
    (hnot : x ∉ badGap a b) :
    HasDerivAt (gapFn a b) 0 x := by
  have hne_mid : x ≠ (a + b) / 2 := fun h => hnot (Or.inl h)
  have hnot_r : ∀ r : ℕ, x ∉ ({a + gapPt a b r, b - gapPt a b r} : Set ℝ) ∧
      x ∉ (fun t => (a + gapPt a b (r + 1)) + (gapPt a b r - gapPt a b (r + 1)) * t) '' cantorSet (1 / 9) ∧
      x ∉ (fun t => (b - gapPt a b r) + (gapPt a b r - gapPt a b (r + 1)) * t) '' cantorSet (1 / 9) := by
    intro r
    have hr : x ∉ (({a + gapPt a b r, b - gapPt a b r} : Set ℝ) ∪
        ((fun t => (a + gapPt a b (r + 1)) + (gapPt a b r - gapPt a b (r + 1)) * t) '' cantorSet (1 / 9)) ∪
        ((fun t => (b - gapPt a b r) + (gapPt a b r - gapPt a b (r + 1)) * t) '' cantorSet (1 / 9))) :=
      fun h => hnot (Or.inr (Set.mem_iUnion.mpr ⟨r, h⟩))
    exact ⟨fun h => hr (Or.inl (Or.inl h)),
      fun h => hr (Or.inl (Or.inr h)),
      fun h => hr (Or.inr h)⟩
  rcases lt_or_gt_of_ne hne_mid with hlt | hgt
  · have ht0 : 0 < x - a := sub_pos.mpr hx.1
    have ht1 : x - a ≤ (b - a) / 2 := by linarith
    set r := gapIdx a b (x - a) with hr_def
    have ⟨hlo, hhi⟩ := gapIdx_spec hab ht0 ht1
    rw [← hr_def] at hlo hhi
    have hne_end : x ≠ a + gapPt a b r := fun h => (hnot_r r).1 (Or.inl h)
    have hhi' : x < a + gapPt a b r := lt_of_le_of_ne (by linarith) hne_end
    have hlo' : a + gapPt a b (r + 1) < x := by linarith
    have huv : a + gapPt a b (r + 1) < a + gapPt a b r := hlo'.trans hhi'
    have hev : gapFn a b =ᶠ[𝓝 x] subFn (a + gapPt a b (r + 1)) (a + gapPt a b r) := by
      filter_upwards [Ioo_mem_nhds hlo' hhi'] with y hy
      exact gapFn_eq_left hab r hy.1 hy.2.le
    have hnotC : (x - (a + gapPt a b (r + 1))) /
        ((a + gapPt a b r) - (a + gapPt a b (r + 1))) ∉ cantorSet (1 / 9) := by
      intro hmem
      apply (hnot_r r).2.1
      refine ⟨(x - (a + gapPt a b (r + 1))) / ((a + gapPt a b r) - (a + gapPt a b (r + 1))), hmem, ?_⟩
      have hdiff_ne : gapPt a b r - gapPt a b (r + 1) ≠ 0 := by linarith
      have : (a + gapPt a b r) - (a + gapPt a b (r + 1)) = gapPt a b r - gapPt a b (r + 1) := by ring
      rw [this]
      field_simp [hdiff_ne]
      ring
    exact (hasDerivAt_subFn_zero huv hlo' hnotC).congr_of_eventuallyEq hev
  · have ht0 : 0 < b - x := sub_pos.mpr hx.2
    have ht1 : b - x ≤ (b - a) / 2 := by linarith
    set r := gapIdx a b (b - x) with hr_def
    have ⟨hlo, hhi⟩ := gapIdx_spec hab ht0 ht1
    rw [← hr_def] at hlo hhi
    have hne_end : x ≠ b - gapPt a b r := fun h => (hnot_r r).1 (Or.inr h)
    have hlo' : b - gapPt a b r < x := lt_of_le_of_ne (by linarith) hne_end.symm
    have hhi' : x < b - gapPt a b (r + 1) := by linarith
    have huv : b - gapPt a b r < b - gapPt a b (r + 1) := hlo'.trans hhi'
    have hev : gapFn a b =ᶠ[𝓝 x] subFn (b - gapPt a b r) (b - gapPt a b (r + 1)) := by
      have h1 : max ((a + b) / 2) (b - gapPt a b r) < x := max_lt hgt hlo'
      filter_upwards [Ioo_mem_nhds h1 hhi'] with y hy
      exact gapFn_eq_right hab r ((le_max_right _ _).trans hy.1.le) hy.2
        ((le_max_left _ _).trans_lt hy.1)
    have hnotC : (x - (b - gapPt a b r)) /
        ((b - gapPt a b (r + 1)) - (b - gapPt a b r)) ∉ cantorSet (1 / 9) := by
      intro hmem
      apply (hnot_r r).2.2
      refine ⟨(x - (b - gapPt a b r)) / ((b - gapPt a b (r + 1)) - (b - gapPt a b r)), hmem, ?_⟩
      have hdiff_ne : gapPt a b r - gapPt a b (r + 1) ≠ 0 := by linarith
      have : (b - gapPt a b (r + 1)) - (b - gapPt a b r) = gapPt a b r - gapPt a b (r + 1) := by ring
      rw [this]
      field_simp [hdiff_ne]
      ring
    exact (hasDerivAt_subFn_zero huv hlo' hnotC).congr_of_eventuallyEq hev

lemma hausdorffMeasure_affine_image_eq_zero {d : ℝ} (hd : 0 ≤ d) {s : Set ℝ}
    (hs : Measure.hausdorffMeasure d s = 0) (u c : ℝ) :
    Measure.hausdorffMeasure d ((fun t : ℝ => u + c * t) '' s) = 0 := by
  have hlip : LipschitzWith ‖c‖₊ (fun t : ℝ => u + c * t) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp [Real.dist_eq, ← mul_sub, abs_mul]
  have hle := hlip.hausdorffMeasure_image_le hd s
  rw [hs, mul_zero] at hle
  exact le_antisymm hle bot_le

lemma hausdorffMeasure_half_cantorSet_ninth_eq_zero :
    Measure.hausdorffMeasure (1 / 2 : ℝ) (cantorSet (1 / 9)) = 0 := by
  refine hausdorffMeasure_cantorSet_eq_zero (by norm_num) (by norm_num) (by norm_num) ?_
  have hsqrt : (1 / 9 : ℝ) ^ (1 / 2 : ℝ) = 1 / 3 := by
    rw [← Real.sqrt_eq_rpow]
    norm_num
  rw [hsqrt]
  norm_num

lemma hausdorffMeasure_half_badGap (a b : ℝ) :
    Measure.hausdorffMeasure (1 / 2 : ℝ) (badGap a b) = 0 := by
  have : NullSingletonClass (Measure.hausdorffMeasure (1 / 2 : ℝ) : Measure ℝ) :=
    Measure.nullSingletonClass_hausdorff ℝ (by norm_num)
  unfold badGap
  refine measure_union_null (measure_singleton _) (measure_iUnion_null fun r => ?_)
  refine measure_union_null (measure_union_null ?_ ?_) ?_
  · have hpair : ({a + gapPt a b r, b - gapPt a b r} : Set ℝ) =
        {a + gapPt a b r} ∪ {b - gapPt a b r} := by
      ext z; simp [or_comm]
    rw [hpair]
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  · exact hausdorffMeasure_affine_image_eq_zero (by norm_num)
      hausdorffMeasure_half_cantorSet_ninth_eq_zero _ _
  · exact hausdorffMeasure_affine_image_eq_zero (by norm_num)
      hausdorffMeasure_half_cantorSet_ninth_eq_zero _ _

/-! ### Section 4: The compact set `K`, complement `U`, and global function `F` -/

def K : Set ℝ :=
  (fun t : ℝ => (1 / 4 : ℝ) + t / 2) '' cantorSet (1 / 3)

def U : Set ℝ :=
  Set.Ioo (0 : ℝ) 1 \ K

lemma K_subset_Icc : K ⊆ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  have h0 := cantorMap_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) b
  have h1 := cantorMap_le_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) b
  exact ⟨by linarith, by linarith⟩

lemma K_subset_Ioo : K ⊆ Set.Ioo (0 : ℝ) 1 :=
  K_subset_Icc.trans fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma isClosed_K : IsClosed K := by
  have hcomp : IsCompact K :=
    (isCompact_cantorSet (by norm_num) (by norm_num)).image
      (continuous_const.add (continuous_id.div_const 2))
  exact hcomp.isClosed

lemma isOpen_U : IsOpen U :=
  isOpen_Ioo.sdiff isClosed_K

lemma hausdorffMeasure_one_K_eq_zero :
    Measure.hausdorffMeasure (1 : ℝ) K = 0 := by
  have hc3 : Measure.hausdorffMeasure (1 : ℝ) (cantorSet (1 / 3)) = 0 :=
    hausdorffMeasure_cantorSet_eq_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hK : K = (fun t : ℝ => (1 / 4 : ℝ) + (1 / 2) * t) '' cantorSet (1 / 3) := by
    ext x
    simp [K, div_eq_mul_inv, mul_comm]
  rw [hK]
  exact hausdorffMeasure_affine_image_eq_zero (by norm_num) hc3 (1 / 4) (1 / 2)

lemma hausdorffMeasure_half_K_ne_zero :
    Measure.hausdorffMeasure (1 / 2 : ℝ) K ≠ 0 := by
  intro hzero
  have hpre : cantorSet (1 / 3) = (fun s : ℝ => (-1 / 2 : ℝ) + 2 * s) '' K := by
    ext t
    simp only [K, Set.mem_image]
    constructor
    · intro ht
      exact ⟨(1 / 4 : ℝ) + t / 2, ⟨t, ht, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      convert hu using 1
      ring
  have hc0 : Measure.hausdorffMeasure (1 / 2 : ℝ) (cantorSet (1 / 3)) = 0 := by
    rw [hpre]
    exact hausdorffMeasure_affine_image_eq_zero (by norm_num) hzero (-1 / 2) 2
  exact hausdorffMeasure_half_cantorSet_third_ne_zero hc0

lemma isOpen_connectedComponentIn_U (x : ℝ) : IsOpen (connectedComponentIn U x) := by
  rw [Metric.isOpen_iff]
  intro z hz
  have hzU : z ∈ U := connectedComponentIn_subset U x hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_U z hzU
  refine ⟨ε, hε, ?_⟩
  have hball_eq : Metric.ball z ε = Set.Ioo (z - ε) (z + ε) := Real.ball_eq_Ioo z ε
  have hpre : IsPreconnected (Metric.ball z ε) := by
    rw [hball_eq]
    exact isPreconnected_Ioo
  have hsub : Metric.ball z ε ⊆ connectedComponentIn U z :=
    hpre.subset_connectedComponentIn (Metric.mem_ball_self hε) hball
  rwa [connectedComponentIn_eq hz]

lemma connectedComponentIn_U_eq_Ioo {x : ℝ} (hx : x ∈ U) :
    connectedComponentIn U x = Set.Ioo (sInf (connectedComponentIn U x)) (sSup (connectedComponentIn U x)) := by
  set C := connectedComponentIn U x
  have hne : C.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hsub : C ⊆ Set.Ioo 0 1 := (connectedComponentIn_subset U x).trans Set.sdiff_subset
  have hbb : BddBelow C := ⟨0, fun z hz => (hsub hz).1.le⟩
  have hba : BddAbove C := ⟨1, fun z hz => (hsub hz).2.le⟩
  have hopen : IsOpen C := isOpen_connectedComponentIn_U x
  have hord : C.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  ext z
  constructor
  · intro hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen z hz
    rw [Real.ball_eq_Ioo] at hball
    have h1 : z - ε / 2 ∈ C := hball ⟨by linarith, by linarith⟩
    have h2 : z + ε / 2 ∈ C := hball ⟨by linarith, by linarith⟩
    exact ⟨lt_of_le_of_lt (csInf_le hbb h1) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hba h2)⟩
  · intro hz
    obtain ⟨y₁, hy₁C, hy₁z⟩ := exists_lt_of_csInf_lt hne hz.1
    obtain ⟨y₂, hy₂C, hzy₂⟩ := exists_lt_of_lt_csSup hne hz.2
    exact hord.out hy₁C hy₂C ⟨hy₁z.le, hzy₂.le⟩

open Classical in
noncomputable def F (x : ℝ) : ℝ :=
  if x ∈ U then
    gapFn (sInf (connectedComponentIn U x)) (sSup (connectedComponentIn U x)) x
  else
    x

lemma F_eq_gapFn_on_comp {x z : ℝ} (hz : z ∈ connectedComponentIn U x) :
    F z = gapFn (sInf (connectedComponentIn U x)) (sSup (connectedComponentIn U x)) z := by
  have hzU : z ∈ U := connectedComponentIn_subset U x hz
  unfold F
  rw [if_pos hzU, ← connectedComponentIn_eq hz]

lemma F_sub_self_le {x y : ℝ} (hy : y ∈ K) :
    |F x - x| ≤ 2 * |x - y| ^ 2 := by
  by_cases hxU : x ∈ U
  · set C := connectedComponentIn U x
    set a := sInf C
    set b := sSup C
    have hC : C = Set.Ioo a b := connectedComponentIn_U_eq_Ioo hxU
    have hxC : x ∈ Set.Ioo a b := hC ▸ mem_connectedComponentIn hxU
    have hab : a < b := hxC.1.trans hxC.2
    have hFx : F x = gapFn a b x := by simp [F, hxU, C, a, b]
    rw [hFx]
    have h1 := gapFn_sub_self_le hab hxC
    have hy_not : y ∉ Set.Ioo a b := by
      intro hmem
      have hyC : y ∈ C := hC.symm ▸ hmem
      exact (connectedComponentIn_subset U x hyC).2 hy
    have hmin_le : min (x - a) (b - x) ≤ |x - y| := by
      by_cases hya : y ≤ a
      · exact (min_le_left _ _).trans (by rw [abs_of_nonneg (by linarith [hxC.1])]; linarith [hxC.1])
      · push Not at hya
        have hby : b ≤ y := by
          by_contra hyb
          push Not at hyb
          exact hy_not ⟨hya, hyb⟩
        exact (min_le_right _ _).trans (by rw [abs_of_nonpos (by linarith [hxC.2])]; linarith [hxC.2])
    have hmin_nn : 0 ≤ min (x - a) (b - x) := le_min (by linarith [hxC.1]) (by linarith [hxC.2])
    have hsq : (min (x - a) (b - x)) ^ 2 ≤ |x - y| ^ 2 := pow_le_pow_left₀ hmin_nn hmin_le 2
    linarith
  · have hFx : F x = x := by simp [F, hxU]
    rw [hFx, sub_self, abs_zero]
    positivity

lemma hasDerivAt_F_one_on_K {y : ℝ} (hy : y ∈ K) : HasDerivAt F 1 y := by
  have hy_notU : y ∉ U := fun h => h.2 hy
  have hFy : F y = y := by simp [F, hy_notU]
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hc)] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have h1 := F_sub_self_le (x := y + h) hy
  rw [hFy]
  have hsimp : F (y + h) - y - (h • (1 : ℝ)) = F (y + h) - (y + h) := by
    simp [smul_eq_mul]
    ring
  rw [hsimp, Real.norm_eq_abs, Real.norm_eq_abs]
  have hdiff : y + h - y = h := by ring
  rw [hdiff] at h1
  calc
    |F (y + h) - (y + h)| ≤ 2 * |h| ^ 2 := h1
    _ = (2 * |h|) * |h| := by ring
    _ ≤ c * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)

lemma continuousOn_F : ContinuousOn F (Set.Ioo (0 : ℝ) 1) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hxK : x ∈ K
  · exact (hasDerivAt_F_one_on_K hxK).continuousAt
  · have hxU : x ∈ U := ⟨hx, hxK⟩
    set C := connectedComponentIn U x
    set a := sInf C
    set b := sSup C
    have hC : C = Set.Ioo a b := connectedComponentIn_U_eq_Ioo hxU
    have hxC : x ∈ C := mem_connectedComponentIn hxU
    have hxIoo : x ∈ Set.Ioo a b := hC ▸ hxC
    have hab : a < b := hxIoo.1.trans hxIoo.2
    have hev : F =ᶠ[𝓝 x] gapFn a b := by
      filter_upwards [(isOpen_connectedComponentIn_U x).mem_nhds hxC] with z hz
      exact F_eq_gapFn_on_comp hz
    exact ((continuousOn_gapFn hab).continuousAt (Ioo_mem_nhds hxIoo.1 hxIoo.2)).congr hev.symm

def badTotal : Set ℝ :=
  ⋃ q : ℚ, badGap (sInf (connectedComponentIn U (q : ℝ))) (sSup (connectedComponentIn U (q : ℝ)))

lemma hausdorffMeasure_half_badTotal :
    Measure.hausdorffMeasure (1 / 2 : ℝ) badTotal = 0 :=
  measure_iUnion_null fun _ => hausdorffMeasure_half_badGap _ _

lemma hasDerivAt_F_zero_off_bad {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hxK : x ∉ K) (hxB : x ∉ badTotal) :
    HasDerivAt F 0 x := by
  have hxU : x ∈ U := ⟨hx, hxK⟩
  set C := connectedComponentIn U x
  set a := sInf C
  set b := sSup C
  have hC : C = Set.Ioo a b := connectedComponentIn_U_eq_Ioo hxU
  have hxC : x ∈ C := mem_connectedComponentIn hxU
  have hxIoo : x ∈ Set.Ioo a b := hC ▸ hxC
  have hab : a < b := hxIoo.1.trans hxIoo.2
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
  have hqC : (q : ℝ) ∈ C := hC.symm ▸ ⟨hqa, hqb⟩
  have hCeq : connectedComponentIn U (q : ℝ) = C := (connectedComponentIn_eq hqC).symm
  have hx_not_bad : x ∉ badGap a b := by
    intro hmem
    apply hxB
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    simpa [hCeq, a, b] using hmem
  have hderiv : HasDerivAt (gapFn a b) 0 x := hasDerivAt_gapFn_zero hab hxIoo hx_not_bad
  have hev : F =ᶠ[𝓝 x] gapFn a b := by
    filter_upwards [(isOpen_connectedComponentIn_U x).mem_nhds hxC] with z hz
    exact F_eq_gapFn_on_comp hz
  exact hderiv.congr_of_eventuallyEq hev

/-! ### Section 5: Lift to `Euclidean 1` and refute `OMA.S_mo_472391.main` -/

noncomputable def e1 : OMA.S_mo_472391.Euclidean 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => t)
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    change |x 0| = Real.sqrt (∑ i : Fin 1, ‖x i‖ ^ 2)
    simp [Real.sqrt_sq_eq_abs]

def Ω1 : Set (OMA.S_mo_472391.Euclidean 1) :=
  e1 ⁻¹' Set.Ioo (0 : ℝ) 1

noncomputable def f1 (p : OMA.S_mo_472391.Euclidean 1) : ℝ :=
  F (e1 p)

lemma isOpen_Ω1 : IsOpen Ω1 :=
  isOpen_Ioo.preimage e1.continuous

lemma continuousOn_f1 : ContinuousOn f1 Ω1 :=
  continuousOn_F.comp e1.continuous.continuousOn (fun _ hp => hp)

lemma hasFDerivAt_f1_of_hasDerivAt {p : OMA.S_mo_472391.Euclidean 1} {c : ℝ}
    (hF : HasDerivAt F c (e1 p)) :
    HasFDerivAt f1 ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c).comp e1.toContinuousLinearMap) p :=
  hF.hasFDerivAt.comp p e1.toContinuousLinearMap.hasFDerivAt

lemma ae_differentiableAt_f1_half :
    ∀ᵐ p ∂((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict Ω1), DifferentiableAt ℝ f1 p := by
  have hnull_pre : Measure.hausdorffMeasure (1 / 2 : ℝ) (e1 ⁻¹' badTotal) = 0 := by
    rw [e1.isometry.hausdorffMeasure_preimage (Or.inr e1.surjective),
      e1.surjective.range_eq, Set.inter_univ]
    exact hausdorffMeasure_half_badTotal
  have hnull_res : ((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict Ω1) (e1 ⁻¹' badTotal) = 0 := by
    rw [Measure.restrict_apply' isOpen_Ω1.measurableSet]
    exact measure_mono_null Set.inter_subset_left hnull_pre
  have hae_not_bad : ∀ᵐ p ∂((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict Ω1),
      p ∉ e1 ⁻¹' badTotal :=
    compl_mem_ae_iff.mpr (by simpa using hnull_res)
  have hae_Ω : ∀ᵐ p ∂((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict Ω1), p ∈ Ω1 :=
    ae_restrict_mem isOpen_Ω1.measurableSet
  filter_upwards [hae_Ω, hae_not_bad] with p hpΩ hpB
  by_cases hpK : e1 p ∈ K
  · exact (hasFDerivAt_f1_of_hasDerivAt (hasDerivAt_F_one_on_K hpK)).differentiableAt
  · exact (hasFDerivAt_f1_of_hasDerivAt (hasDerivAt_F_zero_off_bad hpΩ hpK hpB)).differentiableAt

lemma eLpNormEssSup_fderiv_one_eq_zero :
    eLpNormEssSup (fderiv ℝ f1) ((Measure.hausdorffMeasure ((1 : ℕ) : ℝ)).restrict Ω1) = 0 := by
  have hbad1 : Measure.hausdorffMeasure (1 : ℝ) badTotal = 0 := by
    have hle := Measure.hausdorffMeasure_mono (by norm_num : (1 / 2 : ℝ) ≤ 1) badTotal
    rw [hausdorffMeasure_half_badTotal] at hle
    exact le_antisymm hle bot_le
  have hunion : Measure.hausdorffMeasure (1 : ℝ) (K ∪ badTotal) = 0 :=
    measure_union_null hausdorffMeasure_one_K_eq_zero hbad1
  have hnull_pre : Measure.hausdorffMeasure ((1 : ℕ) : ℝ) (e1 ⁻¹' (K ∪ badTotal)) = 0 := by
    rw [Nat.cast_one, e1.isometry.hausdorffMeasure_preimage (Or.inr e1.surjective),
      e1.surjective.range_eq, Set.inter_univ]
    exact hunion
  have hnull_res : ((Measure.hausdorffMeasure ((1 : ℕ) : ℝ)).restrict Ω1)
      (e1 ⁻¹' (K ∪ badTotal)) = 0 := by
    rw [Measure.restrict_apply' isOpen_Ω1.measurableSet]
    exact measure_mono_null Set.inter_subset_left hnull_pre
  have hae_off : ∀ᵐ p ∂((Measure.hausdorffMeasure ((1 : ℕ) : ℝ)).restrict Ω1),
      p ∉ e1 ⁻¹' (K ∪ badTotal) :=
    compl_mem_ae_iff.mpr (by simpa using hnull_res)
  have hae_Ω : ∀ᵐ p ∂((Measure.hausdorffMeasure ((1 : ℕ) : ℝ)).restrict Ω1), p ∈ Ω1 :=
    ae_restrict_mem isOpen_Ω1.measurableSet
  have hae_zero : ∀ᵐ p ∂((Measure.hausdorffMeasure ((1 : ℕ) : ℝ)).restrict Ω1),
      ‖fderiv ℝ f1 p‖ₑ ≤ 0 := by
    filter_upwards [hae_Ω, hae_off] with p hpΩ hpOff
    have hpK : e1 p ∉ K := fun h => hpOff (Or.inl h)
    have hpB : e1 p ∉ badTotal := fun h => hpOff (Or.inr h)
    have hfd := hasFDerivAt_f1_of_hasDerivAt (hasDerivAt_F_zero_off_bad hpΩ hpK hpB)
    have hzero : fderiv ℝ f1 p = 0 := by
      rw [hfd.fderiv]
      ext v
      simp
    rw [hzero, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
  exact le_antisymm (eLpNormEssSup_le_of_ae_enorm_bound hae_zero) bot_le

end MO472391

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472391.main) := by
  intro hmain
  have heq := hmain 1 (1 / 2 : ℝ) (by norm_num) (by norm_num)
    MO472391.Ω1 MO472391.f1 MO472391.isOpen_Ω1 MO472391.continuousOn_f1
    MO472391.ae_differentiableAt_f1_half
  rw [MO472391.eLpNormEssSup_fderiv_one_eq_zero] at heq
  have hae_le : ∀ᵐ p ∂((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict MO472391.Ω1),
      ‖fderiv ℝ MO472391.f1 p‖ₑ ≤ 0 := by
    have h := enorm_ae_le_eLpNormEssSup (fderiv ℝ MO472391.f1)
      ((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict MO472391.Ω1)
    rwa [heq] at h
  have hae_zero : ∀ᵐ p ∂((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict MO472391.Ω1),
      fderiv ℝ MO472391.f1 p = 0 := by
    filter_upwards [hae_le] with p hp
    have hp0 : ‖fderiv ℝ MO472391.f1 p‖ₑ = 0 := le_antisymm hp bot_le
    rw [← ofReal_norm, ENNReal.ofReal_eq_zero] at hp0
    exact norm_eq_zero.mp (le_antisymm hp0 (norm_nonneg _))
  have hnull : ((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict MO472391.Ω1)
      {p | fderiv ℝ MO472391.f1 p ≠ 0} = 0 := by
    simpa [ae_iff] using hae_zero
  have hsub : MO472391.e1 ⁻¹' MO472391.K ⊆ {p | fderiv ℝ MO472391.f1 p ≠ 0} := by
    intro p hpK
    have hfd := MO472391.hasFDerivAt_f1_of_hasDerivAt (MO472391.hasDerivAt_F_one_on_K hpK)
    intro hzero
    have heval : fderiv ℝ MO472391.f1 p (MO472391.e1.symm 1) = 0 := by simp [hzero]
    rw [hfd.fderiv] at heval
    simp at heval
  have hK_null : ((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict MO472391.Ω1)
      (MO472391.e1 ⁻¹' MO472391.K) = 0 :=
    measure_mono_null hsub hnull
  have hK_sub_Ω : MO472391.e1 ⁻¹' MO472391.K ⊆ MO472391.Ω1 :=
    fun _ hp => MO472391.K_subset_Ioo hp
  rw [Measure.restrict_apply' MO472391.isOpen_Ω1.measurableSet,
    Set.inter_eq_left.mpr hK_sub_Ω,
    MO472391.e1.isometry.hausdorffMeasure_preimage (Or.inr MO472391.e1.surjective),
    MO472391.e1.surjective.range_eq, Set.inter_univ] at hK_null
  exact MO472391.hausdorffMeasure_half_K_ne_zero hK_null
