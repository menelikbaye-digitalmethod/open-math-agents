import OMAStatements.S_mo_402676
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace OMA.P_mo_402676

open MeasureTheory OMA.S_mo_402676
open scoped BigOperators ENNReal

/-! ### Part 1: Cardinality of `pairIndices` -/

lemma card_pairIndices (n : ℕ) : (pairIndices n).card = n.choose 2 := by
  have h1 : (pairIndices n).card = ∑ p : Fin n × Fin n, if p.1 < p.2 then 1 else 0 := by
    rw [pairIndices, Finset.card_filter]
  rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ j : Fin n, (∑ i : Fin n, if i < j then 1 else 0) = (j : ℕ) := by
    intro j
    rw [← Finset.card_filter]
    have hfilt : (Finset.univ.filter fun i : Fin n => i < j) = Finset.Iio j := by
      ext i
      simp
    rw [hfilt, Fin.card_Iio]
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => j) n, Finset.sum_range_id, Nat.choose_two_right]

/-! ### Part 2: Order statistic (`kth`) bounds and 1-Lipschitz property -/

private def kthSet {ι : Type*} (s : Finset ι) (f : ι → ℝ) (k : ℕ) : Set ℝ :=
  {t : ℝ | k < (s.filter (fun i => f i ≤ t)).card}

lemma kthSet_nonempty {ι : Type*} {s : Finset ι} (f : ι → ℝ) {k : ℕ} (hk : k < s.card) :
    (kthSet s f k).Nonempty := by
  have hs : s.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hk)
  refine ⟨s.sup' hs f, ?_⟩
  change k < (s.filter (fun i => f i ≤ s.sup' hs f)).card
  have hfilt : s.filter (fun i => f i ≤ s.sup' hs f) = s := by
    rw [Finset.filter_eq_self]
    intro i hi
    exact Finset.le_sup' f hi
  rw [hfilt]
  exact hk

lemma kthSet_bddBelow {ι : Type*} {s : Finset ι} (f : ι → ℝ) {k : ℕ} (hk : k < s.card) :
    BddBelow (kthSet s f k) := by
  have hs : s.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hk)
  refine ⟨s.inf' hs f, ?_⟩
  intro t ht
  have hpos : 0 < (s.filter (fun i => f i ≤ t)).card := Nat.zero_lt_of_lt ht
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hi
  exact le_trans (Finset.inf'_le f hi.1) hi.2

lemma le_kth_of_forall_le {ι : Type*} {s : Finset ι} {f : ι → ℝ} {k : ℕ} {a : ℝ}
    (hk : k < s.card) (ha : ∀ i ∈ s, a ≤ f i) : a ≤ kth s f k := by
  apply le_csInf (kthSet_nonempty f hk)
  intro t ht
  have hpos : 0 < (s.filter (fun i => f i ≤ t)).card := Nat.zero_lt_of_lt ht
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hi
  exact le_trans (ha i hi.1) hi.2

lemma kth_le_of_forall_le {ι : Type*} {s : Finset ι} {f : ι → ℝ} {k : ℕ} {b : ℝ}
    (hk : k < s.card) (hb : ∀ i ∈ s, f i ≤ b) : kth s f k ≤ b := by
  apply csInf_le (kthSet_bddBelow f hk)
  change k < (s.filter (fun i => f i ≤ b)).card
  have hfilt : s.filter (fun i => f i ≤ b) = s := Finset.filter_eq_self.mpr hb
  rw [hfilt]
  exact hk

lemma kth_le_add_of_forall_le {ι : Type*} {s : Finset ι} {f g : ι → ℝ} {k : ℕ} {ε : ℝ}
    (hk : k < s.card) (hfg : ∀ i ∈ s, f i ≤ g i + ε) :
    kth s f k ≤ kth s g k + ε := by
  have hle : kth s f k - ε ≤ kth s g k := by
    apply le_csInf (kthSet_nonempty g hk)
    intro t ht
    have hmem : t + ε ∈ kthSet s f k := by
      change k < (s.filter (fun i => f i ≤ t + ε)).card
      have hsub : s.filter (fun i => g i ≤ t) ⊆ s.filter (fun i => f i ≤ t + ε) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, le_trans (hfg i hi.1) (by linarith [hi.2])⟩
      exact lt_of_lt_of_le ht (Finset.card_le_card hsub)
    have hinf : kth s f k ≤ t + ε := csInf_le (kthSet_bddBelow f hk) hmem
    linarith
  linarith

lemma abs_kth_sub_le {ι : Type*} {s : Finset ι} {f g : ι → ℝ} {k : ℕ} {ε : ℝ}
    (hk : k < s.card) (hfg : ∀ i ∈ s, |f i - g i| ≤ ε) :
    |kth s f k - kth s g k| ≤ ε := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 : kth s f k ≤ kth s g k + ε := kth_le_add_of_forall_le hk (fun i hi => by
      have := (abs_sub_le_iff.mp (hfg i hi)).1
      linarith)
    linarith
  · have h2 : kth s g k ≤ kth s f k + ε := kth_le_add_of_forall_le hk (fun i hi => by
      have := (abs_sub_le_iff.mp (hfg i hi)).2
      linarith)
    linarith

/-! ### Part 3: Grid approximation, continuity, and boundedness of `distanceOrder` -/

lemma abs_sub_gridCenter_le (q : ℕ) (hq : 0 < q) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |t - (((gridIndex q hq t : ℕ) : ℝ) + 1 / 2) / q| ≤ 1 / (2 * q) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmul : |(q : ℝ) * t - (((gridIndex q hq t : ℕ) : ℝ) + 1 / 2)| ≤ 1 / 2 := by
    by_cases ht1 : t < 1
    · have hqt0 : 0 ≤ (q : ℝ) * t := mul_nonneg (le_of_lt hqR) ht.1
      have hqt_lt : (q : ℝ) * t < q := by nlinarith
      have hfl_lt : ⌊(q : ℝ) * t⌋₊ < q := (Nat.floor_lt hqt0).mpr hqt_lt
      have hidx : (gridIndex q hq t : ℕ) = ⌊(q : ℝ) * t⌋₊ := by
        simp only [gridIndex]
        exact min_eq_right (by omega)
      rw [hidx]
      have hle := Nat.floor_le hqt0
      have hlt := Nat.lt_floor_add_one ((q : ℝ) * t)
      rw [abs_le]
      constructor <;> linarith
    · have hteq : t = 1 := le_antisymm ht.2 (not_lt.mp ht1)
      subst hteq
      have hfl : ⌊(q : ℝ) * 1⌋₊ = q := by
        rw [mul_one]
        exact Nat.floor_natCast q
      have hidx : (gridIndex q hq 1 : ℕ) = q - 1 := by
        simp only [gridIndex, hfl]
        exact min_eq_left (Nat.sub_le q 1)
      rw [hidx, Nat.cast_sub (Nat.succ_le_of_lt hq), Nat.cast_one]
      have : (q : ℝ) * 1 - ((q : ℝ) - 1 + 1 / 2) = 1 / 2 := by ring
      rw [this, abs_of_nonneg (by positivity)]
  have hrew : t - (((gridIndex q hq t : ℕ) : ℝ) + 1 / 2) / q =
      ((q : ℝ) * t - (((gridIndex q hq t : ℕ) : ℝ) + 1 / 2)) / q := by
    field_simp [ne_of_gt hqR]
  rw [hrew, abs_div, abs_of_pos hqR]
  have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hqR)
  have h1 : (1 / 2 : ℝ) / q = 1 / (2 * q) := by ring
  linarith

lemma dist_point_le {n : ℕ} {x y : Sample n} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |x i - y i| ≤ r) (j : Fin n) :
    dist (point x j) (point y j) ≤ Real.sqrt 2 * r := by
  have hsq : (dist (point x j) (point y j)) ^ 2 ≤ (Real.sqrt 2 * r) ^ 2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, point]
    have h0 : (x (j, 0) - y (j, 0)) ^ 2 ≤ r ^ 2 := by
      have habs := h (j, 0)
      nlinarith [abs_le.mp habs]
    have h1 : (x (j, 1) - y (j, 1)) ^ 2 ≤ r ^ 2 := by
      have habs := h (j, 1)
      nlinarith [abs_le.mp habs]
    have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have hnonneg : 0 ≤ Real.sqrt 2 * r := by positivity
  nlinarith [dist_nonneg (x := point x j) (y := point y j)]

lemma abs_dist_point_sub_le {n : ℕ} {x y : Sample n} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |x i - y i| ≤ r) (p : Fin n × Fin n) :
    |dist (point x p.1) (point x p.2) - dist (point y p.1) (point y p.2)| ≤
      2 * Real.sqrt 2 * r := by
  have h1 := dist_point_le hr h p.1
  have h2 := dist_point_le hr h p.2
  rw [abs_sub_le_iff]
  constructor
  · have ht1 := dist_triangle (point x p.1) (point y p.1) (point x p.2)
    have ht2 := dist_triangle (point y p.1) (point y p.2) (point x p.2)
    rw [dist_comm (point y p.2) (point x p.2)] at ht2
    linarith
  · have ht1 := dist_triangle (point y p.1) (point x p.1) (point y p.2)
    have ht2 := dist_triangle (point x p.1) (point x p.2) (point y p.2)
    rw [dist_comm (point y p.1) (point x p.1)] at ht1
    linarith

lemma abs_distanceOrder_sub_le {n k : ℕ} (hk : k < n.choose 2) {x y : Sample n} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i, |x i - y i| ≤ r) :
    |distanceOrder k x - distanceOrder k y| ≤ 2 * Real.sqrt 2 * r := by
  unfold distanceOrder
  apply abs_kth_sub_le (by rw [card_pairIndices]; exact hk)
  intro p _
  exact abs_dist_point_sub_le hr h p

lemma part1 {n k q : ℕ} (hk : k < n.choose 2) (hq : 0 < q)
    (x : Sample n) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    |distanceOrder k x - distanceOrder k (centers (encode q hq x))| ≤ Real.sqrt 2 / q := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hle := abs_distanceOrder_sub_le hk (x := x) (y := centers (encode q hq x))
    (r := 1 / (2 * (q : ℝ))) (by positivity) (fun i => by
      simpa [centers, encode] using abs_sub_gridCenter_le q hq (hx i))
  have heq : 2 * Real.sqrt 2 * (1 / (2 * (q : ℝ))) = Real.sqrt 2 / q := by
    field_simp [ne_of_gt hqR]
  linarith

lemma continuous_distanceOrder {n k : ℕ} (hk : k < n.choose 2) :
    Continuous (distanceOrder (n := n) k) := by
  have hlip : LipschitzWith (Real.toNNReal (2 * Real.sqrt 2)) (distanceOrder (n := n) k) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact abs_distanceOrder_sub_le hk dist_nonneg (fun i => by
      simpa [Real.dist_eq] using dist_le_pi_dist x y i)
  exact hlip.continuous

lemma norm_distanceOrder_le_of_mem_cube {n k : ℕ} (hk : k < n.choose 2)
    {x : Sample n} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ‖distanceOrder k x‖ ≤ Real.sqrt 2 := by
  have hcard : k < (pairIndices n).card := by rw [card_pairIndices]; exact hk
  have hnonneg : 0 ≤ distanceOrder k x :=
    le_kth_of_forall_le hcard (fun p _ => dist_nonneg)
  have hle : distanceOrder k x ≤ Real.sqrt 2 := by
    apply kth_le_of_forall_le hcard
    intro p _
    have hsq : (dist (point x p.1) (point x p.2)) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, point]
      have h0a := (hx (p.1, 0)).1; have h0b := (hx (p.1, 0)).2
      have h1a := (hx (p.2, 0)).1; have h1b := (hx (p.2, 0)).2
      have h2a := (hx (p.1, 1)).1; have h2b := (hx (p.1, 1)).2
      have h3a := (hx (p.2, 1)).1; have h3b := (hx (p.2, 1)).2
      have hsq0 : (x (p.1, 0) - x (p.2, 0)) ^ 2 ≤ 1 := by nlinarith
      have hsq1 : (x (p.1, 1) - x (p.2, 1)) ^ 2 ≤ 1 := by nlinarith
      rw [Real.sq_sqrt (by positivity)]
      linarith
    have hsqrt_nn : 0 ≤ Real.sqrt 2 := by positivity
    nlinarith [dist_nonneg (x := point x p.1) (y := point x p.2)]
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact hle

/-! ### Part 4: Measure of the unit cube and grid cells -/

private noncomputable def unitMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma isProbabilityMeasure_unitMeasure : IsProbabilityMeasure unitMeasure := by
  refine ⟨?_⟩
  rw [unitMeasure, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma isProbabilityMeasure_cube (n : ℕ) : IsProbabilityMeasure (cube n) := by
  have : IsProbabilityMeasure unitMeasure := isProbabilityMeasure_unitMeasure
  change IsProbabilityMeasure (Measure.pi (fun _ : Coordinates n => unitMeasure))
  infer_instance

private def cubeSet (n : ℕ) : Set (Sample n) :=
  Set.univ.pi (fun _ : Coordinates n => Set.Icc (0 : ℝ) 1)

private lemma ae_mem_cubeSet (n : ℕ) : ∀ᵐ x ∂(cube n), ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure (cube n) := isProbabilityMeasure_cube n
  have hmeas : MeasurableSet (cubeSet n) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hvol : cube n (cubeSet n) = 1 := by
    have : ∀ _ : Coordinates n, SigmaFinite (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      intro _; have := isProbabilityMeasure_unitMeasure; infer_instance
    rw [cube, cubeSet, Measure.pi_pi]
    simp
  have hcompl : cube n (cubeSet n)ᶜ = 0 := by
    rw [measure_compl hmeas (measure_ne_top _ _), measure_univ, hvol, tsub_self]
  have hae : ∀ᵐ x ∂(cube n), x ∈ cubeSet n := by
    rw [ae_iff]
    exact hcompl
  filter_upwards [hae] with x hx i
  exact hx i (Set.mem_univ i)

private def gridInterval (q : ℕ) (hq : 0 < q) (m : Fin q) : Set ℝ :=
  {t : ℝ | gridIndex q hq t = m}

private lemma gridInterval_eq_cases (q : ℕ) (hq : 0 < q) (m : Fin q) :
    (q = 1 ∧ gridInterval q hq m = Set.univ) ∨
    (1 < q ∧ m.val = 0 ∧ gridInterval q hq m = Set.Iio (1 / (q : ℝ))) ∨
    (1 < q ∧ 0 < m.val ∧ m.val < q - 1 ∧
      gridInterval q hq m = Set.Ico ((m.val : ℝ) / q) (((m.val : ℝ) + 1) / q)) ∨
    (1 < q ∧ m.val = q - 1 ∧ gridInterval q hq m = Set.Ici (((q - 1 : ℕ) : ℝ) / q)) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  by_cases hq1 : q = 1
  · left
    refine ⟨hq1, ?_⟩
    ext t
    simp only [gridInterval, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    apply Fin.ext
    simp only [gridIndex]
    have hm0 : m.val = 0 := by omega
    rw [hm0, hq1]
    simp
  · have hq2 : 1 < q := by omega
    by_cases hm0 : m.val = 0
    · right; left
      refine ⟨hq2, hm0, ?_⟩
      ext t
      simp only [gridInterval, Set.mem_ofPred_eq, Set.mem_Iio, Fin.ext_iff, gridIndex, hm0]
      constructor
      · intro h
        have hfl0 : ⌊(q : ℝ) * t⌋₊ = 0 := by omega
        have hlt1 : (q : ℝ) * t < 1 := (Nat.floor_eq_zero).mp hfl0
        exact (lt_div_iff₀ hqR).mpr (by linarith)
      · intro ht
        have hlt1 : (q : ℝ) * t < 1 := by
          have := (lt_div_iff₀ hqR).mp ht
          linarith
        have hfl0 : ⌊(q : ℝ) * t⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt1
        rw [hfl0]
        exact min_eq_right (Nat.zero_le _)
    · by_cases hmlt : m.val < q - 1
      · right; right; left
        refine ⟨hq2, by omega, hmlt, ?_⟩
        ext t
        simp only [gridInterval, Set.mem_ofPred_eq, Set.mem_Ico, Fin.ext_iff, gridIndex]
        constructor
        · intro h
          have hfl : ⌊(q : ℝ) * t⌋₊ = m.val := by omega
          have hm_pos : 0 < m.val := by omega
          have hqt0 : 0 ≤ (q : ℝ) * t := by
            by_contra hneg
            push Not at hneg
            have h0 : ⌊(q : ℝ) * t⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt hneg)
            omega
          have hge : (m.val : ℝ) ≤ (q : ℝ) * t := hfl ▸ Nat.floor_le hqt0
          have hlt : (q : ℝ) * t < (m.val : ℝ) + 1 := hfl ▸ Nat.lt_floor_add_one ((q : ℝ) * t)
          exact ⟨(div_le_iff₀ hqR).mpr (by linarith), (lt_div_iff₀ hqR).mpr (by linarith)⟩
        · rintro ⟨hle, hlt⟩
          have hge' : (m.val : ℝ) ≤ (q : ℝ) * t := by
            have := (div_le_iff₀ hqR).mp hle
            linarith
          have hlt' : (q : ℝ) * t < (m.val : ℝ) + 1 := by
            have := (lt_div_iff₀ hqR).mp hlt
            linarith
          have hqt0 : 0 ≤ (q : ℝ) * t := le_trans (Nat.cast_nonneg m.val) hge'
          have hfl : ⌊(q : ℝ) * t⌋₊ = m.val := (Nat.floor_eq_iff hqt0).mpr ⟨hge', hlt'⟩
          rw [hfl]
          exact min_eq_right (by omega)
      · right; right; right
        have hmeq : m.val = q - 1 := by omega
        refine ⟨hq2, hmeq, ?_⟩
        ext t
        simp only [gridInterval, Set.mem_ofPred_eq, Set.mem_Ici, Fin.ext_iff, gridIndex, hmeq]
        constructor
        · intro h
          have hge : q - 1 ≤ ⌊(q : ℝ) * t⌋₊ := by omega
          have hqt0 : 0 ≤ (q : ℝ) * t := by
            by_contra hneg
            push Not at hneg
            have h0 : ⌊(q : ℝ) * t⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt hneg)
            omega
          have hle_real : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) * t :=
            le_trans (Nat.cast_le.mpr hge) (Nat.floor_le hqt0)
          exact (div_le_iff₀ hqR).mpr (by linarith)
        · intro ht
          have hle_real : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) * t := by
            have := (div_le_iff₀ hqR).mp ht
            linarith
          have hge : q - 1 ≤ ⌊(q : ℝ) * t⌋₊ := Nat.le_floor hle_real
          exact min_eq_left hge

private lemma measurableSet_gridInterval (q : ℕ) (hq : 0 < q) (m : Fin q) :
    MeasurableSet (gridInterval q hq m) := by
  rcases gridInterval_eq_cases q hq m with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩
  · rw [h]; exact MeasurableSet.univ
  · rw [h]; exact measurableSet_Iio
  · rw [h]; exact measurableSet_Ico
  · rw [h]; exact measurableSet_Ici

private lemma unitMeasure_gridInterval (q : ℕ) (hq : 0 < q) (m : Fin q) :
    unitMeasure (gridInterval q hq m) = (q : ℝ≥0∞)⁻¹ := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [unitMeasure, Measure.restrict_apply (measurableSet_gridInterval q hq m)]
  have hinv : ENNReal.ofReal (1 / (q : ℝ)) = (q : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hqR, ENNReal.ofReal_natCast]
  rcases gridInterval_eq_cases q hq m with ⟨hq1, h⟩ | ⟨hq2, _, h⟩ | ⟨hq2, _, hmlt, h⟩ | ⟨hq2, _, h⟩
  · rw [h, Set.univ_inter, Real.volume_Icc, hq1]
    norm_num
  · rw [h]
    have hqle : (1 / (q : ℝ)) ≤ 1 := by
      rw [div_le_one hqR]
      exact_mod_cast (le_of_lt hq2)
    have hinter : Set.Iio (1 / (q : ℝ)) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 / (q : ℝ)) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, le_trans (le_of_lt h2) hqle⟩
    rw [hinter, Real.volume_Ico, sub_zero, hinv]
  · rw [h]
    have h0le : (0 : ℝ) ≤ (m.val : ℝ) / q := by positivity
    have hle1 : ((m.val : ℝ) + 1) / q ≤ 1 := by
      rw [div_le_one hqR]
      have : m.val + 1 ≤ q := by omega
      exact_mod_cast this
    have hinter : Set.Ico ((m.val : ℝ) / q) (((m.val : ℝ) + 1) / q) ∩ Set.Icc (0 : ℝ) 1 =
        Set.Ico ((m.val : ℝ) / q) (((m.val : ℝ) + 1) / q) := by
      apply Set.inter_eq_left.mpr
      intro t ⟨ht1, ht2⟩
      exact ⟨le_trans h0le ht1, le_trans (le_of_lt ht2) hle1⟩
    rw [hinter, Real.volume_Ico]
    have hsub : ((m.val : ℝ) + 1) / q - (m.val : ℝ) / q = 1 / (q : ℝ) := by ring
    rw [hsub, hinv]
  · rw [h]
    have h0le : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) / q := by positivity
    have hinter : Set.Ici (((q - 1 : ℕ) : ℝ) / q) ∩ Set.Icc (0 : ℝ) 1 =
        Set.Icc (((q - 1 : ℕ) : ℝ) / q) 1 := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, le_trans h0le h1, h2⟩
    rw [hinter, Real.volume_Icc, Nat.cast_sub (Nat.succ_le_of_lt hq), Nat.cast_one]
    have hsub : 1 - ((q : ℝ) - 1) / q = 1 / (q : ℝ) := by
      field_simp [ne_of_gt hqR]
      ring
    rw [hsub, hinv]

private def cell {n : ℕ} (q : ℕ) (hq : 0 < q) (a : Grid n q) : Set (Sample n) :=
  {x : Sample n | encode q hq x = a}

private lemma cell_eq_pi {n : ℕ} (q : ℕ) (hq : 0 < q) (a : Grid n q) :
    cell q hq a = Set.univ.pi (fun i : Coordinates n => gridInterval q hq (a i)) := by
  ext x
  simp [cell, encode, gridInterval, funext_iff]

private lemma measurableSet_cell {n : ℕ} (q : ℕ) (hq : 0 < q) (a : Grid n q) :
    MeasurableSet (cell q hq a) := by
  rw [cell_eq_pi]
  exact MeasurableSet.univ_pi (fun i => measurableSet_gridInterval q hq (a i))

private lemma cube_cell {n : ℕ} (q : ℕ) (hq : 0 < q) (a : Grid n q) :
    cube n (cell q hq a) = (Fintype.card (Grid n q) : ℝ≥0∞)⁻¹ := by
  have : ∀ _ : Coordinates n, SigmaFinite (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    intro _; have := isProbabilityMeasure_unitMeasure; infer_instance
  rw [cell_eq_pi, cube, Measure.pi_pi]
  have h1 : ∀ i : Coordinates n,
      volume.restrict (Set.Icc (0 : ℝ) 1) (gridInterval q hq (a i)) = (q : ℝ≥0∞)⁻¹ :=
    fun i => unitMeasure_gridInterval q hq (a i)
  simp_rw [h1]
  rw [Finset.prod_const, Finset.card_univ, ← ENNReal.inv_pow]
  have hcard : Fintype.card (Grid n q) = q ^ Fintype.card (Coordinates n) := by
    simp [Grid, Fintype.card_fin]
  rw [hcard, Nat.cast_pow]

private lemma pairwiseDisjoint_cell {n : ℕ} (q : ℕ) (hq : 0 < q) :
    Set.PairwiseDisjoint (Set.univ : Set (Grid n q)) (cell q hq) := by
  intro a _ b _ hab
  rw [Function.onFun, Set.disjoint_left]
  intro x hxa hxb
  exact hab (hxa.symm.trans hxb)

/-! ### Part 5: Expectation bound -/

private lemma integral_approx_eq_gridMean (n k q : ℕ) (hq : 0 < q) :
    Integrable (fun x : Sample n => distanceOrder k (centers (encode q hq x))) (cube n) ∧
    ∫ x, distanceOrder k (centers (encode q hq x)) ∂(cube n) = gridMean n k q := by
  have : IsProbabilityMeasure (cube n) := isProbabilityMeasure_cube n
  let Y : Sample n → ℝ := fun x => distanceOrder k (centers (encode q hq x))
  let term : Grid n q → Sample n → ℝ :=
    fun a => (cell q hq a).indicator (fun _ => distanceOrder k (centers a))
  have hY_eq : Y = fun x => ∑ a : Grid n q, term a x := by
    funext x
    symm
    rw [Finset.sum_eq_single (encode q hq x)]
    · simp [term, Y, cell]
    · intro b _ hba
      simp [term, cell, Ne.symm hba]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hterm_int : ∀ a : Grid n q, Integrable (term a) (cube n) := by
    intro a
    exact (integrable_const (distanceOrder k (centers a))).indicator (measurableSet_cell q hq a)
  have hY_int : Integrable Y (cube n) := by
    rw [hY_eq]
    exact integrable_finsetSum Finset.univ (fun a _ => hterm_int a)
  refine ⟨hY_int, ?_⟩
  change ∫ x, Y x ∂(cube n) = gridMean n k q
  rw [hY_eq, integral_finsetSum Finset.univ (fun a _ => hterm_int a)]
  have hterm_val : ∀ a : Grid n q,
      ∫ x, term a x ∂(cube n) =
        (Fintype.card (Grid n q) : ℝ)⁻¹ * distanceOrder k (centers a) := by
    intro a
    dsimp only [term]
    rw [integral_indicator_const _ (measurableSet_cell q hq a), smul_eq_mul,
      Measure.real_def, cube_cell q hq a, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hterm_val, ← Finset.mul_sum, gridMean, div_eq_inv_mul]

private lemma integrable_distanceOrder {n k : ℕ} (hk : k < n.choose 2) :
    Integrable (distanceOrder (n := n) k) (cube n) := by
  have : IsProbabilityMeasure (cube n) := isProbabilityMeasure_cube n
  refine Integrable.of_bound (continuous_distanceOrder hk).aestronglyMeasurable (Real.sqrt 2) ?_
  filter_upwards [ae_mem_cubeSet n] with x hx
  exact norm_distanceOrder_le_of_mem_cube hk hx

lemma part2 (n k q : ℕ) (hk : k < n.choose 2) (hq : 0 < q) :
    |∫ x, distanceOrder (n := n) k x ∂(cube n) - gridMean n k q| ≤ Real.sqrt 2 / q := by
  have : IsProbabilityMeasure (cube n) := isProbabilityMeasure_cube n
  let μ := cube n
  let X := distanceOrder (n := n) k
  let Y : Sample n → ℝ := fun x => X (centers (encode q hq x))
  let ε := Real.sqrt 2 / q
  obtain ⟨hY_int, hY_mean⟩ := integral_approx_eq_gridMean n k q hq
  have hX_int : Integrable X μ := integrable_distanceOrder hk
  calc
    |∫ x, X x ∂μ - gridMean n k q|
        = |∫ x, X x ∂μ - ∫ x, Y x ∂μ| := by rw [hY_mean]
    _ = |∫ x, (X x - Y x) ∂μ| := by rw [integral_sub hX_int hY_int]
    _ = ‖∫ x, (X x - Y x) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖X x - Y x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Sample n, ε ∂μ := by
      apply integral_mono_ae (hX_int.sub hY_int).norm (integrable_const ε)
      filter_upwards [ae_mem_cubeSet n] with x hx
      rw [Real.norm_eq_abs]
      exact part1 hk hq x hx
    _ = ε := by
      rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]

/-! ### Part 6: Tail bounds -/

private lemma cube_approx_tail_eq_gridTail (n k q : ℕ) (hq : 0 < q) (s : ℝ) :
    cube n {x : Sample n | s ≤ |distanceOrder k (centers (encode q hq x)) - gridMean n k q|} =
      gridTail n k q s := by
  let S : Finset (Grid n q) :=
    Finset.univ.filter (fun a : Grid n q => s ≤ |distanceOrder k (centers a) - gridMean n k q|)
  have hset :
      {x : Sample n | s ≤ |distanceOrder k (centers (encode q hq x)) - gridMean n k q|} =
        ⋃ a ∈ S, cell q hq a := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, S, Finset.mem_filter,
      Finset.mem_univ, true_and, cell]
    constructor
    · intro hx
      exact ⟨encode q hq x, hx, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ha
  rw [hset, measure_biUnion_finset]
  · simp_rw [cube_cell q hq]
    rw [Finset.sum_const, nsmul_eq_mul, gridTail, div_eq_mul_inv]
  · intro a _ b _ hab
    exact pairwiseDisjoint_cell q hq (Set.mem_univ a) (Set.mem_univ b) hab
  · intro a _
    exact measurableSet_cell q hq a

lemma part3 (n k q : ℕ) (hk : k < n.choose 2) (hq : 0 < q) (t : ℝ) :
    let μ := cube n
    let X := distanceOrder (n := n) k
    let m := ∫ x, X x ∂μ
    let ε := Real.sqrt 2 / q
    gridTail n k q (t + 2 * ε) ≤ μ {x | t ≤ |X x - m|} ∧
    μ {x | t ≤ |X x - m|} ≤ gridTail n k q (t - 2 * ε) := by
  dsimp only
  let μ := cube n
  let X := distanceOrder (n := n) k
  let Y : Sample n → ℝ := fun x => X (centers (encode q hq x))
  let m := ∫ x, X x ∂μ
  let g := gridMean n k q
  let ε := Real.sqrt 2 / q
  have hm : |m - g| ≤ ε := part2 n k q hk hq
  have hdiff : ∀ x : Sample n, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      abs (|X x - m| - |Y x - g|) ≤ 2 * ε := by
    intro x hx
    have h1 : |X x - Y x| ≤ ε := part1 hk hq x hx
    calc
      abs (|X x - m| - |Y x - g|)
          ≤ |(X x - m) - (Y x - g)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |(X x - Y x) - (m - g)| := by ring_nf
      _ ≤ |X x - Y x| + |m - g| := abs_sub _ _
      _ ≤ ε + ε := add_le_add h1 hm
      _ = 2 * ε := by ring
  constructor
  · rw [← cube_approx_tail_eq_gridTail n k q hq (t + 2 * ε)]
    apply measure_mono_ae
    filter_upwards [ae_mem_cubeSet n] with x hx hmem
    have hd := (abs_sub_le_iff.mp (hdiff x hx)).2
    change t ≤ |X x - m|
    change t + 2 * ε ≤ |Y x - g| at hmem
    linarith
  · rw [← cube_approx_tail_eq_gridTail n k q hq (t - 2 * ε)]
    apply measure_mono_ae
    filter_upwards [ae_mem_cubeSet n] with x hx hmem
    have hd := (abs_sub_le_iff.mp (hdiff x hx)).1
    change t - 2 * ε ≤ |Y x - g|
    change t ≤ |X x - m| at hmem
    linarith

lemma main_proof :
    ∀ (n k q : ℕ), 2 ≤ n → k < n.choose 2 → ∀ hq : 0 < q,
    let μ := cube n
    let X := distanceOrder (n := n) k
    let m := ∫ x, X x ∂μ
    let ε := Real.sqrt 2 / q
    (∀ x : Sample n, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      |X x - X (centers (encode q hq x))| ≤ ε) ∧
    |m - gridMean n k q| ≤ ε ∧
    ∀ t : ℝ,
      gridTail n k q (t + 2 * ε) ≤ μ {x | t ≤ |X x - m|} ∧
      μ {x | t ≤ |X x - m|} ≤ gridTail n k q (t - 2 * ε) := by
  intro n k q _ hk hq
  exact ⟨part1 hk hq, part2 n k q hk hq, part3 n k q hk hq⟩

end OMA.P_mo_402676

theorem OMA.solution : type_of% @OMA.S_mo_402676.main :=
  OMA.P_mo_402676.main_proof
