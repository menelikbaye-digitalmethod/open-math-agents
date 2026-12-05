import OMAStatements.S_mo_207688

open Filter Set MeasureTheory
open scoped BigOperators Topology ENNReal
open OMA.S_mo_207688

noncomputable local instance : MetricSpace (Fin 2) :=
  TopologicalSpace.metrizableSpaceMetric (Fin 2)

local instance : BorelSpace (Fin 2) := ⟨borel_eq_top_of_discrete.symm⟩

namespace OMA.X_mo_207688

abbrev U := Set.Icc (0 : ℝ) 1

noncomputable def clip (t : ℝ) : ℝ := min 1 (max 0 t)

theorem clip_nonneg (t : ℝ) : 0 ≤ clip t := le_min zero_le_one (le_max_left _ _)
theorem clip_le_one (t : ℝ) : clip t ≤ 1 := min_le_left _ _
theorem clip_monotone : Monotone clip :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

noncomputable def ramp (m j : ℕ) (x : ℝ) : ℝ := clip ((m : ℝ) * x - j)

theorem ramp_monotone (m j : ℕ) : Monotone (ramp m j) := by
  intro x y h
  exact clip_monotone (sub_le_sub_right (mul_le_mul_of_nonneg_left h (by positivity)) _)

theorem sum_ramp (m : ℕ) (x : U) :
    ∑ j ∈ Finset.range m, ramp m j x = (m : ℝ) * (x : ℝ) := by
  let F (j : ℕ) : ℝ := max 0 ((m : ℝ) * (x : ℝ) - j)
  have h (j : ℕ) : ramp m j x = F j - F (j + 1) := by
    dsimp [ramp, clip, F]
    push_cast
    rcases le_or_gt ((m : ℝ) * (x : ℝ) - j) 0 with hj | hj
    · rw [max_eq_left hj, max_eq_left (by linarith), min_eq_right (by norm_num)]
      ring
    rcases le_or_gt ((m : ℝ) * (x : ℝ) - j) 1 with hj' | hj'
    · rw [max_eq_right hj.le, max_eq_left (by linarith), min_eq_right hj']
      ring
    · rw [max_eq_right hj.le, max_eq_right (by linarith), min_eq_left hj'.le]
      ring
  have hm : (0 : ℝ) ≤ m := by positivity
  have hx0 := x.property.1
  have hx1 := x.property.2
  simp_rw [h]
  rw [Finset.sum_range_sub']
  simp only [F, Nat.cast_zero, sub_zero]
  rw [max_eq_right (mul_nonneg hm hx0), max_eq_left (by nlinarith)]
  ring

theorem sum_ramp_product (m : ℕ) (x y : U) :
    |(∑ j ∈ Finset.range m, ramp m j x * ramp m j y) -
        (m : ℝ) * min (x : ℝ) y| ≤ 1 := by
  let z : U := ⟨min (x : ℝ) y, le_min x.property.1 y.property.1,
    (min_le_left _ _).trans x.property.2⟩
  let err (j : ℕ) := ramp m j z - ramp m j x * ramp m j y
  have hleast (j : ℕ) :
      ramp m j z = min (ramp m j x) (ramp m j y) := by
    rcases le_total (x : ℝ) y with hxy | hyx
    · exact (congrArg (ramp m j) (min_eq_left hxy)).trans
        (min_eq_left (ramp_monotone m j hxy)).symm
    · exact (congrArg (ramp m j) (min_eq_right hyx)).trans
        (min_eq_right (ramp_monotone m j hyx)).symm
  have hbound (j : ℕ) : 0 ≤ err j ∧ err j ≤ 1 := by
    have hx0 := clip_nonneg ((m : ℝ) * (x : ℝ) - j)
    have hy0 := clip_nonneg ((m : ℝ) * (y : ℝ) - j)
    have hx1 := clip_le_one ((m : ℝ) * (x : ℝ) - j)
    have hy1 := clip_le_one ((m : ℝ) * (y : ℝ) - j)
    change 0 ≤ ramp m j x at hx0
    change 0 ≤ ramp m j y at hy0
    change ramp m j x ≤ 1 at hx1
    change ramp m j y ≤ 1 at hy1
    dsimp only [err]
    rw [hleast]
    constructor
    · exact sub_nonneg.mpr (le_min (mul_le_of_le_one_right hx0 hy1)
        (mul_le_of_le_one_left hy0 hx1))
    · exact (sub_le_self _ (mul_nonneg hx0 hy0)).trans ((min_le_left _ _).trans hx1)
  let s := (Finset.range m).filter
    (fun j : ℕ => (j : ℝ) < (m : ℝ) * (z : ℝ) ∧ (m : ℝ) * (z : ℝ) < (j : ℝ) + 1)
  have hs : s.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    rcases lt_trichotomy i j with hij | hij | hij
    · have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
      linarith
    · exact hij
    · have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
      linarith
  have hsupport (j : ℕ) (hj : j ∈ Finset.range m) (hn : j ∉ s) : err j = 0 := by
    have hn' : ¬ ((j : ℝ) < (m : ℝ) * (z : ℝ) ∧
        (m : ℝ) * (z : ℝ) < (j : ℝ) + 1) := by
      intro h
      exact hn (Finset.mem_filter.mpr ⟨hj, h⟩)
    have hx1 : ramp m j x ≤ 1 := clip_le_one _
    have hy1 : ramp m j y ≤ 1 := clip_le_one _
    by_cases hc : (m : ℝ) * (z : ℝ) ≤ j
    · have hz : ramp m j z = 0 := by
        simp [ramp, clip, max_eq_left (sub_nonpos.mpr hc)]
      have hz' : min (ramp m j x) (ramp m j y) = 0 := (hleast j).symm.trans hz
      rw [min_eq_iff] at hz'
      rcases hz' with h | h
      · simp [err, hz, h.1]
      · simp [err, hz, h.1]
    · have hc' : (j : ℝ) + 1 ≤ (m : ℝ) * (z : ℝ) :=
        le_of_not_gt fun h => hn' ⟨lt_of_not_ge hc, h⟩
      have hz : ramp m j z = 1 := by
        have hu : (1 : ℝ) ≤ (m : ℝ) * (z : ℝ) - j := by linarith
        exact min_eq_left (hu.trans (le_max_right _ _))
      have hz' := hleast j
      rw [hz] at hz'
      have hx : ramp m j x = 1 := le_antisymm hx1 (hz'.trans_le (min_le_left _ _))
      have hy : ramp m j y = 1 := le_antisymm hy1 (hz'.trans_le (min_le_right _ _))
      simp [err, hz, hx, hy]
  have hsum : (∑ j ∈ Finset.range m, err j) ≤ 1 := by
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hsupport]
    calc
      (∑ j ∈ s, err j) ≤ ∑ _j ∈ s, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hbound j).2
      _ = s.card := by simp
      _ ≤ 1 := by exact_mod_cast hs
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range m, err j :=
    Finset.sum_nonneg fun j _ => (hbound j).1
  dsimp only [err] at hsum hnonneg
  rw [Finset.sum_sub_distrib, sum_ramp] at hsum hnonneg
  change 0 ≤ (m : ℝ) * min (x : ℝ) y -
    ∑ j ∈ Finset.range m, ramp m j x * ramp m j y at hnonneg
  change (m : ℝ) * min (x : ℝ) y -
    (∑ j ∈ Finset.range m, ramp m j x * ramp m j y) ≤ 1 at hsum
  rw [abs_sub_comm, abs_of_nonneg hnonneg]
  exact hsum

noncomputable def threshold (n : ℕ) : U → ℝ :=
  fun x => ramp (2 * n.sqrt + 1) (n - n.sqrt ^ 2) x

theorem threshold_block (k j : ℕ) (hj : j < 2 * k + 1) (x : U) :
    threshold (k ^ 2 + j) x = ramp (2 * k + 1) j x := by
  have h : (k ^ 2 + j).sqrt = k := Nat.sqrt_add_eq' k (by omega)
  simp [threshold, h]

/-- Complete square-indexed blocks contribute at most one unit of error each. -/
theorem prefix_error (u : ℕ → ℝ) (a : ℝ)
    (hterm : ∀ i, |u i - a| ≤ 1)
    (hblock : ∀ k, |∑ j ∈ Finset.range (2 * k + 1), (u (k ^ 2 + j) - a)| ≤ 1)
    (N : ℕ) : |∑ i ∈ Finset.range N, (u i - a)| ≤ 3 * (N.sqrt : ℝ) := by
  have hfull (k : ℕ) : |∑ i ∈ Finset.range (k ^ 2), (u i - a)| ≤ (k : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      rw [heq, Finset.sum_range_add]
      exact (abs_add_le _ _).trans (by simpa using add_le_add ih (hblock k))
  let k := N.sqrt
  have hle : k ^ 2 ≤ N := Nat.sqrt_le' N
  have hremain : N - k ^ 2 ≤ 2 * k := by
    change N - N.sqrt ^ 2 ≤ 2 * N.sqrt
    rw [pow_two]
    have h := Nat.sqrt_le_add N
    omega
  have hN : N = k ^ 2 + (N - k ^ 2) := by omega
  have htail : |∑ j ∈ Finset.range (N - k ^ 2), (u (k ^ 2 + j) - a)| ≤ 2 * (k : ℝ) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (N - k ^ 2), |u (k ^ 2 + j) - a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (N - k ^ 2), (1 : ℝ) := Finset.sum_le_sum fun _ _ => hterm _
      _ ≤ 2 * (k : ℝ) := by
        simpa using (show ((N - k ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) * k by exact_mod_cast hremain)
  conv_lhs => rw [hN]
  rw [Finset.sum_range_add]
  exact (abs_add_le _ _).trans (by linarith [hfull k])

abbrev Bit := Fin 2

noncomputable def weighted {A : Type} [Fintype A] [MeasurableSpace A]
    (w : A → ℝ) (h : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) : ProbabilityMeasure A :=
  ⟨∑ a, ENNReal.ofReal (w a) • Measure.dirac a, ⟨by
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => h a), hs, ENNReal.ofReal_one]⟩⟩

theorem weighted_atom {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (w : A → ℝ) (h : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (a : A) :
    (weighted w h hs : Measure A) {a} = ENNReal.ofReal (w a) := by
  classical
  change (∑ b, ENNReal.ofReal (w b) • Measure.dirac b) {a} = _
  rw [Measure.finsetSum_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp [Measure.smul_apply]
  · intro b _ hb
    simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem, hb]

theorem weighted_test {A : Type} [Fintype A] [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] [T2Space A]
    (w : A → ℝ) (h : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (g : C(A, ℝ)) :
    (∫ a, g a ∂(weighted w h hs : Measure A)) = ∑ a, w a * g a := by
  rw [integral_fintype (g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp [measureReal_def, weighted_atom, ENNReal.toReal_ofReal, h, smul_eq_mul]

theorem continuous_weighted {A D : Type} [Fintype A] [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] [T2Space A] [TopologicalSpace D]
    (w : D → A → ℝ) (h : ∀ x a, 0 ≤ w x a) (hs : ∀ x, ∑ a, w x a = 1)
    (hw : ∀ a, Continuous (fun x => w x a)) :
    Continuous (fun x => weighted (w x) (h x) (hs x)) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro g
  simp_rw [weighted_test]
  exact continuous_finsetSum _ fun a _ => (hw a).mul continuous_const

noncomputable def atom {A : Type} [MeasurableSpace A] (μ : ProbabilityMeasure A) (a : A) : ℝ :=
  (μ : Measure A).real {a}

theorem continuous_atom {A : Type} [TopologicalSpace A] [DiscreteTopology A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] (a : A) :
    Continuous (fun μ : ProbabilityMeasure A => atom μ a) := by
  let g : C(A, ℝ) := ⟨Set.indicator {a} 1, continuous_of_discreteTopology⟩
  have h := ProbabilityMeasure.continuous_integral_continuousMap g
  simp_rw [show ∀ μ : ProbabilityMeasure A, (∫ x, g x ∂(μ : Measure A)) = atom μ a by
    intro μ
    exact integral_indicator_one (measurableSet_singleton a)] at h
  exact h

theorem atom_prod (a b : ProbabilityMeasure Bit) (i j : Bit) :
    atom (a.prod b) (i, j) = atom a i * atom b j := by
  simp only [atom, measureReal_def, ProbabilityMeasure.toMeasure_prod,
    ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]

theorem atom_pair (a : ProbabilityMeasure Bit) : atom a 0 + atom a 1 = 1 := by
  have h := sum_measureReal_singleton (μ := (a : Measure Bit)) (s := Finset.univ)
  simpa only [Fin.sum_univ_two, Finset.coe_univ, measureReal_def, measure_univ,
    ENNReal.toReal_one, atom] using h

noncomputable def bitWeight (p : ℝ) (i : Bit) : ℝ := if i = 1 then p else 1 - p

theorem bitWeight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : Bit) :
    0 ≤ bitWeight p i := by
  unfold bitWeight
  split <;> linarith

theorem sum_bitWeight (p : ℝ) : ∑ i, bitWeight p i = 1 := by
  simp [Fin.sum_univ_two, bitWeight]

noncomputable def bernoulli (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : ProbabilityMeasure Bit :=
  weighted (bitWeight p) (bitWeight_nonneg h0 h1) (sum_bitWeight p)

theorem bernoulli_atom (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : Bit) :
    atom (bernoulli p h0 h1) i = bitWeight p i := by
  simp [bernoulli, atom, measureReal_def, weighted_atom, ENNReal.toReal_ofReal,
    bitWeight_nonneg h0 h1]

theorem continuous_bernoulli {D : Type} [TopologicalSpace D] {f : D → ℝ}
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (hf : Continuous f) :
    Continuous (fun x => bernoulli (f x) (h0 x) (h1 x)) := by
  apply continuous_weighted
  intro a
  by_cases ha : a = 1
  · simpa [bitWeight, ha] using hf
  · have h : Continuous (fun x : D => (1 : ℝ) - f x) := by fun_prop
    simpa only [bitWeight, if_neg ha] using h

theorem weighted_product_test (a b : ProbabilityMeasure Bit) (g : C(Bit × Bit, ℝ)) :
    (∫ z, g z ∂(a.prod b : Measure (Bit × Bit))) =
      g (0, 0) * (atom a 0 * atom b 0) + g (0, 1) * (atom a 0 * atom b 1) +
      g (1, 0) * (atom a 1 * atom b 0) + g (1, 1) * (atom a 1 * atom b 1) := by
  rw [integral_fintype (g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  change (∑ z : Bit × Bit, atom (a.prod b) z * g z) = _
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, atom_prod]
  ring

theorem threshold_nonneg (n : ℕ) (x : U) : 0 ≤ threshold n x := clip_nonneg _
theorem threshold_le_one (n : ℕ) (x : U) : threshold n x ≤ 1 := clip_le_one _

theorem continuous_threshold (n : ℕ) : Continuous (threshold n) := by
  unfold threshold ramp clip
  fun_prop

noncomputable def binaryKernel (n : ℕ) : C(U, ProbabilityMeasure Bit) :=
  ⟨fun x => bernoulli (threshold n x) (threshold_nonneg n x) (threshold_le_one n x),
    continuous_bernoulli (threshold_nonneg n) (threshold_le_one n) (continuous_threshold n)⟩

noncomputable def kernels (n : ℕ) : ProductKernel U U Bit Bit :=
  ⟨⟨fun x => (binaryKernel n x.1).prod (binaryKernel n x.2),
    ProbabilityMeasure.continuous_prod.comp
      (((binaryKernel n).continuous.comp continuous_fst).prodMk
        ((binaryKernel n).continuous.comp continuous_snd))⟩,
    binaryKernel n, binaryKernel n, fun _ => rfl⟩

noncomputable def targetWeight (x : U × U) (z : Bit × Bit) : ℝ :=
  let a := (x.1 : ℝ)
  let b := (x.2 : ℝ)
  let c := min a b
  if z.1 = 1 then (if z.2 = 1 then c else a - c)
  else (if z.2 = 1 then b - c else 1 - a - b + c)

theorem targetWeight_nonneg (x : U × U) (z : Bit × Bit) : 0 ≤ targetWeight x z := by
  have h1 := x.1.property
  have h2 := x.2.property
  dsimp [targetWeight]
  rcases le_total (x.1 : ℝ) x.2 with h | h
  · rw [min_eq_left h]
    split <;> split <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [min_eq_right h]
    split <;> split <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem targetWeight_sum (x : U × U) : ∑ z, targetWeight x z = 1 := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, targetWeight]

noncomputable def target : C(U × U, ProbabilityMeasure (Bit × Bit)) :=
  ⟨fun x => weighted (targetWeight x) (targetWeight_nonneg x) (targetWeight_sum x), by
    apply continuous_weighted
    intro z
    dsimp [targetWeight]
    split <;> split <;> fun_prop⟩

theorem target_atom (x : U × U) (z : Bit × Bit) :
    (target x : Measure (Bit × Bit)) {z} = ENNReal.ofReal (targetWeight x z) :=
  weighted_atom (targetWeight x) (targetWeight_nonneg x) (targetWeight_sum x) z

theorem ramp_averages {D : Type} (u : ℕ → D → ℝ) (a : D → ℝ)
    (h : ∀ x N, |∑ i ∈ Finset.range N, (u i x - a x)| ≤ 3 * (N.sqrt : ℝ)) :
    TendstoUniformly (fun (n : ℕ) x => ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1), u i x)
      a atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / ε)
  filter_upwards [eventually_ge_atTop (k ^ 2)] with n hn x
  let N := n + 1
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.succ_pos n
  have hks : (k : ℝ) ≤ (N.sqrt : ℝ) := by
    exact_mod_cast Nat.le_sqrt'.mpr (hn.trans (Nat.le_succ n))
  have hm : 3 < ε * (N.sqrt : ℝ) := by
    have hmk := (div_lt_iff₀ hε).mp (hk.trans_le hks)
    nlinarith
  have hs0 : (0 : ℝ) < (N.sqrt : ℝ) := by
    exact_mod_cast Nat.sqrt_pos.mpr (Nat.succ_pos n)
  have hsq : (N.sqrt : ℝ) * (N.sqrt : ℝ) ≤ N := by exact_mod_cast Nat.sqrt_le N
  have hdiff :
      (N : ℝ)⁻¹ * (∑ i ∈ Finset.range N, u i x) - a x =
        (∑ i ∈ Finset.range N, (u i x - a x)) / (N : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← div_eq_inv_mul]
    field_simp
  change |a x - (((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1), u i x)| < ε
  have hNcast : (N : ℝ) = (n : ℝ) + 1 := by simp [N]
  rw [abs_sub_comm, ← hNcast]
  change |(N : ℝ)⁻¹ * (∑ i ∈ Finset.range N, u i x) - a x| < ε
  rw [hdiff, abs_div, abs_of_pos hN, div_lt_iff₀ hN]
  calc
    _ ≤ 3 * (N.sqrt : ℝ) := h x N
    _ < (ε * (N.sqrt : ℝ)) * (N.sqrt : ℝ) := mul_lt_mul_of_pos_right hm hs0
    _ ≤ ε * N := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq hε.le

theorem threshold_prefix (x : U) (N : ℕ) :
    |∑ i ∈ Finset.range N, (threshold i x - (x : ℝ))| ≤ 3 * (N.sqrt : ℝ) := by
  apply prefix_error
  · intro i
    rw [abs_le]
    constructor <;> linarith [threshold_nonneg i x, threshold_le_one i x, x.property.1, x.property.2]
  · intro k
    have heq : (∑ j ∈ Finset.range (2 * k + 1), threshold (k ^ 2 + j) x) =
        ∑ j ∈ Finset.range (2 * k + 1), ramp (2 * k + 1) j x :=
      Finset.sum_congr rfl fun j hj => threshold_block k j (Finset.mem_range.mp hj) x
    rw [Finset.sum_sub_distrib, heq, sum_ramp, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp

theorem product_prefix (x y : U) (N : ℕ) :
    |∑ i ∈ Finset.range N, (threshold i x * threshold i y - min (x : ℝ) y)| ≤
      3 * (N.sqrt : ℝ) := by
  apply prefix_error
  · intro i
    have h0 := mul_nonneg (threshold_nonneg i x) (threshold_nonneg i y)
    have h1 := (mul_le_of_le_one_right (threshold_nonneg i x) (threshold_le_one i y)).trans
      (threshold_le_one i x)
    have h2 := le_min x.property.1 y.property.1
    have h3 := (min_le_left (x : ℝ) (y : ℝ)).trans x.property.2
    rw [abs_le]
    constructor <;> linarith
  · intro k
    have heq : (∑ j ∈ Finset.range (2 * k + 1), threshold (k ^ 2 + j) x *
        threshold (k ^ 2 + j) y) =
        ∑ j ∈ Finset.range (2 * k + 1), ramp (2 * k + 1) j x * ramp (2 * k + 1) j y := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [threshold_block k j (Finset.mem_range.mp hj), threshold_block k j (Finset.mem_range.mp hj)]
    rw [Finset.sum_sub_distrib, heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact sum_ramp_product (2 * k + 1) x y

noncomputable def testPolynomial (g : C(Bit × Bit, ℝ)) (p : ℝ × ℝ × ℝ) : ℝ :=
  g (0, 0) + (g (1, 0) - g (0, 0)) * p.1 + (g (0, 1) - g (0, 0)) * p.2.1 +
    (g (1, 1) - g (1, 0) - g (0, 1) + g (0, 0)) * p.2.2

theorem uniformContinuous_testPolynomial (g : C(Bit × Bit, ℝ)) :
    UniformContinuous (testPolynomial g) := by
  unfold testPolynomial
  exact ((uniformContinuous_const.add
    (Real.uniformContinuous_const_mul.comp uniformContinuous_fst)).add
    (Real.uniformContinuous_const_mul.comp (uniformContinuous_fst.comp uniformContinuous_snd))).add
    (Real.uniformContinuous_const_mul.comp (uniformContinuous_snd.comp uniformContinuous_snd))

theorem kernel_test (g : C(Bit × Bit, ℝ)) (i : ℕ) (x : U × U) :
    (∫ y, g y ∂((kernels i).val x : Measure (Bit × Bit))) =
      testPolynomial g (threshold i x.1, threshold i x.2, threshold i x.1 * threshold i x.2) := by
  change (∫ y, g y ∂((binaryKernel i x.1).prod (binaryKernel i x.2) : Measure (Bit × Bit))) = _
  rw [weighted_product_test]
  simp [binaryKernel, bernoulli_atom, bitWeight, testPolynomial]
  ring

theorem target_test (g : C(Bit × Bit, ℝ)) (x : U × U) :
    (∫ y, g y ∂(target x : Measure (Bit × Bit))) =
      testPolynomial g (x.1, x.2, min (x.1 : ℝ) x.2) := by
  change (∫ y, g y ∂(weighted (targetWeight x) (targetWeight_nonneg x)
    (targetWeight_sum x) : Measure (Bit × Bit))) = _
  rw [weighted_test, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, targetWeight, testPolynomial]
  ring

theorem averages_converge (g : C(Bit × Bit, ℝ)) :
    TendstoUniformly (fun (n : ℕ) (x : U × U) => ((n : ℝ) + 1)⁻¹ *
      ∑ i ∈ Finset.range (n + 1), ∫ y, g y ∂((kernels i).val x : Measure (Bit × Bit)))
      (fun x => ∫ y, g y ∂(target x : Measure (Bit × Bit))) atTop := by
  have h₁ := ramp_averages (fun i (x : U × U) => threshold i x.1) (fun x => (x.1 : ℝ))
    (fun x => threshold_prefix x.1)
  have h₂ := ramp_averages (fun i (x : U × U) => threshold i x.2) (fun x => (x.2 : ℝ))
    (fun x => threshold_prefix x.2)
  have h₃ := ramp_averages (fun i (x : U × U) => threshold i x.1 * threshold i x.2)
    (fun x => min (x.1 : ℝ) x.2) (fun x => product_prefix x.1 x.2)
  have hc := (uniformContinuous_testPolynomial g).comp_tendstoUniformly (h₁.prodMk (h₂.prodMk h₃))
  have hsum (n : ℕ) (x : U × U) :
      ((n : ℝ) + 1)⁻¹ * (∑ i ∈ Finset.range (n + 1),
        testPolynomial g (threshold i x.1, threshold i x.2, threshold i x.1 * threshold i x.2)) =
      testPolynomial g
        (((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1), threshold i x.1,
         ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1), threshold i x.2,
         ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1), threshold i x.1 * threshold i x.2) := by
    simp only [testPolynomial, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  simp_rw [kernel_test, target_test, hsum]
  have hdiag : Tendsto (fun n : ℕ => (n, n, n)) atTop
      ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) :=
    tendsto_id.prodMk (tendsto_id.prodMk tendsto_id)
  intro s hs
  exact hdiag.eventually (hc s hs)

noncomputable local instance kernelMeasurable : MeasurableSpace (ProductKernel U U Bit Bit) := borel _
local instance kernelBorel : BorelSpace (ProductKernel U U Bit Bit) := ⟨rfl⟩

theorem diagonal_bit (K : ProductKernel U U Bit Bit) (x : U)
    (h01 : atom (K.val (x, x)) (0, 1) = 0) (h10 : atom (K.val (x, x)) (1, 0) = 0) :
    atom (K.val (x, x)) (1, 1) = 0 ∨ atom (K.val (x, x)) (1, 1) = 1 := by
  obtain ⟨K₁, K₂, h⟩ := K.property
  have hK : K.val (x, x) = (K₁ x).prod (K₂ x) := Subtype.ext (h (x, x))
  rw [hK, atom_prod] at h01 h10 ⊢
  rcases mul_eq_zero.mp h10 with ha0 | hb0
  · left
    rw [ha0, zero_mul]
  · have hb1 : atom (K₂ x) 1 = 1 := by linarith [atom_pair (K₂ x)]
    have ha0 : atom (K₁ x) 0 = 0 := by simpa [hb1] using h01
    have ha1 : atom (K₁ x) 1 = 1 := by linarith [atom_pair (K₁ x)]
    right
    rw [ha1, hb1, one_mul]

theorem measurable_eval_atom (x : U × U) (z : Bit × Bit) :
    Measurable (fun K : ProductKernel U U Bit Bit => (K.val x : Measure (Bit × Bit)) {z}) := by
  have hc : Continuous (fun K : ProductKernel U U Bit Bit => atom (K.val x) z) :=
    (continuous_atom z).comp ((continuous_eval_const x).comp continuous_subtype_val)
  convert hc.measurable.ennreal_ofReal using 1
  ext K
  exact (ENNReal.ofReal_toReal (measure_ne_top (K.val x : Measure (Bit × Bit)) {z})).symm

theorem no_mixture (ρ : ProbabilityMeasure (ProductKernel U U Bit Bit))
    (h : ∀ (x : U × U) (B : Set (Bit × Bit)), MeasurableSet B →
      (target x : Measure (Bit × Bit)) B =
        ∫⁻ K : ProductKernel U U Bit Bit, (K.val x : Measure (Bit × Bit)) B
          ∂(ρ : Measure (ProductKernel U U Bit Bit))) : False := by
  have h01 (x : U) :
      ∀ᵐ K ∂(ρ : Measure (ProductKernel U U Bit Bit)), (K.val (x, x) : Measure (Bit × Bit)) {(0, 1)} = 0 := by
    apply (lintegral_eq_zero_iff (measurable_eval_atom (x, x) (0, 1))).mp
    rw [← h _ _ (measurableSet_singleton _), target_atom]
    simp [targetWeight]
  have h10 (x : U) :
      ∀ᵐ K ∂(ρ : Measure (ProductKernel U U Bit Bit)), (K.val (x, x) : Measure (Bit × Bit)) {(1, 0)} = 0 := by
    apply (lintegral_eq_zero_iff (measurable_eval_atom (x, x) (1, 0))).mp
    rw [← h _ _ (measurableSet_singleton _), target_atom]
    simp [targetWeight]
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense U
  have hboth : ∀ᵐ K ∂(ρ : Measure (ProductKernel U U Bit Bit)), ∀ x ∈ D,
      atom (K.val (x, x)) (0, 1) = 0 ∧ atom (K.val (x, x)) (1, 0) = 0 := by
    apply (ae_ball_iff hDcount).mpr
    intro x _
    filter_upwards [h01 x, h10 x] with K hx hy
    simp [atom, measureReal_def, hx, hy]
  have heq : (fun K : ProductKernel U U Bit Bit =>
      (K.val (0, 0) : Measure (Bit × Bit)) {(1, 1)}) =ᵐ[(ρ : Measure (ProductKernel U U Bit Bit))]
      (fun K : ProductKernel U U Bit Bit => (K.val (1, 1) : Measure (Bit × Bit)) {(1, 1)}) := by
    filter_upwards [hboth] with K hK
    have hc (z : Bit × Bit) : Continuous (fun x : U => atom (K.val (x, x)) z) :=
      (continuous_atom z).comp (K.val.continuous.comp (continuous_id.prodMk continuous_id))
    have hzero (z : Bit × Bit) (hz : ∀ x ∈ D, atom (K.val (x, x)) z = 0) (x : U) :
        atom (K.val (x, x)) z = 0 := by
      have hclosed : IsClosed {x : U | atom (K.val (x, x)) z = 0} :=
        isClosed_eq (hc z) continuous_const
      exact closure_minimal (fun y hy => hz y hy) hclosed (hDdense x)
    let f (x : U) := atom (K.val (x, x)) (1, 1)
    have hf (x : U) : f x = 0 ∨ f x = 1 :=
      diagonal_bit K x (hzero _ (fun t ht => (hK t ht).1) x)
        (hzero _ (fun t ht => (hK t ht).2) x)
    have hrange : IsPreconnected (Set.range f) := isPreconnected_range (hc (1, 1))
    have hfc : f 0 = f 1 := by
      rcases hf 0 with h₀ | h₀ <;> rcases hf 1 with h₁ | h₁
      · rw [h₀, h₁]
      · have hmid : (1 / 2 : ℝ) ∈ Set.range f :=
          hrange.Icc_subset ⟨0, h₀⟩ ⟨1, h₁⟩ (by norm_num)
        obtain ⟨t, ht⟩ := hmid
        rcases hf t with h' | h' <;> linarith
      · have hmid : (1 / 2 : ℝ) ∈ Set.range f :=
          hrange.Icc_subset ⟨1, h₁⟩ ⟨0, h₀⟩ (by norm_num)
        obtain ⟨t, ht⟩ := hmid
        rcases hf t with h' | h' <;> linarith
      · rw [h₀, h₁]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hfc
  have hInt := lintegral_congr_ae heq
  rw [← h _ _ (measurableSet_singleton _), ← h _ _ (measurableSet_singleton _),
    target_atom, target_atom] at hInt
  norm_num [targetWeight] at hInt

end OMA.X_mo_207688

open OMA.X_mo_207688 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207688.main) := by
  intro h
  obtain ⟨ρ, hρ⟩ := h U U Bit Bit kernels target averages_converge
  exact OMA.X_mo_207688.no_mixture ρ hρ
