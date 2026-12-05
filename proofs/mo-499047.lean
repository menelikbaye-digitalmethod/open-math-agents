import OMAStatements.S_mo_499047
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set MeasureTheory Filter
open scoped BigOperators Topology

open OMA.S_mo_499047

namespace ExcursionRange

noncomputable section

section

variable {V : Type*} [DecidableEq V]

theorem rangeSize_le_length (path : ℕ → V) (n : ℕ) : rangeSize path n ≤ n := by
  unfold rangeSize visited
  exact Finset.card_image_le.trans_eq (Finset.card_range n)

theorem rangeSize_monotone (path : ℕ → V) : Monotone (rangeSize path) := by
  intro a b hab
  apply Finset.card_le_card
  exact Finset.image_subset_image (Finset.range_mono hab)

theorem sum_visitCount (path : ℕ → V) (n : ℕ) :
    (∑ x ∈ visited path n, (visitCount path n x : ℝ)) = n := by
  exact_mod_cast (show (∑ x ∈ visited path n, visitCount path n x) = n from by
    unfold visited visitCount
    rw [← Finset.card_eq_sum_card_fiberwise (fun i hi => Finset.mem_image_of_mem path hi), Finset.card_range])

theorem collisions_nonneg (path : ℕ → V) (n : ℕ) : 0 ≤ collisions path n :=
  Finset.sum_nonneg fun x _ => sq_nonneg (visitCount path n x : ℝ)

theorem cauchy_range (path : ℕ → V) (n : ℕ) :
    (n : ℝ) ^ 2 ≤ (rangeSize path n : ℝ) * collisions path n := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (visited path n)
    (fun _ => (1 : ℝ)) (fun x => (visitCount path n x : ℝ))
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sum_visitCount,
    rangeSize, collisions] using h

theorem collisions_eq_pairs (path : ℕ → V) (n : ℕ) :
    collisions path n = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (if path i = path j then (1 : ℝ) else 0) := by
  have rows (i : ℕ) : (∑ j ∈ Finset.range n, if path i = path j then (1 : ℝ) else 0) =
      (visitCount path n (path i) : ℝ) := by
    unfold visitCount
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    simpa only [Nat.cast_one, eq_comm] using
      (Finset.sum_filter (s := Finset.range n) (fun j => path j = path i) (fun _ => (1 : ℝ))).symm
  simp only [rows]
  symm
  calc
    (∑ i ∈ Finset.range n, (visitCount path n (path i) : ℝ)) =
        ∑ x ∈ visited path n, ∑ i ∈ (Finset.range n).filter (fun i => path i = x),
          (visitCount path n (path i) : ℝ) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (s := Finset.range n) (t := visited path n)
        (g := path) (fun _ hi => Finset.mem_image_of_mem path hi) _
    _ = collisions path n := by
      unfold collisions
      refine Finset.sum_congr rfl fun x _ => ?_
      have h : (∑ i ∈ (Finset.range n).filter (fun i => path i = x), (visitCount path n (path i) : ℝ)) =
          ∑ _ ∈ (Finset.range n).filter (fun i => path i = x), (visitCount path n x : ℝ) := by
        exact Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
      rw [h, Finset.sum_const, nsmul_eq_mul, pow_two]
      rfl

end

section

variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableEq V] [DecidableEq V]

theorem eventProb_mono (μ : Measure Ω) [IsFiniteMeasure μ] {E F : Ω → Prop}
    (h : ∀ ω, E ω → F ω) : eventProb μ E ≤ eventProb μ F :=
  measureReal_mono h

theorem eventProb_cover (μ : Measure Ω) [IsFiniteMeasure μ] {E F G : Ω → Prop}
    (h : ∀ ω, E ω → F ω ∨ G ω) : eventProb μ E ≤ eventProb μ F + eventProb μ G := by
  have hsub : {ω | E ω} ⊆ {ω | F ω} ∪ {ω | G ω} := h
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

omit [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableEq V] in
theorem collision_term_indicator (path : Ω → ℕ → V) (i j : ℕ) :
    (fun ω => if path ω i = path ω j then (1 : ℝ) else 0) = {ω | path ω i = path ω j}.indicator 1 := by
  classical
  funext ω
  by_cases h : path ω i = path ω j <;> simp [indicator, h]

theorem collision_term_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → ℕ → V) (hm : ∀ n, Measurable (fun ω => path ω n)) (i j : ℕ) :
    Integrable (fun ω => if path ω i = path ω j then (1 : ℝ) else 0) μ := by
  rw [collision_term_indicator]
  exact (integrable_const (1 : ℝ)).indicator (measurableSet_eq_fun (hm i) (hm j))

theorem collisions_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → ℕ → V) (hm : ∀ n, Measurable (fun ω => path ω n)) (n : ℕ) :
    Integrable (fun ω => collisions (path ω) n) μ := by
  have hterm := collision_term_integrable μ path hm
  have hFun : (fun ω => collisions (path ω) n) = fun ω =>
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if path ω i = path ω j then (1 : ℝ) else 0 :=
    funext fun ω => collisions_eq_pairs (path ω) n
  rw [hFun]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j

theorem collisionExpectation_eq_pairs (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → ℕ → V) (hm : ∀ n, Measurable (fun ω => path ω n)) (n : ℕ) :
    collisionExpectation μ path n = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      eventProb μ (fun ω => path ω i = path ω j) := by
  unfold collisionExpectation
  simp_rw [collisions_eq_pairs]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    collision_term_integrable μ path hm i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => collision_term_integrable μ path hm i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [collision_term_indicator, integral_indicator_one (measurableSet_eq_fun (hm i) (hm j))]
  rfl

theorem small_range_prob (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → ℕ → V) (hm : ∀ n, Measurable (fun ω => path ω n)) {N : ℕ} (hN : 0 < N) (r : ℕ) :
    eventProb μ (fun ω => rangeSize (path ω) N ≤ r) ≤
      (r : ℝ) / (N : ℝ) ^ 2 * collisionExpectation μ path N := by
  have hn : 0 < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hN)
  let a := (r : ℝ) / (N : ℝ) ^ 2
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg r) hn.le
  let Q : Ω → ℝ := fun ω => a * collisions (path ω) N
  have hQ (ω : Ω) : 0 ≤ Q ω := mul_nonneg ha (collisions_nonneg (path ω) N)
  have hInt : Integrable Q μ := (collisions_integrable μ path hm N).const_mul a
  calc
    _ ≤ eventProb μ (fun ω => 1 ≤ Q ω) := by
      apply eventProb_mono μ
      intro ω h
      have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h : (rangeSize (path ω) N : ℝ) ≤ r)
        (collisions_nonneg (path ω) N)
      dsimp [Q, a]
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hn).2 (by simpa using (cauchy_range (path ω) N).trans hm)
    _ ≤ ∫ ω, Q ω ∂μ := by
      simpa only [one_mul, eventProb] using
        mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hQ) hInt 1
    _ = _ := integral_const_mul _ _

/-- Bounds comparing the probability of a stopped range to the probability of the stopping time. -/
theorem stopped_range_tail_prob (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → ℕ → V) (hm : ∀ n, Measurable (fun ω => path ω n))
    (T : Ω → ℕ) {N : ℕ} (hN : 0 < N) (r : ℕ) :
    eventProb μ (fun ω => N ≤ T ω) - (r : ℝ) / (N : ℝ) ^ 2 * collisionExpectation μ path N ≤
      eventProb μ (fun ω => r ≤ rangeSize (path ω) (T ω)) ∧
    eventProb μ (fun ω => r ≤ rangeSize (path ω) (T ω)) ≤ eventProb μ (fun ω => r ≤ T ω) := by
  refine ⟨?_, eventProb_mono μ fun ω h => h.trans (rangeSize_le_length (path ω) (T ω))⟩
  have cover (ω : Ω) (h : N ≤ T ω) :
      r ≤ rangeSize (path ω) (T ω) ∨ rangeSize (path ω) N ≤ r := by
    by_cases hr : r ≤ rangeSize (path ω) N
    · exact .inl (hr.trans (rangeSize_monotone (path ω) h))
    · exact .inr (le_of_lt (lt_of_not_ge hr))
  have hc := eventProb_cover μ cover
  linarith [small_range_prob μ path hm hN r]

/-- A stopped-range point mass is controlled by a return-time window and collisions. -/
theorem stopped_range_point_prob (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → ℕ → V) (hm : ∀ n, Measurable (fun ω => path ω n))
    (T : Ω → ℕ) {N : ℕ} (hN : 0 < N) (r : ℕ) :
    eventProb μ (fun ω => rangeSize (path ω) (T ω) = r) ≤
      eventProb μ (fun ω => r ≤ T ω ∧ T ω < N) +
        (r : ℝ) / (N : ℝ) ^ 2 * collisionExpectation μ path N := by
  have cover (ω : Ω) (h : rangeSize (path ω) (T ω) = r) :
      (r ≤ T ω ∧ T ω < N) ∨ rangeSize (path ω) N ≤ r := by
    by_cases hT : T ω < N
    · exact .inl ⟨h ▸ rangeSize_le_length (path ω) (T ω), hT⟩
    · exact .inr (h ▸ rangeSize_monotone (path ω) (le_of_not_gt hT))
  exact (eventProb_cover μ cover).trans (add_le_add (le_refl _) (small_range_prob μ path hm hN r))

end

section

variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableEq V] [DecidableEq V]

theorem time_window_eq_tail_sub (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → ℕ) (hm : Measurable T) {r N : ℕ} (hr : r ≤ N) :
    eventProb μ (fun ω => r ≤ T ω ∧ T ω < N) = timeTail μ T r - timeTail μ T N := by
  let A := {ω | r ≤ T ω}
  let B := {ω | N ≤ T ω}
  have hsub : B ⊆ A := fun _ h => hr.trans h
  have hmB : MeasurableSet B := hm measurableSet_Ici
  have hEq : {ω | r ≤ T ω ∧ T ω < N} = A \ B := by ext ω; simp [A, B]
  unfold eventProb timeTail
  rw [hEq, measureReal_sdiff hsub hmB]
  rfl

omit [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableEq V] [DecidableEq V] in
private theorem harmonic_kernel_row (C : ℝ) (hC : 0 ≤ C) {i N : ℕ} (hi : i < N) :
    (∑ j ∈ Finset.range N, C / (↑(i.dist j) + 1)) ≤
      2 * ∑ d ∈ Finset.range N, C / ((d : ℝ) + 1) := by
  let A := (Finset.range N).filter fun j => j ≤ i
  let B := (Finset.range N).filter fun j => ¬ j ≤ i
  let f := fun d : ℕ => C / ((d : ℝ) + 1)
  have hn (d : ℕ) : 0 ≤ f d := div_nonneg hC (by positivity)
  have hsplit : (∑ j ∈ Finset.range N, f (i.dist j)) =
      (∑ j ∈ A, f (i.dist j)) + ∑ j ∈ B, f (i.dist j) := by
    symm
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hA : (∑ j ∈ A, f (i.dist j)) ≤ ∑ d ∈ Finset.range N, f d := by
    have hsum : (∑ j ∈ A, f (i.dist j)) = ∑ d ∈ A.image (fun j => i - j), f d := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Nat.dist_eq_sub_of_le_right (Finset.mem_filter.mp hj).2]
      · intro a ha b hb he
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        change i - a = i - b at he
        omega
    rw [hsum]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => hn d)
    intro d hd
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) hi)
  have hB : (∑ j ∈ B, f (i.dist j)) ≤ ∑ d ∈ Finset.range N, f d := by
    have hsum : (∑ j ∈ B, f (i.dist j)) = ∑ d ∈ B.image (fun j => j - i), f d := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Nat.dist_eq_sub_of_le (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hj).2))]
      · intro a ha b hb he
        have ha' : i < a := lt_of_not_ge (Finset.mem_filter.mp ha).2
        have hb' : i < b := lt_of_not_ge (Finset.mem_filter.mp hb).2
        change a - i = b - i at he
        omega
    rw [hsum]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => hn d)
    intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    have hjN : j < N := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) hjN)
  change (∑ j ∈ Finset.range N, f (i.dist j)) ≤ 2 * ∑ d ∈ Finset.range N, f d
  rw [hsplit, two_mul]
  exact add_le_add hA hB

omit [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableEq V] [DecidableEq V] in
theorem harmonic_row_log (C : ℝ) (hC : 0 ≤ C) (N : ℕ) :
    (∑ d ∈ Finset.range N, C / ((d : ℝ) + 1)) ≤ C * (1 + Real.log N) := by
  have hsum : (∑ d ∈ Finset.range N, ((d : ℝ) + 1)⁻¹) = (harmonic N : ℝ) := by simp [harmonic]
  simp only [div_eq_mul_inv, ← Finset.mul_sum, hsum]
  exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) hC

/-- A reciprocal bound on lagged collision probabilities gives a logarithmic second moment. -/
theorem collisionExpectation_log_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → ℕ → V) (hm : ∀ n, Measurable (fun ω => path ω n))
    (C : ℝ) (hC : 0 ≤ C)
    (hp : ∀ i j, eventProb μ (fun ω => path ω i = path ω j) ≤ C / (↑(i.dist j) + 1)) (N : ℕ) :
    collisionExpectation μ path N ≤ 2 * C * (N : ℝ) * (1 + Real.log N) := by
  rw [collisionExpectation_eq_pairs μ path hm]
  calc
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, C / (↑(i.dist j) + 1) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hp i j
    _ ≤ ∑ _ ∈ Finset.range N, 2 * (C * (1 + Real.log N)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (harmonic_kernel_row C hC (Finset.mem_range.mp hi)).trans
        (mul_le_mul_of_nonneg_left (harmonic_row_log C hC N) (by norm_num))
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem collisionError_controls (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → ℕ → V) (hm : ∀ n, Measurable (fun ω => path ω n))
    (C : ℝ) (hC : 0 ≤ C)
    (hp : ∀ i j, eventProb μ (fun ω => path ω i = path ω j) ≤ C / (↑(i.dist j) + 1))
    (r : ℕ) {N : ℕ} (hN : 0 < N) :
    (r : ℝ) / (N : ℝ) ^ 2 * collisionExpectation μ path N ≤ collisionError C r N := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc
    _ ≤ (r : ℝ) / (N : ℝ) ^ 2 * (2 * C * (N : ℝ) * (1 + Real.log N)) :=
      mul_le_mul_of_nonneg_left (collisionExpectation_log_bound μ path hm C hC hp N)
        (div_nonneg (Nat.cast_nonneg r) (sq_nonneg _))
    _ = _ := by unfold collisionError; field_simp [hn.ne']

/-- Two tail bounds and one point-mass upper bound for an excursion range. -/
theorem stopped_range_log_bounds (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → ℕ → V) (hm : ∀ n, Measurable (fun ω => path ω n))
    (T : Ω → ℕ) (hT : Measurable T)
    (C : ℝ) (hC : 0 ≤ C)
    (hp : ∀ i j, eventProb μ (fun ω => path ω i = path ω j) ≤ C / (↑(i.dist j) + 1))
    {N : ℕ} (hN : 0 < N) (r : ℕ) (hr : r ≤ N) :
    timeTail μ T N - collisionError C r N ≤ eventProb μ (fun ω => r ≤ rangeSize (path ω) (T ω)) ∧
    eventProb μ (fun ω => r ≤ rangeSize (path ω) (T ω)) ≤ timeTail μ T r ∧
    eventProb μ (fun ω => rangeSize (path ω) (T ω) = r) ≤
      timeTail μ T r - timeTail μ T N + collisionError C r N := by
  obtain ⟨hLower, hUpper⟩ := stopped_range_tail_prob μ path hm T hN r
  have hError := collisionError_controls μ path hm C hC hp r hN
  have hPoint := stopped_range_point_prob μ path hm T hN r
  rw [time_window_eq_tail_sub μ T hT hr] at hPoint
  refine ⟨?_, hUpper, ?_⟩
  · exact (sub_le_sub_left hError _).trans hLower
  · exact hPoint.trans (add_le_add (le_refl _) hError)

end

section

variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableEq V] [DecidableEq V]

/-- Explicit logarithmic errors inherited from return-tail and collision estimates. -/
theorem stopped_range_quantitative (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → ℕ → V) (hm : ∀ n, Measurable (fun ω => path ω n))
    (T : Ω → ℕ) (hT : Measurable T)
    (C A E : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hp : ∀ i j, eventProb μ (fun ω => path ω i = path ω j) ≤ C / (↑(i.dist j) + 1))
    (r : ℕ) (hL : 1 ≤ Real.log r)
    (hApprox : ∀ n : ℕ, r ≤ n → |timeTail μ T n - A / Real.log n| ≤ E / (Real.log n) ^ 2) :
    let L := Real.log r
    |eventProb μ (fun ω => r ≤ rangeSize (path ω) (T ω)) - A / L| ≤
      A * (1 + 3 * Real.log L) / L ^ 2 + (E + 12 * C) / L ^ 2 ∧
    eventProb μ (fun ω => rangeSize (path ω) (T ω) = r) ≤
      A * (1 + 3 * Real.log L) / L ^ 2 + (2 * E + 12 * C) / L ^ 2 := by
  let L := Real.log r
  let k : ℕ := ⌈L ^ 3⌉₊
  let N := r * k
  let M := Real.log N
  have rpos : 0 < r := by
    by_contra! h
    have hz : r = 0 := Nat.le_zero.mp h
    norm_num [hz, Real.log_zero] at hL
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hkL : L ^ 3 ≤ (k : ℝ) := Nat.le_ceil _
  have hkp : (0 : ℝ) < k := (pow_pos hLp 3).trans_le hkL
  have hkn : 0 < k := Nat.cast_pos.mp hkp
  have hk₁ : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hkn
  have hN : 0 < N := Nat.mul_pos rpos hkn
  have hrN : r ≤ N := Nat.le_mul_of_pos_right r hkn
  have hkU : (k : ℝ) ≤ 2 * L ^ 3 := by
    have hklt := Nat.ceil_lt_add_one (pow_nonneg hLp.le 3)
    have hcube : 1 ≤ L ^ 3 := one_le_pow₀ hL
    change (k : ℝ) < L ^ 3 + 1 at hklt
    linarith
  have hM : M = L + Real.log k := by
    dsimp [M, N, L]
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr rpos.ne') hkp.ne']
  have hMon : L ≤ M := by
    rw [hM]
    exact le_add_of_nonneg_right (Real.log_nonneg hk₁)
  have hMp : 0 < M := hLp.trans_le hMon
  have hLogK : Real.log (k : ℝ) ≤ 1 + 3 * Real.log L := by
    have h := Real.log_le_log hkp hkU
    rw [Real.log_mul (by norm_num) (pow_ne_zero 3 hLp.ne'), Real.log_pow] at h
    push_cast at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hDiff : M - L ≤ 1 + 3 * Real.log L := by rw [hM]; linarith
  have hM5 : M ≤ 5 * L := by
    rw [hM]
    linarith [Real.log_le_sub_one_of_pos hLp]
  have hError : collisionError C r N ≤ 12 * C / L ^ 2 := by
    have hRp : (0 : ℝ) < r := Nat.cast_pos.mpr rpos
    calc
      collisionError C r N = 2 * C * (1 + M) / (k : ℝ) := by
        unfold collisionError
        change 2 * C * (r : ℝ) * (1 + M) / ((r * k : ℕ) : ℝ) = _
        rw [Nat.cast_mul]
        field_simp [hRp.ne', hkp.ne']
      _ ≤ 2 * C * (1 + M) / L ^ 3 :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hC) (by linarith))
          (pow_pos hLp 3) hkL
      _ ≤ 2 * C * (6 * L) / L ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (pow_nonneg hLp.le 3)
      _ = _ := by field_simp [hLp.ne']; ring
  have hErrApprox : E / M ^ 2 ≤ E / L ^ 2 :=
    div_le_div_of_nonneg_left hE (sq_pos_of_pos hLp) ((sq_le_sq₀ hLp.le hMp.le).2 hMon)
  have hGap : A / L - A / M ≤ A * (1 + 3 * Real.log L) / L ^ 2 := by
    calc
      _ = A * (M - L) / (L * M) := by field_simp [hLp.ne', hMp.ne']
      _ ≤ A * (M - L) / L ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg hA (sub_nonneg.mpr hMon)) (sq_pos_of_pos hLp)
          (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hMon hLp.le)
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDiff hA) (sq_nonneg L)
  obtain ⟨hLow, hHigh, hPoint⟩ := stopped_range_log_bounds μ path hm T hT C hC hp hN r hrN
  have hQr := abs_le.mp (hApprox r le_rfl)
  have hQN := abs_le.mp (hApprox N hrN)
  change -(E / L ^ 2) ≤ timeTail μ T r - A / L ∧ timeTail μ T r - A / L ≤ E / L ^ 2 at hQr
  change -(E / M ^ 2) ≤ timeTail μ T N - A / M ∧ timeTail μ T N - A / M ≤ E / M ^ 2 at hQN
  dsimp only
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [add_div]
    linarith [hQN.1]
  · rw [add_div]
    have hExtra : 0 ≤ A * (1 + 3 * Real.log L) / L ^ 2 := by
      apply div_nonneg (mul_nonneg hA _) (sq_nonneg L)
      linarith [Real.log_nonneg hL]
    have hSlack : 0 ≤ 12 * C / L ^ 2 := by positivity
    linarith [hQr.2]
  · rw [add_div, mul_div_assoc 2 E (L ^ 2)]
    linarith [hQr.2, hQN.1]

end

section

variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableEq V] [DecidableEq V]

/-- The stopped-range tail has the same leading logarithmic constant as the time tail. -/
theorem stopped_range_tail_limit (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → ℕ → V) (hm : ∀ n, Measurable (fun ω => path ω n))
    (T : Ω → ℕ) (hT : Measurable T)
    (C A E : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hp : ∀ i j, eventProb μ (fun ω => path ω i = path ω j) ≤ C / (↑(i.dist j) + 1))
    (hApprox : ∀ᶠ n : ℕ in atTop, |timeTail μ T n - A / Real.log n| ≤ E / (Real.log n) ^ 2) :
    Tendsto (fun r : ℕ => Real.log r * eventProb μ (fun ω => r ≤ rangeSize (path ω) (T ω)))
      atTop (𝓝 A) := by
  have hLog : Tendsto (fun r : ℕ => Real.log r) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun r : ℕ => (Real.log r)⁻¹) atTop (𝓝 0) := hLog.inv_tendsto_atTop
  have hLogRatio : Tendsto (fun r : ℕ => Real.log (Real.log r) / Real.log r) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa only [pow_one, one_mul, add_zero] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp hLog
  have hError : Tendsto (fun r : ℕ =>
      (A + E + 12 * C) * (Real.log r)⁻¹ + (3 * A) * (Real.log (Real.log r) / Real.log r))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hInv.const_mul (A + E + 12 * C)).add (hLogRatio.const_mul (3 * A))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hError
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp hApprox
  filter_upwards [hLog.eventually_ge_atTop (1 : ℝ), eventually_ge_atTop r₀] with r hL hr
  have hLp : 0 < Real.log (r : ℝ) := zero_lt_one.trans_le hL
  have h := (stopped_range_quantitative μ path hm T hT C A E hC hA hE hp r hL
    (fun n hn => hr₀ n (hr.trans hn))).1
  rw [Real.norm_eq_abs]
  calc
    _ = Real.log r * |eventProb μ (fun ω => r ≤ rangeSize (path ω) (T ω)) - A / Real.log r| := by
      rw [← abs_of_pos hLp, ← abs_mul]
      congr 1
      rw [abs_of_pos hLp]
      field_simp [hLp.ne']
    _ ≤ Real.log r * _ := mul_le_mul_of_nonneg_left h hLp.le
    _ = _ := by field_simp [hLp.ne']; ring

/-- Translating the point-mass bound to the count of sites other than the initial site. -/
theorem stopped_range_excluding_start_point (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → ℕ → V) (hm : ∀ n, Measurable (fun ω => path ω n))
    (T : Ω → ℕ) (hT : Measurable T) (hPositive : ∀ᵐ ω ∂μ, 0 < T ω)
    (C A E : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hp : ∀ i j, eventProb μ (fun ω => path ω i = path ω j) ≤ C / (↑(i.dist j) + 1))
    (r : ℕ) (hL : 1 ≤ Real.log (r + 1 : ℕ))
    (hApprox : ∀ n : ℕ, r + 1 ≤ n → |timeTail μ T n - A / Real.log n| ≤ E / (Real.log n) ^ 2) :
    let L := Real.log (r + 1 : ℕ)
    eventProb μ (fun ω => rangeSize (path ω) (T ω) - 1 = r) ≤
      A * (1 + 3 * Real.log L) / L ^ 2 + (2 * E + 12 * C) / L ^ 2 := by
  have hEq : eventProb μ (fun ω => rangeSize (path ω) (T ω) - 1 = r) =
      eventProb μ (fun ω => rangeSize (path ω) (T ω) = r + 1) := by
    apply measureReal_congr
    filter_upwards [hPositive] with ω hw
    have hmem : path ω 0 ∈ visited (path ω) (T ω) :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr hw)
    have hsize : 0 < rangeSize (path ω) (T ω) := Finset.card_pos.mpr ⟨path ω 0, hmem⟩
    change (rangeSize (path ω) (T ω) - 1 = r) = (rangeSize (path ω) (T ω) = r + 1)
    apply propext
    omega
  rw [hEq]
  exact (stopped_range_quantitative μ path hm T hT C A E hC hA hE hp (r + 1) hL hApprox).2

end

end

end ExcursionRange

theorem OMA.solution : type_of% @OMA.S_mo_499047.main := by
  intro Ω V _ _ _ _ μ _ path hm T hT C hC hp
  refine ⟨ExcursionRange.collisionExpectation_log_bound μ path hm C hC hp, ?_, ?_⟩
  · intro N hN r hr
    exact ExcursionRange.stopped_range_log_bounds μ path hm T hT C hC hp hN r hr
  · intro A E hA hE
    exact ⟨ExcursionRange.stopped_range_quantitative μ path hm T hT C A E hC hA hE hp,
      ExcursionRange.stopped_range_tail_limit μ path hm T hT C A E hC hA hE hp,
      fun hPositive => ExcursionRange.stopped_range_excluding_start_point μ path hm T hT hPositive
        C A E hC hA hE hp⟩
