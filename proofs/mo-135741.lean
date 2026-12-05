import OMAStatements.S_mo_135741
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace OMA.S_mo_135741

private theorem grid_le {T : ℝ≥0} {m : ℕ} {t : ℝ≥0} (ht : t ∈ timeGrid T m) : t ≤ T := by
  simp only [timeGrid, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at ht
  rcases ht with rfl | rfl | ⟨j, hj, rfl⟩
  · positivity
  · exact le_rfl
  · apply (div_le_iff₀ (by positivity)).2
    exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hj)).trans (Nat.floor_le (by positivity))

private theorem grid_subset_succ (T : ℝ≥0) (m : ℕ) : timeGrid T m ⊆ timeGrid T (m + 1) := by
  intro t ht
  simp only [timeGrid, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at ht ⊢
  rcases ht with rfl | rfl | ⟨j, hj, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · right; right
    refine ⟨j * 2, Nat.lt_succ_of_le (Nat.le_floor ?_), ?_⟩
    · have hj' : (j : ℝ≥0) ≤ T * (2 : ℝ≥0) ^ m :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hj)).trans (Nat.floor_le (by positivity))
      simpa only [Nat.cast_mul, Nat.cast_ofNat, pow_succ, ← mul_assoc] using
        mul_le_mul_of_nonneg_right hj' (by norm_num : 0 ≤ (2 : ℝ≥0))
    · rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ, mul_div_mul_right _ _ (by norm_num)]

private noncomputable def snap (T : ℝ≥0) (m : ℕ) (t : Iic T) : timeGrid T m :=
  if t.val = T then gridEnd T m
  else ⟨(⌊t.val * (2 : ℝ≥0) ^ m⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ m, by
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, ?_, rfl⟩))
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_right t.property (by positivity : 0 ≤ (2 : ℝ≥0) ^ m))))⟩

private theorem snap_start (T : ℝ≥0) (m : ℕ) : snap T m (timeStart T) = gridStart T m := by
  apply Subtype.ext
  change (snap T m (timeStart T)).val = 0
  by_cases h : T = 0
  · subst T
    simp [snap, timeStart, gridEnd]
  · simp [snap, timeStart, Ne.symm h]

private theorem snap_end (T : ℝ≥0) (m : ℕ) : snap T m (timeEnd T) = gridEnd T m := by
  simp [snap, timeEnd]

private theorem snap_le (T : ℝ≥0) (m : ℕ) (t : Iic T) : (snap T m t).val ≤ t.val := by
  by_cases h : t.val = T
  · simp [snap, gridEnd, h]
  · simp only [snap, h, if_false]
    exact (div_le_iff₀ (by positivity)).2 (Nat.floor_le (by positivity))

private theorem snap_mono (T : ℝ≥0) (m : ℕ) {s t : Iic T} (h : s.val ≤ t.val) :
    (snap T m s).val ≤ (snap T m t).val := by
  by_cases ht : t.val = T
  · simpa [snap, gridEnd, ht] using grid_le (snap T m s).property
  · have hs : s.val ≠ T := by
      intro hs
      apply ht (le_antisymm t.property _)
      simpa only [hs] using h
    simp only [snap, hs, ht, if_false]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2 : ℝ≥0) ^ m)))) (by positivity)

private theorem snap_tendsto (T : ℝ≥0) (t : Iic T) :
    Tendsto (fun m : ℕ ↦ (snap T m t).val) atTop (𝓝 t.val) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hpow : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) hpow
  by_cases ht : t.val = T
  · simp [snap, gridEnd, ht, inv_nonneg]
  · have hle := snap_le T m t
    have hu : t.val ≤ (snap T m t).val + ((2 : ℝ≥0) ^ m)⁻¹ := by
      simp only [snap, ht, if_false]
      rw [← one_div, ← add_div, le_div_iff₀ (by positivity)]
      have hlt := Nat.lt_succ_floor (t.val * (2 : ℝ≥0) ^ m)
      exact le_of_lt (by simpa only [Nat.cast_succ] using hlt)
    change dist ((snap T m t).val : ℝ) (t.val : ℝ) ≤ _
    have hu' : (t.val : ℝ) ≤ ((snap T m t).val : ℝ) + ((2 : ℝ) ^ m)⁻¹ := by
      exact_mod_cast hu
    have hle' : ((snap T m t).val : ℝ) ≤ (t.val : ℝ) := hle
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle')]
    linarith

private theorem eventually_path {α κ : Type*} {β : κ → Type*} {l : Filter κ}
    {R : α → α → Prop} {S : (k : κ) → β k → β k → Prop}
    {f : (k : κ) → α → β k}
    (hstep : ∀ p q, R p q → ∀ᶠ k in l, S k (f k p) (f k q))
    {p q : α} (hpq : Relation.ReflTransGen R p q) :
    ∀ᶠ k in l, Relation.ReflTransGen (S k) (f k p) (f k q) := by
  induction hpq with
  | refl => exact Filter.Eventually.of_forall fun _ ↦ .refl
  | tail _ h ih =>
    filter_upwards [ih, hstep _ _ h] with _ hpath hs
    exact hpath.tail hs

private theorem gridEvent_open {n : ℕ} (r : ℝ) (T : ℝ≥0) (a : Fin n)
    (targets : Set (Fin n)) (m : ℕ) : IsOpen (gridEvent r T a targets m) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hstep (p q : timeGrid T m × Fin n) (h : Step Subtype.val x r p q) :
      ∀ᶠ y in 𝓝 x, Step Subtype.val y r p q := by
    rcases h with ⟨hle, heq | hdist⟩
    · exact Filter.Eventually.of_forall fun _ ↦ ⟨hle, Or.inl heq⟩
    · have hct : Continuous (fun y : timeGrid T m → Fin n → Plane ↦
          dist (y q.1 p.2) (y q.1 q.2)) := by fun_prop
      filter_upwards [hct.continuousAt.eventually_lt tendsto_const_nhds hdist] with y hy
      exact ⟨hle, Or.inr hy⟩
  change ∀ᶠ y in 𝓝 x, ∀ b ∈ targets, Reaches Subtype.val y r
    (gridStart T m) (gridEnd T m) a b
  apply eventually_all.mpr
  intro b
  by_cases hb : b ∈ targets
  · exact (eventually_path (f := fun _ p ↦ p) hstep (hx b hb)).mono fun _ h _ ↦ h
  · exact Filter.Eventually.of_forall fun _ hb' ↦ (hb hb').elim

private theorem path_to_grid {n : ℕ} {T : ℝ≥0} {r : ℝ} {x : ℝ≥0 → Fin n → Plane}
    (hcont : Continuous x) {a b : Fin n}
    (hpath : Reaches Subtype.val (fun t : Iic T ↦ x t) r (timeStart T) (timeEnd T) a b) :
    ∀ᶠ m in atTop, Reaches Subtype.val (fun t : timeGrid T m ↦ x t) r
      (gridStart T m) (gridEnd T m) a b := by
  have hstep (p q : Iic T × Fin n) (h : Step Subtype.val (fun t : Iic T ↦ x t) r p q) :
      ∀ᶠ m in atTop, Step Subtype.val (fun t : timeGrid T m ↦ x t) r
        (snap T m p.1, p.2) (snap T m q.1, q.2) := by
    have hle m := snap_mono T m h.1
    rcases h.2 with heq | hdist
    · exact Filter.Eventually.of_forall fun m ↦ ⟨hle m, Or.inl heq⟩
    · have hct : Continuous (fun t ↦ dist (x t p.2) (x t q.2)) := by fun_prop
      have hlim := hct.continuousAt.tendsto.comp (snap_tendsto T q.1)
      filter_upwards [hlim.eventually_lt tendsto_const_nhds hdist] with m hm
      exact ⟨hle m, Or.inr hm⟩
  simpa only [Reaches, snap_start, snap_end] using
    eventually_path (f := fun m (p : Iic T × Fin n) ↦ (snap T m p.1, p.2)) hstep hpath

private theorem grid_refines {n : ℕ} {T : ℝ≥0} {k m : ℕ} {r : ℝ}
    {x : ℝ≥0 → Fin n → Plane} {a b : Fin n} (hsub : timeGrid T k ⊆ timeGrid T m)
    (h : Reaches Subtype.val (fun t : timeGrid T k ↦ x t) r (gridStart T k) (gridEnd T k) a b) :
    Reaches Subtype.val (fun t : timeGrid T m ↦ x t) r (gridStart T m) (gridEnd T m) a b :=
  Relation.ReflTransGen.lift
    (r := Step Subtype.val (fun t : timeGrid T k ↦ x t) r)
    (p := Step Subtype.val (fun t : timeGrid T m ↦ x t) r)
    (fun p : timeGrid T k × Fin n ↦ (⟨p.1.val, hsub p.1.property⟩, p.2))
    (fun _ _ hs ↦ hs) _ _ h

private theorem grid_to_path {n : ℕ} {T : ℝ≥0} {m : ℕ} {r : ℝ}
    {x : ℝ≥0 → Fin n → Plane} {a b : Fin n}
    (h : Reaches Subtype.val (fun t : timeGrid T m ↦ x t) r (gridStart T m) (gridEnd T m) a b) :
    Reaches Subtype.val (fun t : Iic T ↦ x t) r (timeStart T) (timeEnd T) a b :=
  Relation.ReflTransGen.lift
    (r := Step Subtype.val (fun t : timeGrid T m ↦ x t) r)
    (p := Step Subtype.val (fun t : Iic T ↦ x t) r)
    (fun p : timeGrid T m × Fin n ↦ (⟨p.1.val, grid_le p.1.property⟩, p.2))
    (fun _ _ hs ↦ hs) _ _ h

private theorem sampled_formula : SampledFormula := by
  intro Ω hΩ μ hμ n X r T a targets hMeas hCont
  let A (m : ℕ) : Set Ω := (fun ω (t : timeGrid T m) ↦ X t ω) ⁻¹' gridEvent r T a targets m
  have hMono : Monotone A := by
    apply monotone_nat_of_le_succ
    intro m ω hω
    change (fun t : timeGrid T (m + 1) ↦ X t ω) ∈ gridEvent r T a targets (m + 1)
    change (fun t : timeGrid T m ↦ X t ω) ∈ gridEvent r T a targets m at hω
    intro b hb
    exact grid_refines (x := fun t ↦ X t ω) (grid_subset_succ T m) (hω b hb)
  have hUnion : reachEvent X r T a targets =ᵐ[μ] (⋃ m, A m) := by
    filter_upwards [hCont] with ω hω
    apply propext
    change ω ∈ reachEvent X r T a targets ↔ ω ∈ ⋃ m, A m
    rw [mem_iUnion]
    constructor
    · intro hreach
      have hEach (b : Fin n) : ∀ᶠ m in atTop, b ∈ targets →
          Reaches Subtype.val (fun t : timeGrid T m ↦ X t ω) r (gridStart T m) (gridEnd T m) a b := by
        by_cases hb : b ∈ targets
        · exact (path_to_grid hω (hreach b hb)).mono fun _ h _ ↦ h
        · exact Filter.Eventually.of_forall fun _ hb' ↦ (hb hb').elim
      exact (eventually_all.mpr hEach).exists
    · rintro ⟨m, hm⟩
      change (fun t : timeGrid T m ↦ X t ω) ∈ gridEvent r T a targets m at hm
      intro b hb
      exact grid_to_path (x := fun t ↦ X t ω) (hm b hb)
  have hGridMeas (m : ℕ) : AEMeasurable (fun ω (t : timeGrid T m) ↦ X t ω) μ :=
    aemeasurable_pi_lambda _ fun t ↦ hMeas t.val
  refine ⟨?_, ?_⟩
  · apply NullMeasurableSet.congr _ hUnion.symm
    exact NullMeasurableSet.iUnion fun m ↦
      (hGridMeas m).nullMeasurableSet_preimage (gridEvent_open r T a targets m).measurableSet
  · rw [measure_congr hUnion, hMono.measure_iUnion]
    congr with m
    symm
    exact Measure.map_apply_of_aemeasurable (hGridMeas m)
      (gridEvent_open r T a targets m).measurableSet

private theorem positions_continuous {n : ℕ} (initial : Fin n → Plane)
    (speed : Fin n → ℝ≥0) : Continuous (positions initial speed) := by
  apply continuous_pi
  intro i
  have h : Continuous (fun w : Fin n × Fin 2 → ℝ ↦ fun k : Fin 2 ↦ w (i, k)) :=
    continuous_pi fun k ↦ continuous_apply (i, k)
  have hLp : Continuous (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) :=
    PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)
  have hspeed : Continuous (fun _ : Fin n × Fin 2 → ℝ ↦ (speed i : ℝ)) := continuous_const
  have hstart : Continuous (fun _ : Fin n × Fin 2 → ℝ ↦ initial i) := continuous_const
  exact hstart.add (hspeed.smul (hLp.comp h))

private theorem brownian_formula : BrownianFormula := by
  intro Ω hΩ μ hμ n initial speed W r T a targets hB
  have hpos := positions_continuous initial speed
  have hXmeas (t : ℝ≥0) : AEMeasurable (brownianPositions initial speed W t) μ :=
    hpos.measurable.comp_aemeasurable
      (aemeasurable_pi_lambda _ fun i ↦ (hB i).aemeasurable t)
  have hXcont : ∀ᵐ ω ∂μ, Continuous (fun t ↦ brownianPositions initial speed W t ω) := by
    filter_upwards [ae_all_iff.mpr (fun i ↦ (hB i).continuous_path)] with ω h
    exact hpos.comp (continuous_pi h)
  have hF := (sampled_formula μ n (brownianPositions initial speed W) r T a targets hXmeas hXcont).2
  have hSample (m : ℕ) (i : Fin n × Fin 2) :
      AEMeasurable (fun ω (t : timeGrid T m) ↦ W i t ω) μ :=
    aemeasurable_pi_lambda _ fun t ↦ (hB i).aemeasurable t.val
  have hJoint (m : ℕ) : AEMeasurable (fun ω i (t : timeGrid T m) ↦ W i t ω) μ :=
    aemeasurable_pi_lambda _ (hSample m)
  have hGen : μ (reachEvent (brownianPositions initial speed W) r T a targets) =
      ⨆ m : ℕ, (μ.map (fun ω i (t : timeGrid T m) ↦ W i t ω))
        (brownianGridEvent initial speed r T a targets m) := by
    rw [hF]
    congr with m
    have hopen := gridEvent_open r T a targets m
    have hpre : Continuous (fun (w : (Fin n × Fin 2) → timeGrid T m → ℝ) (t : timeGrid T m) ↦
        positions initial speed (fun i ↦ w i t)) := by
      apply continuous_pi
      intro t
      exact hpos.comp (continuous_pi fun i ↦ (continuous_apply t).comp (continuous_apply i))
    have hm : AEMeasurable (fun ω (t : timeGrid T m) ↦ brownianPositions initial speed W t ω) μ :=
      aemeasurable_pi_lambda _ fun t ↦ hXmeas t.val
    have hEvent : MeasurableSet (brownianGridEvent initial speed r T a targets m) :=
      (hopen.preimage hpre).measurableSet
    rw [sampledLaw, Measure.map_apply_of_aemeasurable hm hopen.measurableSet,
      Measure.map_apply_of_aemeasurable (hJoint m) hEvent]
    rfl
  refine ⟨hGen, fun hIndep ↦ ?_⟩
  rw [hGen]
  congr with m
  have hIndepGrid : iIndepFun (fun i ω (t : timeGrid T m) ↦ W i t ω) μ :=
    hIndep.comp (fun _ w (t : timeGrid T m) ↦ w t)
      (fun _ ↦ measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)
  have hProduct := hIndepGrid.map_fun_eq_pi_map (hSample m)
  rw [hProduct]
  congr 2
  funext i
  exact (hB i).sampled_law (timeGrid T m)

end OMA.S_mo_135741

theorem OMA.solution : type_of% @OMA.S_mo_135741.main :=
  ⟨OMA.S_mo_135741.sampled_formula, OMA.S_mo_135741.brownian_formula⟩
