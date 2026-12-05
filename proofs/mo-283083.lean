import OMAStatements.S_mo_283083
import Mathlib

/-!
# mo-283083: absorption of a Markov jump process

Source: https://mathoverflow.net/questions/283083
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
Credit: the argument is the minimum-over-C argument from the second answer on the MathOverflow
question (a uniform positive chance p of absorption from C), adapted to continuous time.

Write G for the event of hitting zero and E for its complement.
Step 1: every state outside C hits C almost surely; using finite lists of deterministic times
(and then a dense countable set of times, using right continuity) and the Markov property at the
last time of the list, we get P_x(E) <= 1 - p for every x, where p is the minimum over C of P_y(G).
Step 2: with c = 1 - p < 1, the Markov property at the largest time of a finite list gives
P_x(E) <= c * P_x(no zero at the listed times); letting the list grow along a dense sequence of
times, P_x(E) <= c * P_x(E), hence P_x(E) = 0.
-/

namespace OMA.S_mo_283083

open MeasureTheory Set
open scoped NNReal ENNReal

section Aux

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

def QMarkov (μ : S → Measure (Path S)) : Prop :=
  ∀ (x : S) (t : ℝ≥0) (A B : Set (Path S)), MeasurableSet[Past t] A → MeasurableSet B →
    μ x (A ∩ shift t ⁻¹' B) = ∑' y : S, μ x (A ∩ {w | atTime t w = y}) * μ y B

def FinHit (T : Finset ℝ≥0) (D : Set S) : Set (Path S) :=
  {w | ∃ t ∈ T, atTime t w ∈ D}

theorem q_ms (D : Set S) : MeasurableSet D := by
  first
    | exact (Set.to_countable D).measurableSet
    | exact MeasurableSet.of_discrete

theorem q_measurable_atTime (t : ℝ≥0) : Measurable (atTime (S := S) t) := by
  show Measurable (fun w : Path S => w.1 t)
  first
    | exact Measurable.comp (measurable_pi_apply t) measurable_subtype_coe
    | exact measurable_pi_iff.1 measurable_subtype_coe t

theorem q_past_le (t : ℝ≥0) : Past (S := S) t ≤ (inferInstance : MeasurableSpace (Path S)) :=
  iSup_le fun s => (q_measurable_atTime (S := S) (s : ℝ≥0)).comap_le

theorem q_past_meas {t : ℝ≥0} {A : Set (Path S)} (h : MeasurableSet[Past (S := S) t] A) :
    MeasurableSet A :=
  q_past_le t A h

theorem q_past_coord {t s : ℝ≥0} (hs : s ≤ t) (D : Set S) :
    MeasurableSet[Past (S := S) t] {w : Path S | atTime s w ∈ D} := by
  have h1 : MeasurableSet[MeasurableSpace.comap (atTime (S := S) s) inferInstance]
      {w : Path S | atTime s w ∈ D} :=
    MeasurableSpace.measurableSet_comap.2 ⟨D, q_ms D, rfl⟩
  exact (le_iSup (fun r : Iic t => MeasurableSpace.comap (atTime (S := S) (r : ℝ≥0)) inferInstance)
    ⟨s, Set.mem_Iic.2 hs⟩) _ h1

theorem q_finHit_empty (D : Set S) : FinHit (∅ : Finset ℝ≥0) D = (∅ : Set (Path S)) := by
  refine Set.subset_empty_iff.1 ?_
  intro w hw
  obtain ⟨t, ht, _⟩ : ∃ t ∈ (∅ : Finset ℝ≥0), atTime t w ∈ D := hw
  simp at ht

theorem q_finHit_insert (a : ℝ≥0) (T : Finset ℝ≥0) (K : Set S) :
    FinHit (insert a T) K = FinHit T K ∪ {w : Path S | atTime a w ∈ K} := by
  ext w
  constructor
  · intro hw
    obtain ⟨t, ht, h⟩ : ∃ t ∈ insert a T, atTime t w ∈ K := hw
    rcases Finset.mem_insert.1 ht with h1 | h1
    · subst h1
      exact Or.inr h
    · exact Or.inl (show ∃ t ∈ T, atTime t w ∈ K from ⟨t, h1, h⟩)
  · intro hw
    rcases hw with hw | hw
    · obtain ⟨t, ht, h⟩ : ∃ t ∈ T, atTime t w ∈ K := hw
      show ∃ t ∈ insert a T, atTime t w ∈ K
      exact ⟨t, Finset.mem_insert_of_mem ht, h⟩
    · show ∃ t ∈ insert a T, atTime t w ∈ K
      exact ⟨a, Finset.mem_insert_self a T, hw⟩

theorem q_finHit_mono {T T' : Finset ℝ≥0} (h : T ⊆ T') (D : Set S) :
    FinHit T D ⊆ FinHit T' D := by
  intro w hw
  obtain ⟨t, ht, hd⟩ : ∃ t ∈ T, atTime t w ∈ D := hw
  show ∃ t ∈ T', atTime t w ∈ D
  exact ⟨t, h ht, hd⟩

theorem q_finHit_sub_hits (T : Finset ℝ≥0) (D : Set S) : FinHit T D ⊆ Hits D := by
  intro w hw
  obtain ⟨t, _, hd⟩ : ∃ t ∈ T, atTime t w ∈ D := hw
  show ∃ t : ℝ≥0, atTime t w ∈ D
  exact ⟨t, hd⟩

theorem q_meas_finHit {m : MeasurableSpace (Path S)} (D : Set S) (T : Finset ℝ≥0)
    (h : ∀ t ∈ T, MeasurableSet[m] {w : Path S | atTime t w ∈ D}) :
    MeasurableSet[m] (FinHit T D) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [q_finHit_empty]
    first
      | exact @MeasurableSet.empty _ m
      | exact m.measurableSet_empty
  | insert a T haT ih =>
    rw [q_finHit_insert]
    exact (ih fun t ht => h t (Finset.mem_insert_of_mem ht)).union
      (h a (Finset.mem_insert_self a T))

theorem q_meas_finHit_amb (D : Set S) (T : Finset ℝ≥0) : MeasurableSet (FinHit T D) :=
  q_meas_finHit (m := inferInstance) D T fun t _ => q_measurable_atTime t (q_ms D)

theorem q_compl_hits_shift (D : Set S) (t : ℝ≥0) : (Hits D)ᶜ ⊆ shift t ⁻¹' (Hits D)ᶜ := by
  intro w hw
  have hw' : w ∉ Hits D := hw
  show shift t w ∉ Hits D
  intro hmem
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, atTime s (shift t w) ∈ D := hmem
  have e : atTime s (shift t w) = atTime (t + s) w := rfl
  rw [e] at hs
  apply hw'
  show ∃ s : ℝ≥0, atTime s w ∈ D
  exact ⟨t + s, hs⟩

theorem q_markov_step {μ : S → Measure (Path S)} (hMk : QMarkov μ)
    {E : Set (Path S)} (hE : MeasurableSet E) {a : ℝ≥0} {A : Set (Path S)}
    (hA : MeasurableSet[Past (S := S) a] A) {K : Set S} {c : ℝ≥0∞}
    (hK : ∀ y ∈ K, μ y E ≤ c) (hAK : A ⊆ {w | atTime a w ∈ K}) (x : S) :
    μ x (A ∩ shift a ⁻¹' E) ≤ c * μ x A := by
  have hAm : MeasurableSet A := q_past_meas hA
  have hdisj : Pairwise (Function.onFun Disjoint fun y : S => A ∩ {w | atTime a w = y}) := by
    intro y y' hne
    show Disjoint (A ∩ {w | atTime a w = y}) (A ∩ {w | atTime a w = y'})
    refine Set.disjoint_left.2 ?_
    intro w h h'
    have e1 : atTime a w = y := h.2
    have e2 : atTime a w = y' := h'.2
    exact hne (e1.symm.trans e2)
  have hmeas : ∀ y : S, MeasurableSet (A ∩ {w | atTime a w = y}) := fun y =>
    hAm.inter (q_measurable_atTime a (measurableSet_singleton y))
  have h1 : μ x A = ∑' y : S, μ x (A ∩ {w | atTime a w = y}) := by
    have hU : A = ⋃ y : S, A ∩ {w | atTime a w = y} := by
      ext w
      constructor
      · intro hw
        exact mem_iUnion.2 ⟨atTime a w, hw, rfl⟩
      · intro hw
        obtain ⟨y, hy⟩ := mem_iUnion.1 hw
        exact hy.1
    calc μ x A = μ x (⋃ y : S, A ∩ {w | atTime a w = y}) := by rw [← hU]
      _ = ∑' y : S, μ x (A ∩ {w | atTime a w = y}) := measure_iUnion hdisj hmeas
  have hle : ∑' y : S, μ x (A ∩ {w | atTime a w = y}) * μ y E
      ≤ ∑' y : S, c * μ x (A ∩ {w | atTime a w = y}) := by
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : y ∈ K
    · rw [mul_comm]
      first
        | exact mul_le_mul_right' (hK y hy) _
        | exact mul_le_mul' (hK y hy) le_rfl
    · have hemp : A ∩ {w | atTime a w = y} = ∅ := by
        refine Set.subset_empty_iff.1 ?_
        intro w hw
        exfalso
        have h1 : atTime a w ∈ K := hAK hw.1
        have h2 : atTime a w = y := hw.2
        rw [h2] at h1
        exact hy h1
      rw [hemp, measure_empty, zero_mul]
      exact zero_le
  rw [hMk x a A E hA hE]
  calc ∑' y : S, μ x (A ∩ {w | atTime a w = y}) * μ y E
      ≤ ∑' y : S, c * μ x (A ∩ {w | atTime a w = y}) := hle
    _ = c * ∑' y : S, μ x (A ∩ {w | atTime a w = y}) := ENNReal.tsum_mul_left
    _ = c * μ x A := by rw [← h1]

theorem q_ft_bound {μ : S → Measure (Path S)} (hMk : QMarkov μ)
    {E : Set (Path S)} (hE : MeasurableSet E)
    (hEs : ∀ t : ℝ≥0, E ⊆ shift t ⁻¹' E) {K : Set S} {c : ℝ≥0∞}
    (hK : ∀ y ∈ K, μ y E ≤ c) (x : S) :
    ∀ T : Finset ℝ≥0, μ x (E ∩ FinHit T K) ≤ c * μ x (FinHit T K) := by
  intro T
  induction T using Finset.induction_on_max with
  | empty =>
    rw [q_finHit_empty]
    simp
  | insert a T hlt ih =>
    have hFm : MeasurableSet (FinHit T K) := q_meas_finHit_amb K T
    have hBm : MeasurableSet {w : Path S | atTime a w ∈ K} :=
      q_measurable_atTime a (q_ms K)
    have hAp : MeasurableSet[Past (S := S) a] ({w : Path S | atTime a w ∈ K} \ FinHit T K) :=
      (q_past_coord (le_refl a) K).diff
        (q_meas_finHit K T fun t ht => q_past_coord (hlt t ht).le K)
    have hAm : MeasurableSet ({w : Path S | atTime a w ∈ K} \ FinHit T K) := hBm.diff hFm
    have hstep := q_markov_step hMk hE hAp hK (fun w hw => hw.1) x
    have hunion : FinHit (insert a T) K
        = FinHit T K ∪ ({w : Path S | atTime a w ∈ K} \ FinHit T K) := by
      rw [q_finHit_insert, Set.union_diff_self]
    have hmeasU : μ x (FinHit (insert a T) K)
        = μ x (FinHit T K) + μ x ({w : Path S | atTime a w ∈ K} \ FinHit T K) := by
      rw [hunion]
      refine measure_union ?_ hAm
      first
        | exact disjoint_sdiff_self_right
        | exact Set.disjoint_sdiff_right
    have h1 : μ x (E ∩ FinHit (insert a T) K)
        ≤ μ x (E ∩ FinHit T K) + μ x (E ∩ ({w : Path S | atTime a w ∈ K} \ FinHit T K)) := by
      rw [hunion, Set.inter_union_distrib_left]
      exact measure_union_le _ _
    have h2 : μ x (E ∩ ({w : Path S | atTime a w ∈ K} \ FinHit T K))
        ≤ c * μ x ({w : Path S | atTime a w ∈ K} \ FinHit T K) := by
      refine le_trans (measure_mono ?_) hstep
      intro w hw
      exact ⟨hw.2, hEs a hw.1⟩
    calc μ x (E ∩ FinHit (insert a T) K)
        ≤ μ x (E ∩ FinHit T K)
          + μ x (E ∩ ({w : Path S | atTime a w ∈ K} \ FinHit T K)) := h1
      _ ≤ c * μ x (FinHit T K)
          + c * μ x ({w : Path S | atTime a w ∈ K} \ FinHit T K) := add_le_add ih h2
      _ = c * μ x (FinHit (insert a T) K) := by rw [hmeasU, mul_add]

theorem q_lim_bound {μ : S → Measure (Path S)} (hMk : QMarkov μ)
    {E : Set (Path S)} (hE : MeasurableSet E)
    (hEs : ∀ t : ℝ≥0, E ⊆ shift t ⁻¹' E) {K : Set S} {c : ℝ≥0∞}
    (hK : ∀ y ∈ K, μ y E ≤ c) {T : ℕ → Finset ℝ≥0} (hT : Monotone T) (x : S) :
    μ x (E ∩ ⋃ n, FinHit (T n) K) ≤ c * μ x (⋃ n, FinHit (T n) K) := by
  have hmono : Monotone fun n => FinHit (T n) K := fun n m h => q_finHit_mono (hT h) K
  have hmono' : Monotone fun n => E ∩ FinHit (T n) K :=
    fun n m h => Set.inter_subset_inter (Set.Subset.refl E) (q_finHit_mono (hT h) K)
  have e1 : μ x (⋃ n, E ∩ FinHit (T n) K) = ⨆ n, μ x (E ∩ FinHit (T n) K) :=
    hmono'.measure_iUnion
  have e2 : μ x (⋃ n, FinHit (T n) K) = ⨆ n, μ x (FinHit (T n) K) :=
    hmono.measure_iUnion
  rw [Set.inter_iUnion, e1, e2]
  refine iSup_le fun n => (q_ft_bound hMk hE hEs hK x (T n)).trans ?_
  exact mul_le_mul' le_rfl (le_iSup (fun n => μ x (FinHit (T n) K)) n)

end Aux

theorem q_exists_seq : ∃ T : ℕ → Finset ℝ≥0, Monotone T ∧
    ∀ t e : ℝ≥0, 0 < e → ∃ n, ∃ s ∈ T n, t ≤ s ∧ s < t + e := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ℚ
  refine ⟨fun n => (Finset.range n).image fun i => Real.toNNReal ((f i : ℚ) : ℝ), ?_, ?_⟩
  · intro n m h
    refine Finset.le_iff_subset.2 (Finset.image_subset_image ?_)
    intro j hj
    exact Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hj) h)
  · intro t e he
    have h0 : (t : ℝ) < t + e := by
      have : (0 : ℝ) < e := NNReal.coe_pos.2 he
      linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h0
    obtain ⟨i, rfl⟩ := hf q
    have hq0 : (0 : ℝ) ≤ ((f i : ℚ) : ℝ) := (NNReal.coe_nonneg t).trans hq1.le
    have hs : ((Real.toNNReal ((f i : ℚ) : ℝ) : ℝ≥0) : ℝ) = ((f i : ℚ) : ℝ) :=
      Real.coe_toNNReal _ hq0
    refine ⟨i + 1, Real.toNNReal ((f i : ℚ) : ℝ), ?_, ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_self i), rfl⟩
    · rw [← NNReal.coe_le_coe, hs]
      exact hq1.le
    · rw [← NNReal.coe_lt_coe, hs, NNReal.coe_add]
      exact hq2

section Aux2

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

theorem q_hits_eq (K : Set S) {T : ℕ → Finset ℝ≥0}
    (hT : ∀ t e : ℝ≥0, 0 < e → ∃ n, ∃ s ∈ T n, t ≤ s ∧ s < t + e) :
    Hits K = ⋃ n, FinHit (T n) K := by
  ext w
  constructor
  · intro h
    obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, atTime t w ∈ K := h
    obtain ⟨e, he, hw⟩ := w.2 t
    obtain ⟨n, s, hs, h1, h2⟩ := hT t e he
    have h4 : s - t < e := by
      first
        | exact (tsub_lt_iff_left h1).2 h2
        | (rw [← NNReal.coe_lt_coe, NNReal.coe_sub h1]
           have h5 := NNReal.coe_lt_coe.2 h2
           rw [NNReal.coe_add] at h5
           linarith)
    have h5 : w.1 (t + (s - t)) = w.1 t := hw (s - t) h4
    rw [add_tsub_cancel_of_le h1] at h5
    have h6 : atTime s w ∈ K := by
      have e1 : atTime s w = atTime t w := h5
      rw [e1]
      exact ht
    have h7 : ∃ t ∈ T n, atTime t w ∈ K := ⟨s, hs, h6⟩
    exact mem_iUnion.2 ⟨n, h7⟩
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.1 h
    obtain ⟨s, _, hs⟩ : ∃ s ∈ T n, atTime s w ∈ K := hn
    have h7 : ∃ t : ℝ≥0, atTime t w ∈ K := ⟨s, hs⟩
    exact h7

theorem q_meas_hits (D : Set S) : MeasurableSet (Hits D) := by
  obtain ⟨T, _, hT⟩ := q_exists_seq
  rw [q_hits_eq D hT]
  exact MeasurableSet.iUnion fun n => q_meas_finHit_amb D (T n)

theorem q_phase1 {μ : S → Measure (Path S)} (hMk : QMarkov μ)
    (hprob : ∀ y, IsProbabilityMeasure (μ y))
    (D K : Set S) {c : ℝ≥0∞} (hKc : ∀ y ∈ K, μ y (Hits D)ᶜ ≤ c)
    (hK : ∀ x, x ∉ K → μ x (Hits K) = 1) (x : S) : μ x (Hits D)ᶜ ≤ c := by
  by_cases hx : x ∈ K
  · exact hKc x hx
  · haveI := hprob x
    obtain ⟨T, hTm, hT⟩ := q_exists_seq
    have hEm : MeasurableSet (Hits D)ᶜ := (q_meas_hits D).compl
    have hEs : ∀ t : ℝ≥0, (Hits D)ᶜ ⊆ shift t ⁻¹' (Hits D)ᶜ :=
      fun t => q_compl_hits_shift D t
    have h1 := q_lim_bound hMk hEm hEs hKc hTm x
    rw [← q_hits_eq K hT] at h1
    have h2 : μ x (Hits K)ᶜ = 0 := (prob_compl_eq_zero_iff (q_meas_hits K)).2 (hK x hx)
    calc μ x (Hits D)ᶜ ≤ μ x (((Hits D)ᶜ ∩ Hits K) ∪ (Hits K)ᶜ) := by
          refine measure_mono fun w hw => ?_
          by_cases h : w ∈ Hits K
          · exact Or.inl ⟨hw, h⟩
          · exact Or.inr h
      _ ≤ μ x ((Hits D)ᶜ ∩ Hits K) + μ x (Hits K)ᶜ := measure_union_le _ _
      _ ≤ c * μ x (Hits K) + 0 := by
          rw [h2]
          exact add_le_add h1 le_rfl
      _ = c := by rw [hK x hx]; simp

theorem q_phase2 {μ : S → Measure (Path S)} (hMk : QMarkov μ)
    (hprob : ∀ y, IsProbabilityMeasure (μ y))
    (D : Set S) {c : ℝ≥0∞} (hc : c < 1)
    (hall : ∀ y, μ y (Hits D)ᶜ ≤ c) (x : S) : μ x (Hits D) = 1 := by
  haveI := hprob x
  obtain ⟨T, hTm, hT⟩ := q_exists_seq
  have hGm : MeasurableSet (Hits D) := q_meas_hits D
  have hEm : MeasurableSet (Hits D)ᶜ := hGm.compl
  have hbound : ∀ n, μ x (Hits D)ᶜ ≤ c * μ x (FinHit (T n) D)ᶜ := by
    intro n
    obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, ∀ t ∈ T n, t ≤ a :=
      ⟨(T n).sup id, fun t ht => Finset.le_sup (f := id) ht⟩
    have hAp : MeasurableSet[Past (S := S) a] (FinHit (T n) D)ᶜ :=
      (q_meas_finHit (m := Past (S := S) a) D (T n)
        fun t ht => q_past_coord (ha t ht) D).compl
    have hstep := q_markov_step hMk hEm hAp (K := Set.univ) (fun y _ => hall y)
      (fun w _ => mem_univ _) x
    refine le_trans (measure_mono ?_) hstep
    intro w hw
    have hw' : w ∉ Hits D := hw
    refine ⟨?_, q_compl_hits_shift D a hw⟩
    show w ∉ FinHit (T n) D
    intro hF
    exact hw' (q_finHit_sub_hits (T n) D hF)
  have hanti : Antitone fun n => (FinHit (T n) D)ᶜ :=
    fun n m h => Set.compl_subset_compl.2 (q_finHit_mono (hTm h) D)
  have hiInter : ⋂ n, (FinHit (T n) D)ᶜ = (Hits D)ᶜ := by
    rw [← Set.compl_iUnion, ← q_hits_eq D hT]
  have htend : Filter.Tendsto (fun n => μ x (FinHit (T n) D)ᶜ) Filter.atTop
      (nhds (μ x (Hits D)ᶜ)) := by
    have h := tendsto_measure_iInter_atTop (μ := μ x) (s := fun n => (FinHit (T n) D)ᶜ)
      (fun n => (q_meas_finHit_amb D (T n)).compl.nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    first
      | (rw [hiInter] at h; exact h)
      | (simp only [hiInter] at h; exact h)
      | exact hiInter ▸ h
  have hlim : Filter.Tendsto (fun n => c * μ x (FinHit (T n) D)ᶜ) Filter.atTop
      (nhds (c * μ x (Hits D)ᶜ)) :=
    ENNReal.Tendsto.const_mul htend (Or.inr (hc.trans ENNReal.one_lt_top).ne)
  have hself : μ x (Hits D)ᶜ ≤ c * μ x (Hits D)ᶜ := ge_of_tendsto' hlim hbound
  have hfin : μ x (Hits D)ᶜ ≠ ⊤ := measure_ne_top _ _
  have h0 : μ x (Hits D)ᶜ = 0 := by
    by_contra hne
    have hlt : c * μ x (Hits D)ᶜ < 1 * μ x (Hits D)ᶜ := by
      first
        | exact ENNReal.mul_lt_mul_left hne hfin hc
        | exact (ENNReal.mul_lt_mul_iff_left hne hfin).2 hc
        | (rw [mul_comm c, mul_comm 1]; exact ENNReal.mul_lt_mul_right hne hfin hc)
        | gcongr
    rw [one_mul] at hlt
    exact absurd hself (not_le.2 hlt)
  exact (prob_compl_eq_zero_iff hGm).1 h0

theorem q_main {μ : S → Measure (Path S)} (hMk : QMarkov μ)
    (hprob : ∀ y, IsProbabilityMeasure (μ y))
    (zero : S) (C : Finset S) (hzC : zero ∈ C)
    (hC : ∀ x, x ∉ C → μ x (Hits (↑C : Set S)) = 1)
    (hpos : ∀ x ∈ C, 0 < μ x (Hits ({zero} : Set S))) (x : S) :
    μ x (Hits ({zero} : Set S)) = 1 := by
  obtain ⟨y0, hy0, hmin⟩ := Finset.exists_min_image C
    (fun y => μ y (Hits ({zero} : Set S))) ⟨zero, hzC⟩
  have hp0 : 0 < μ y0 (Hits ({zero} : Set S)) := hpos y0 hy0
  have hGm : MeasurableSet (Hits ({zero} : Set S)) := q_meas_hits ({zero} : Set S)
  have hcomp : ∀ y, μ y (Hits ({zero} : Set S))ᶜ = 1 - μ y (Hits ({zero} : Set S)) := by
    intro y
    haveI := hprob y
    exact prob_compl_eq_one_sub hGm
  have hKc : ∀ y ∈ (↑C : Set S),
      μ y (Hits ({zero} : Set S))ᶜ ≤ 1 - μ y0 (Hits ({zero} : Set S)) := by
    intro y hy
    rw [hcomp y]
    exact tsub_le_tsub_left (hmin y (Finset.mem_coe.1 hy)) 1
  have hall : ∀ y, μ y (Hits ({zero} : Set S))ᶜ ≤ 1 - μ y0 (Hits ({zero} : Set S)) :=
    fun y => q_phase1 hMk hprob ({zero} : Set S) (↑C : Set S) hKc
      (fun x hx => hC x (fun h => hx (Finset.mem_coe.2 h))) y
  have hc : 1 - μ y0 (Hits ({zero} : Set S)) < 1 := by
    first
      | exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp0.ne'
      | exact (ENNReal.sub_lt_self_iff ENNReal.one_ne_top).2 ⟨one_pos, hp0⟩
  exact q_phase2 hMk hprob ({zero} : Set S) hc hall x

end Aux2

end OMA.S_mo_283083

theorem OMA.solution : type_of% @OMA.S_mo_283083.main := by
  intro S _ _ _ zero Q C hzC hJ hz hC hpos x
  obtain ⟨_, _, hMk⟩ := hJ
  have hprob : ∀ y, MeasureTheory.IsProbabilityMeasure
      (Q y : MeasureTheory.Measure (OMA.S_mo_283083.Path S)) := by
    first
      | exact fun y => inferInstance
      | exact fun y => (Q y).prop
  exact OMA.S_mo_283083.q_main
    (μ := fun y => (Q y : MeasureTheory.Measure (OMA.S_mo_283083.Path S))) hMk hprob zero C hzC
    hC hpos x
