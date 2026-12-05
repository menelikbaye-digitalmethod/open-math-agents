import OMAStatements.S_mo_236830

/-
Crux. For every topological Hausdorff space Y equipped with a measurable space in which
open sets are measurable, every continuous g : (ℕ → ℕ) → Y, every finite measure μ on Y,
and every t : ℝ≥0∞ with t < μ (Set.range g), there exists b : ℕ → ℕ such that
t < μ (⋂ n : ℕ, closure (g '' {w : ℕ → ℕ | ∀ i < n, w i ≤ b i})).
For every such g and b this intersection is exactly g '' {w | ∀ i, w i ≤ b i}.
-/

open MeasureTheory Set Function Filter PiNat
open scoped ENNReal NNReal Topology

namespace OMA.Mo236830

open OMA.S_mo_236830

private def takePrefix (w : ℕ → ℕ) (n : ℕ) : Fin n → ℕ := fun i => w i

private def path (next : ∀ n, (Fin n → ℕ) → ℕ) : ∀ n, Fin n → ℕ
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (path next n) (next n (path next n))

private def branch (next : ∀ n, (Fin n → ℕ) → ℕ) : ℕ → ℕ :=
  fun n => next n (path next n)

private theorem prefix_branch (next : ∀ n, (Fin n → ℕ) → ℕ) (n : ℕ) :
    takePrefix (branch next) n = path next n := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [takePrefix, path, branch]
    · simpa [takePrefix, path] using congrFun ih j

private def bounds {n : ℕ} (s : Fin n → ℕ) : Set (ℕ → ℕ) :=
  {w | ∀ i : Fin n, w i ≤ s i}

private theorem bounds_snoc {n : ℕ} (s : Fin n → ℕ) (k : ℕ) :
    bounds (Fin.snoc s k) = bounds s ∩ {w | w n ≤ k} := by
  ext w
  change (∀ i : Fin (n + 1), w i ≤ (Fin.snoc s k : Fin (n + 1) → ℕ) i) ↔
    (∀ i : Fin n, w i ≤ s i) ∧ w n ≤ k
  constructor
  · intro h
    exact ⟨fun i => by simpa using h i.castSucc, by simpa using h (Fin.last n)⟩
  · rintro ⟨h, hk⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hk
    · simpa using h j

private def box (b : ℕ → ℕ) : Set (ℕ → ℕ) := {w | ∀ i, w i ≤ b i}

private theorem box_compact (b : ℕ → ℕ) : IsCompact (box b) := by
  have heq : box b = Set.pi Set.univ (fun i => Set.Iic (b i)) := by
    ext w
    simp [box, Pi.le_def]
  rw [heq]
  exact isCompact_univ_pi fun i => (finite_le_nat (b i)).isCompact

private theorem bounds_antitone (b : ℕ → ℕ) :
    Antitone (fun n => bounds (takePrefix b n)) := by
  intro m n h w hw i
  exact hw ⟨i.val, i.isLt.trans_le h⟩

private theorem bounds_eventually_subset (b : ℕ → ℕ) {U : Set (ℕ → ℕ)}
    (hU : IsOpen U) (hbox : box b ⊆ U) :
    ∃ n, bounds (takePrefix b n) ⊆ U := by
  classical
  have hlocal (w : box b) : ∃ n, cylinder w.val n ⊆ U := by
    obtain ⟨V, ⟨v, n, rfl⟩, hw, hV⟩ :=
      (isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open
        (hbox w.property) hU
    exact ⟨n, (mem_cylinder_iff_eq.mp hw).symm ▸ hV⟩
  choose n hn using hlocal
  obtain ⟨I, hI⟩ := (box_compact b).elim_finite_subcover
    (fun w : box b => cylinder w.val (n w)) (fun w => isOpen_cylinder _ _ _)
    (fun w hw => mem_iUnion.mpr ⟨⟨w, hw⟩, self_mem_cylinder _ _⟩)
  refine ⟨I.sup n, fun w hw => ?_⟩
  let v : ℕ → ℕ := fun i => min (w i) (b i)
  have hv : v ∈ box b := fun i => min_le_right _ _
  obtain ⟨z, hzI, hvz⟩ := mem_iUnion₂.mp (hI hv)
  apply hn z
  apply mem_cylinder_iff.mpr
  intro i hi
  have hi' := hi.trans_le (Finset.le_sup (f := n) hzI)
  exact (min_eq_left (hw ⟨i, hi'⟩)).symm.trans (mem_cylinder_iff.mp hvz i hi)

private theorem closed_bounds_inter {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {g : (ℕ → ℕ) → Y} (hg : Continuous g) (b : ℕ → ℕ) :
    (⋂ n : ℕ, closure (g '' bounds (takePrefix b n))) = g '' box b := by
  apply Subset.antisymm
  · intro y hy
    by_contra hnot
    obtain ⟨U, V, hU, hV, hKU, hyV, hUV⟩ :=
      ((box_compact b).image hg).separation_of_notMem hnot
    obtain ⟨n, hn⟩ := bounds_eventually_subset b (hU.preimage hg)
      (fun w hw => hKU ⟨w, hw, rfl⟩)
    obtain ⟨z, hzV, hz⟩ := mem_closure_iff.mp (mem_iInter.mp hy n) V hV hyV
    obtain ⟨w, hw, rfl⟩ := hz
    exact Set.disjoint_left.mp hUV (hn hw) hzV
  · rintro y ⟨w, hw, rfl⟩
    exact mem_iInter.mpr fun n => subset_closure ⟨w, fun i => hw i, rfl⟩

private theorem exists_bound_step {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (g : (ℕ → ℕ) → Y) {n : ℕ} (s : Fin n → ℕ)
    {r : ℝ≥0∞} (hr : r < μ (g '' bounds s)) :
    ∃ k, r < μ (g '' bounds (Fin.snoc s k)) := by
  have heq : (⋃ k : ℕ, g '' bounds (Fin.snoc s k)) = g '' bounds s := by
    rw [← image_iUnion]
    congr 1
    ext w
    simp only [mem_iUnion, bounds_snoc, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨w n, h, le_rfl⟩⟩
  have hm : Monotone (fun k : ℕ => g '' bounds (Fin.snoc s k)) := by
    intro j k hjk
    change g '' bounds (Fin.snoc s j) ⊆ g '' bounds (Fin.snoc s k)
    rw [bounds_snoc, bounds_snoc]
    exact image_mono (fun _ h => ⟨h.1, h.2.trans hjk⟩)
  rwa [← heq, hm.measure_iUnion, lt_iSup_iff] at hr

private theorem analytic_mass_bound {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {g : (ℕ → ℕ) → Y} {t : ℝ≥0∞} (ht : t < μ (range g)) :
    ∃ b : ℕ → ℕ, t < μ (⋂ n : ℕ, closure (g '' bounds (takePrefix b n))) := by
  classical
  obtain ⟨r, htr, hr⟩ := exists_between ht
  let next (n : ℕ) (s : Fin n → ℕ) : ℕ :=
    if h : r < μ (g '' bounds s) then (exists_bound_step μ g s h).choose else 0
  have hpath (n : ℕ) : r < μ (g '' bounds (path next n)) := by
    induction n with
    | zero =>
      simpa [path, bounds, image_univ] using hr
    | succ n ih =>
      change r < μ (g '' bounds (Fin.snoc (path next n) (next n (path next n))))
      rw [show next n (path next n) = (exists_bound_step μ g _ ih).choose by simp [next, ih]]
      exact (exists_bound_step μ g _ ih).choose_spec
  refine ⟨branch next, htr.trans_le ?_⟩
  have ha : Antitone (fun n => closure (g '' bounds (takePrefix (branch next) n))) :=
    fun _ _ h => closure_mono (image_mono (bounds_antitone _ h))
  rw [ha.measure_iInter (fun n => isClosed_closure.measurableSet.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  refine le_iInf fun n => le_trans ?_ (measure_mono subset_closure)
  rw [prefix_branch]
  exact (hpath n).le

private def ratBound (q : ℚ) : ℝ≥0∞ := (Real.toNNReal (q : ℝ) : ℝ≥0∞)

private theorem exists_ratBound {a b : ℝ≥0∞} (h : a < b) :
    ∃ q : ℚ, a < ratBound q ∧ ratBound q < b := by
  obtain ⟨q, _, h₁, h₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
  exact ⟨q, h₁, h₂⟩

private theorem analytic_null {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {S : Set Y} (hS : AnalyticSet S)
    (μ : Measure Y) [IsFiniteMeasure μ] : NullMeasurableSet S μ := by
  classical
  rw [AnalyticSet] at hS
  rcases hS with rfl | ⟨g, hg, rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  have hK (q : ℚ) : ∃ K : Set Y, MeasurableSet K ∧ K ⊆ range g ∧
      (ratBound q < μ (range g) → ratBound q < μ K) := by
    by_cases hq : ratBound q < μ (range g)
    · obtain ⟨b, hb⟩ := analytic_mass_bound μ hq
      rw [closed_bounds_inter hg] at hb
      exact ⟨g '' box b, ((box_compact b).image hg).isClosed.measurableSet,
        image_subset_range _ _, fun _ => hb⟩
    · exact ⟨∅, MeasurableSet.empty, empty_subset _, fun h => (hq h).elim⟩
  choose K hKm hKs hKμ using hK
  let T := ⋃ q, K q
  have hTm : MeasurableSet T := MeasurableSet.iUnion hKm
  have hTs : T ⊆ range g := iUnion_subset hKs
  have hμ : μ (range g) ≤ μ T := by
    by_contra! h
    obtain ⟨q, hq₁, hq₂⟩ := exists_ratBound h
    exact (hq₁.trans (hKμ q hq₂)).not_ge (measure_mono (subset_iUnion K q))
  have heq := ae_eq_of_subset_of_measure_ge (hTs.trans (subset_toMeasurable μ _))
    (by rwa [measure_toMeasurable]) hTm.nullMeasurableSet (measure_ne_top μ _)
  refine ⟨T, hTm, ?_⟩
  filter_upwards [heq] with x hx
  exact propext ⟨fun h => hx.mpr (subset_toMeasurable μ _ h), fun h => hTs h⟩

private theorem analytic_inter {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {S T : Set Y} (hS : AnalyticSet S) (hT : AnalyticSet T) : AnalyticSet (S ∩ T) := by
  rw [inter_eq_iInter]
  exact AnalyticSet.iInter (Bool.forall_bool.mpr ⟨hT, hS⟩)

private theorem analytic_mimage {Y Z : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {S : Set Y} (hS : AnalyticSet S)
    {f : Y → Z} (hf : Measurable f) : AnalyticSet (f '' S) := by
  rw [AnalyticSet] at hS
  rcases hS with rfl | ⟨g, hg, rfl⟩
  · simpa using (analyticSet_empty (α := Z))
  rw [← range_comp, ← image_univ]
  exact MeasurableSet.univ.analyticSet_image (hf.comp hg.measurable)

private theorem analytic_iff_borelAnalytic {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] [t : TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y]
    {S : Set Y} : AnalyticSet S ↔ BorelAnalytic S := by
  let P := upgradeStandardBorel Y
  change @AnalyticSet Y t S ↔ @AnalyticSet Y P.toTopologicalSpace S
  constructor
  · intro h
    simpa only [image_id] using
      (@analytic_mimage Y Y t _ _ P.toTopologicalSpace _ P.toBorelSpace _ S h id measurable_id)
  · intro h
    simpa only [image_id] using
      (@analytic_mimage Y Y P.toTopologicalSpace _ P.toBorelSpace t _ _ _ S h id measurable_id)

private theorem analytic_trace {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {D : Set Y} (hD : AnalyticSet D)
    {S : Set D} (hS : MeasurableSet S) : AnalyticSet (Subtype.val '' S) := by
  obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  rw [image_preimage_eq_inter_range, Subtype.range_val, inter_comm]
  exact analytic_inter hD hT.analyticSet

private theorem trace_measurable {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {D : Set Y} {f : D → ℝ≥0∞}
    (hlo : ∀ q : ℚ, AnalyticSet {y : Y | ∃ hy : y ∈ D, f ⟨y, hy⟩ < ratBound q})
    (hhi : ∀ q : ℚ, AnalyticSet {y : Y | ∃ hy : y ∈ D, ratBound q < f ⟨y, hy⟩}) :
    Measurable f := by
  classical
  have sep (q : ℚ) : ∃ U : Set Y, MeasurableSet U ∧
      (∀ x : D, f x < ratBound q → x.val ∈ U) ∧
      (∀ x : D, x.val ∈ U → f x ≤ ratBound q) := by
    obtain ⟨U, hsub, hdis, hU⟩ := (hlo q).measurablySeparable (hhi q) (by
      apply Set.disjoint_left.mpr
      rintro y ⟨hy, h₁⟩ ⟨_, h₂⟩
      exact (h₁.trans h₂).false)
    refine ⟨U, hU, fun x h => hsub ⟨x.property, h⟩, fun x hx => le_of_not_gt ?_⟩
    intro h
    exact Set.disjoint_left.mp hdis ⟨x.property, h⟩ hx
  choose U hUm hUl hUr using sep
  apply measurable_of_Iio
  intro r
  have heq : f ⁻¹' Iio r = ⋃ q : {q : ℚ // ratBound q < r}, Subtype.val ⁻¹' U q := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, hq, hqr⟩ := exists_ratBound hx
      exact mem_iUnion.mpr ⟨⟨q, hqr⟩, hUl q x hq⟩
    · intro hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp hx
      exact (hUr q x hq).trans_lt q.property
  rw [heq]
  exact MeasurableSet.iUnion fun q => measurable_subtype_coe (hUm q)

private theorem analytic_eval {Z Y : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {D : Set Z} (hD : AnalyticSet D)
    (p : D → Measure Y) (hp : Measurable p) (hfin : ∀ z, IsFiniteMeasure (p z))
    {S : Set Y} (hS : AnalyticSet S) (t : ℝ≥0∞) :
    AnalyticSet {z : Z | ∃ hz : z ∈ D, t < p ⟨z, hz⟩ S} := by
  rw [AnalyticSet] at hS
  rcases hS with rfl | ⟨g, hg, rfl⟩
  · simpa using (analyticSet_empty (α := Z))
  let T (q : ℚ) (n : ℕ) (s : Fin n → ℕ) : Set Z :=
    Subtype.val '' {z : D | ratBound q < p z (closure (g '' bounds s))}
  let R (q : ℚ) : Set (Z × (ℕ → ℕ)) :=
    ⋂ n : ℕ, ⋃ s : Fin n → ℕ,
      Prod.fst ⁻¹' T q n s ∩ Prod.snd ⁻¹' {b | takePrefix b n = s}
  have hR (q : ℚ) : AnalyticSet (R q) := by
    apply AnalyticSet.iInter
    intro n
    apply AnalyticSet.iUnion
    intro s
    have hT : AnalyticSet (T q n s) := analytic_trace hD
      (measurableSet_lt measurable_const
        ((Measure.measurable_coe isClosed_closure.measurableSet).comp hp))
    have hpre : Measurable (fun b : ℕ → ℕ => takePrefix b n) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)
    have hs : AnalyticSet {b : ℕ → ℕ | takePrefix b n = s} :=
      (hpre (measurableSet_singleton s)).analyticSet
    exact analytic_inter (hT.preimage continuous_fst) (hs.preimage continuous_snd)
  have hclosed (z : D) (b : ℕ → ℕ) :
      p z (⋂ n, closure (g '' bounds (takePrefix b n))) =
        ⨅ n, p z (closure (g '' bounds (takePrefix b n))) := by
    letI := hfin z
    apply Antitone.measure_iInter (fun _ _ h => closure_mono (image_mono (bounds_antitone b h)))
      (fun _ => isClosed_closure.measurableSet.nullMeasurableSet)
    exact ⟨0, measure_ne_top _ _⟩
  have hmem (z : Z) (b : ℕ → ℕ) (q : ℚ) :
      (z, b) ∈ R q ↔ ∃ h : z ∈ D,
        ∀ n, ratBound q < p ⟨z, h⟩ (closure (g '' bounds (takePrefix b n))) := by
    have hT (n : ℕ) : z ∈ T q n (takePrefix b n) ↔
        ∃ h : z ∈ D, ratBound q < p ⟨z, h⟩ (closure (g '' bounds (takePrefix b n))) := by
      constructor
      · rintro ⟨⟨w, hw⟩, hpw, rfl⟩
        exact ⟨hw, hpw⟩
      · rintro ⟨hz, hq⟩
        exact ⟨⟨z, hz⟩, hq, rfl⟩
    have hh (n : ℕ) : (∃ s : Fin n → ℕ, z ∈ T q n s ∧ takePrefix b n = s) ↔
        z ∈ T q n (takePrefix b n) :=
      ⟨by rintro ⟨s, hs, rfl⟩; exact hs, fun h => ⟨_, h, rfl⟩⟩
    simp only [R, mem_iInter, mem_iUnion, mem_inter_iff, mem_preimage, mem_ofPred_eq,
      hh, hT]
    constructor
    · intro h
      obtain ⟨hz, _⟩ := h 0
      exact ⟨hz, fun n => (h n).choose_spec⟩
    · rintro ⟨hz, h⟩ n
      exact ⟨hz, h n⟩
  have heq : {z : Z | ∃ hz : z ∈ D, t < p ⟨z, hz⟩ (range g)} =
      ⋃ q : {q : ℚ // t < ratBound q}, Prod.fst '' R q := by
    ext z
    constructor
    · rintro ⟨hz, h⟩
      letI := hfin ⟨z, hz⟩
      obtain ⟨b, hb⟩ := analytic_mass_bound (p ⟨z, hz⟩) h
      obtain ⟨q, htq, hq⟩ := exists_ratBound hb
      rw [hclosed] at hq
      exact mem_iUnion.mpr ⟨⟨q, htq⟩, (z, b),
        (hmem z b q).mpr ⟨hz, fun n => hq.trans_le (iInf_le _ n)⟩, rfl⟩
    · intro h
      obtain ⟨q, ⟨⟨_, b⟩, hb, rfl⟩⟩ := mem_iUnion.mp h
      obtain ⟨hz, hn⟩ := (hmem _ _ _).mp hb
      refine ⟨hz, q.property.trans_le ?_⟩
      have hm : ratBound q ≤ p ⟨_, hz⟩ (⋂ n, closure (g '' bounds (takePrefix b n))) := by
        rw [hclosed]
        exact le_iInf fun n => (hn n).le
      rw [closed_bounds_inter hg] at hm
      exact hm.trans (measure_mono (image_subset_range _ _))
  rw [heq]
  exact AnalyticSet.iUnion fun q => (hR q).image_of_continuous continuous_fst

private noncomputable def firstIndex {Y : Type*} (S : ℕ → Set Y) (y : Y) : ℕ := by
  classical
  exact if h : ∃ n, y ∈ S n then (Nat.find h).succ else 0

private theorem firstIndex_spec {Y : Type*} (S : ℕ → Set Y) (y : Y)
    (h : ∃ n, y ∈ S n) : firstIndex S y = (@Nat.find _ (Classical.decPred _) h).succ := by
  classical
  simp [firstIndex, h]

private theorem measurable_firstIndex {Y : Type*} [MeasurableSpace Y]
    (S : ℕ → Set Y) (hS : ∀ n, MeasurableSet (S n)) : Measurable (firstIndex S) := by
  classical
  apply measurable_to_countable'
  intro k
  change MeasurableSet {y | firstIndex S y = k}
  cases k with
  | zero =>
    have heq : {y | firstIndex S y = 0} = (⋃ n, S n)ᶜ := by
      ext y
      simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion]
      by_cases h : ∃ n, y ∈ S n <;> simp [firstIndex, h]
    rw [heq]
    exact (MeasurableSet.iUnion hS).compl
  | succ k =>
    have heq : {y | firstIndex S y = k.succ} = S k \ ⋃ j : {j : ℕ // j < k}, S j := by
      ext y
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_iUnion, not_exists, Subtype.forall]
      by_cases h : ∃ n, y ∈ S n
      · simp [firstIndex, h, Nat.find_eq_iff]
      · have hn : y ∉ S k := fun hk => h ⟨k, hk⟩
        simp [firstIndex, h, hn]
    rw [heq]
    exact (hS k).diff (MeasurableSet.iUnion fun j => hS j)

private theorem measurable_countable_apply {Y I V : Type*} [MeasurableSpace Y]
    [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I] [MeasurableSpace V]
    {index : Y → I} (hi : Measurable index) {f : I → Y → V} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun y => f (index y) y) := by
  intro S hS
  have heq : (fun y => f (index y) y) ⁻¹' S =
      ⋃ i : I, (index ⁻¹' {i}) ∩ (f i ⁻¹' S) := by
    ext y
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun i => (hi (measurableSet_singleton i)).inter (hf i hS)

private theorem analytic_selector {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [PolishSpace X] [PolishSpace A] [MeasurableSpace X] [MeasurableSpace A]
    [BorelSpace X] [BorelSpace A] [Nonempty A] {D : Set (X × A)} (hD : AnalyticSet D) :
    ∃ f : X → A, UniversallyMeasurable f ∧ ∀ x ∈ Prod.fst '' D, (x, f x) ∈ D := by
  classical
  rw [AnalyticSet] at hD
  rcases hD with rfl | ⟨g, hg, rfl⟩
  · exact ⟨fun _ => Classical.choice inferInstance, fun _ _ => measurable_const.nullMeasurable,
      by simp⟩
  let P (n : ℕ) (s : Fin n → ℕ) : Set X :=
    (Prod.fst ∘ g) '' {w | takePrefix w n = s}
  have hP (n : ℕ) (s : Fin n → ℕ) : AnalyticSet (P n s) := by
    have hpre : Measurable (fun w : ℕ → ℕ => takePrefix w n) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)
    exact ((hpre (measurableSet_singleton s)).analyticSet).image_of_continuous
      (continuous_fst.comp hg)
  let next (x : X) (n : ℕ) (s : Fin n → ℕ) :=
    (firstIndex (fun k => P (n+1) (Fin.snoc s k)) x).pred
  have hstep (x : X) (n : ℕ) (s : Fin n → ℕ) (hx : x ∈ P n s) :
      x ∈ P (n+1) (Fin.snoc s (next x n s)) := by
    obtain ⟨w, hw, rfl⟩ := hx
    have hex : ∃ k, (Prod.fst ∘ g) w ∈ P (n+1) (Fin.snoc s k) := by
      refine ⟨w n, w, ?_, rfl⟩
      change takePrefix w (n+1) = Fin.snoc s (w n)
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [takePrefix]
      · simpa [takePrefix] using congrFun (show takePrefix w n = s from hw) j
    dsimp only [next]
    rw [firstIndex_spec _ _ hex, Nat.pred_succ]
    exact Nat.find_spec hex
  refine ⟨fun x => (g (branch (next x))).2, ?_, ?_⟩
  · intro μ hμ
    letI : IsProbabilityMeasure μ := hμ
    change Measurable[(inferInstance : MeasurableSpace (NullMeasurableSpace X μ))] (fun x => (g (branch (next x))).2)
    have hn (n : ℕ) (s : Fin n → ℕ) :
        Measurable[(inferInstance : MeasurableSpace (NullMeasurableSpace X μ))] (fun x => next x n s) :=
      (Measurable.of_discrete : Measurable Nat.pred).comp
      (measurable_firstIndex _ fun k => analytic_null (hP _ _) μ)
    have hpath (n : ℕ) :
        Measurable[(inferInstance : MeasurableSpace (NullMeasurableSpace X μ))] (fun x => path (next x) n) := by
      induction n with
      | zero => exact measurable_const
      | succ n ih =>
        change Measurable[(inferInstance : MeasurableSpace (NullMeasurableSpace X μ))]
          (fun x => (Fin.snoc (path (next x) n) (next x n (path (next x) n)) : Fin (n+1) → ℕ))
        apply measurable_countable_apply
          (f := fun s x => (Fin.snoc s (next x n s) : Fin (n+1) → ℕ)) ih
        intro s
        exact (Measurable.of_discrete :
          Measurable (fun k : ℕ => (Fin.snoc s k : Fin (n+1) → ℕ))).comp (hn n s)
    have hb : Measurable[(inferInstance : MeasurableSpace (NullMeasurableSpace X μ))] (fun x => branch (next x)) :=
      measurable_pi_iff.mpr fun n => measurable_countable_apply (hpath n) (hn n)
    exact (continuous_snd.comp hg).measurable.comp hb
  · intro x hx
    have hpath (n : ℕ) : x ∈ P n (path (next x) n) := by
      induction n with
      | zero =>
        obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hx
        exact ⟨w, Subsingleton.elim _ _, rfl⟩
      | succ n ih => exact hstep x n _ ih
    have hclosed : IsClosed {w | (g w).1 = x} :=
      isClosed_eq (continuous_fst.comp hg) continuous_const
    have hb : (g (branch (next x))).1 = x := by
      by_contra h
      obtain ⟨n, hn⟩ := exists_disjoint_cylinder hclosed h
      obtain ⟨w, hw, hxw⟩ := hpath n
      have he : takePrefix w n = takePrefix (branch (next x)) n :=
        hw.trans (prefix_branch _ _).symm
      exact Set.disjoint_left.mp hn hxw (mem_cylinder_iff.mpr fun i hi => congrFun he ⟨i, hi⟩)
    exact ⟨branch (next x), Prod.ext hb rfl⟩


private theorem kernel_measurable {X Z : Type*} [MeasurableSpace X]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {D : Set Z} (p : D → Measure X)
    (hp : ∀ B : Set X, MeasurableSet B → ∀ r : ℝ≥0,
      AnalyticSet {z : Z | ∃ hz : z ∈ D, p ⟨z, hz⟩ B < (r : ℝ≥0∞)})
    (hprob : ∀ z, IsProbabilityMeasure (p z)) : Measurable p := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  apply trace_measurable (fun q => hp B hB _)
  intro q
  by_cases hq : ratBound q ≤ 1
  · have hr : 1 - ratBound q ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
    have heq : {z : Z | ∃ hz : z ∈ D, ratBound q < p ⟨z, hz⟩ B} =
        {z : Z | ∃ hz : z ∈ D, p ⟨z, hz⟩ Bᶜ < (1 - ratBound q : ℝ≥0∞)} := by
      ext z
      apply exists_congr
      intro hz
      haveI := hprob ⟨z, hz⟩
      have hb : p ⟨z, hz⟩ B = 1 - p ⟨z, hz⟩ Bᶜ := by
        simpa only [compl_compl] using (prob_compl_eq_one_sub (μ := p ⟨z, hz⟩) hB.compl)
      rw [hb]
      rw [(ENNReal.cancel_of_ne (measure_ne_top (p ⟨z, hz⟩) Bᶜ)).lt_tsub_iff_left_of_le prob_le_one,
        (ENNReal.cancel_of_ne (a := ratBound q) ENNReal.coe_ne_top).lt_tsub_iff_right_of_le hq]
    rw [heq, ← ENNReal.coe_toNNReal hr]
    exact hp Bᶜ hB.compl _
  · have heq : {z : Z | ∃ hz : z ∈ D, ratBound q < p ⟨z, hz⟩ B} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz, ht⟩
      haveI := hprob ⟨z, hz⟩
      exact hq (ht.le.trans prob_le_one)
    rw [heq]
    exact analyticSet_empty

private theorem analytic_function_null {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {u : X → ℝ≥0∞}
    (hu : ∀ q : ℚ, AnalyticSet {x | u x < ratBound q})
    (μ : Measure X) [IsFiniteMeasure μ] : NullMeasurable u μ := by
  apply measurable_of_Iio
  intro r
  have heq : u ⁻¹' Iio r = ⋃ q : {q : ℚ // ratBound q < r}, {x | u x < ratBound q} := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, h₁, h₂⟩ := exists_ratBound hx
      exact mem_iUnion.mpr ⟨⟨q, h₂⟩, h₁⟩
    · intro hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp hx
      exact (show u x < ratBound q from hq).trans q.property
  change NullMeasurableSet (u ⁻¹' Iio r) μ
  rw [heq]
  exact MeasurableSet.iUnion fun q => analytic_null (hu q) μ

private noncomputable def intervalMeasure (n : ℕ) : Measure ℝ :=
  volume.restrict (Ioc 0 (n : ℝ))

private theorem interval_total (n : ℕ) : intervalMeasure n univ = n := by
  rw [intervalMeasure, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_natCast]

private instance (n : ℕ) : IsFiniteMeasure (intervalMeasure n) :=
  ⟨by rw [interval_total]; exact ENNReal.natCast_lt_top n⟩

private def underGraph {X : Type*} (u : X → ℝ≥0∞) : Set (X × ℝ) :=
  {w | u w.1 < ENNReal.ofReal w.2}

private theorem analytic_underGraph {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {u : X → ℝ≥0∞} (hu : ∀ q : ℚ, AnalyticSet {x | u x < ratBound q}) :
    AnalyticSet (underGraph u) := by
  have heq : underGraph u = ⋃ q : ℚ,
      Prod.fst ⁻¹' {x | u x < ratBound q} ∩ Prod.snd ⁻¹' {t : ℝ | ratBound q < ENNReal.ofReal t} := by
    ext w
    constructor
    · intro hw
      obtain ⟨q, h₁, h₂⟩ := exists_ratBound hw
      exact mem_iUnion.mpr ⟨q, h₁, h₂⟩
    · intro hw
      obtain ⟨q, h₁, h₂⟩ := mem_iUnion.mp hw
      exact (show u w.1 < ratBound q from h₁).trans h₂
  rw [heq]
  apply AnalyticSet.iUnion
  intro q
  exact analytic_inter ((hu q).preimage continuous_fst)
    ((measurableSet_lt measurable_const ENNReal.measurable_ofReal).analyticSet.preimage continuous_snd)

private theorem interval_section (v : ℝ≥0∞) (n : ℕ) :
    intervalMeasure n {t | ENNReal.ofReal t ≤ v} = min v (n : ℝ≥0∞) := by
  have htop : min v (n : ℝ≥0∞) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
  rw [intervalMeasure, Measure.restrict_apply (measurableSet_le ENNReal.measurable_ofReal measurable_const)]
  have heq : {t : ℝ | ENNReal.ofReal t ≤ v} ∩ Ioc 0 (n : ℝ) =
      Ioc 0 (min v (n : ℝ≥0∞)).toReal := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc]
    rw [← ENNReal.ofReal_le_iff_le_toReal htop, le_min_iff, ← ENNReal.ofReal_natCast n,
      ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg n)]
    tauto
  rw [heq, Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal htop]

private theorem product_total {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (n : ℕ) : (μ.prod (intervalMeasure n)) univ = n := by
  rw [← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, interval_total]

private theorem integral_truncation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u : X → ℝ≥0∞} (hu : NullMeasurable u μ) (n : ℕ) :
    @lintegral (NullMeasurableSpace X μ) _ μ.completion (fun x => min (u x) n) =
      (μ.prod (intervalMeasure n)) (underGraph u)ᶜ := by
  let h := hu.aemeasurable
  let v := h.mk u
  have hv : Measurable v := h.measurable_mk
  have hae : u =ᵐ[μ] v := h.ae_eq_mk
  have hm : (inferInstance : MeasurableSpace X) ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace X μ)) :=
    fun _ hs => hs.nullMeasurableSet
  have ht : μ.completion.trim hm = μ := by
    apply @Measure.ext X _
    intro S hS
    exact (trim_measurableSet_eq hm hS).trans rfl
  have hi : @lintegral (NullMeasurableSpace X μ) _ μ.completion (fun x => min (u x) n) =
      ∫⁻ x, min (v x) n ∂μ := by
    calc
      _ = @lintegral (NullMeasurableSpace X μ) _ μ.completion (fun x => min (v x) n) := by
        apply lintegral_congr_ae
        exact hae.fun_comp (fun r => min r (n : ℝ≥0∞))
      _ = _ := (lintegral_trim (μ := μ.completion) hm (hv.min measurable_const)).symm.trans
        (congrArg (fun m : Measure X => ∫⁻ x, min (v x) n ∂m) ht)
  let T : Set (X × ℝ) := {w | ENNReal.ofReal w.2 ≤ v w.1}
  have hT : MeasurableSet T :=
    measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd) (hv.comp measurable_fst)
  have heq : (underGraph u)ᶜ =ᵐ[μ.prod (intervalMeasure n)] T := by
    have hh := (Measure.quasiMeasurePreserving_fst (μ := μ)
      (ν := intervalMeasure n)).ae_eq_comp hae
    filter_upwards [hh] with w hw
    change u w.1 = v w.1 at hw
    apply propext
    change (¬ u w.1 < ENNReal.ofReal w.2) ↔ ENNReal.ofReal w.2 ≤ v w.1
    rw [hw, not_lt]
  calc
    _ = ∫⁻ x, min (v x) n ∂μ := hi
    _ = (μ.prod (intervalMeasure n)) T := by
      rw [Measure.prod_apply hT]
      exact lintegral_congr fun x => (interval_section (v x) n).symm
    _ = _ := (measure_congr heq).symm


private noncomputable def truncIntegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : X → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  @lintegral (NullMeasurableSpace X μ) _ μ.completion (fun x => min (u x) n)

private theorem analytic_truncIntegral {Z X : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {D : Set Z} (hD : AnalyticSet D)
    (p : D → Measure X) (hp : Measurable p) (hprob : ∀ z, IsProbabilityMeasure (p z))
    {u : X → ℝ≥0∞} (hu : ∀ q : ℚ, AnalyticSet {x | u x < ratBound q}) (n : ℕ)
    (r : ℝ≥0∞) : AnalyticSet {z : Z | ∃ hz : z ∈ D, truncIntegral (p ⟨z, hz⟩) u n < r} := by
  let P (z : D) := (p z).prod (intervalMeasure n)
  have hP : Measurable P := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp only [P, Measure.prod_apply hS]
    exact (Measure.measurable_lintegral (measurable_measure_prodMk_left hS)).comp hp
  have hfin (z : D) : IsFiniteMeasure (P z) := by
    have := hprob z
    dsimp only [P]
    infer_instance
  have hE := analytic_underGraph hu
  have htot (z : D) : P z univ = n := by
    have := hprob z
    exact product_total (p z) n
  have hval (z : D) : truncIntegral (p z) u n = (n : ℝ≥0∞) - P z (underGraph u) := by
    have := hprob z
    have := hfin z
    calc
      _ = P z (underGraph u)ᶜ := integral_truncation (p z) (analytic_function_null hu (p z)) n
      _ = _ := (measure_compl₀ (analytic_null hE (P z))
        (measure_ne_top (P z) (underGraph u))).trans (congrArg (· - P z (underGraph u)) (htot z))
  by_cases hr : r ≤ n
  · have heq : {z : Z | ∃ hz : z ∈ D, truncIntegral (p ⟨z, hz⟩) u n < r} =
        {z : Z | ∃ hz : z ∈ D, (n : ℝ≥0∞) - r < P ⟨z, hz⟩ (underGraph u)} := by
      ext z
      apply exists_congr
      intro hz
      let w : D := ⟨z, hz⟩
      have hle : P w (underGraph u) ≤ n := (measure_mono (subset_univ _)).trans_eq (htot w)
      have := hfin w
      exact (congrArg (· < r) (hval w)).to_iff.trans
        ((ENNReal.cancel_of_ne (measure_ne_top (P w) (underGraph u))).tsub_lt_iff_tsub_lt
          (ENNReal.cancel_of_ne (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hr)) hle hr)
    rw [heq]
    exact analytic_eval hD P hP hfin hE _
  · have heq : {z : Z | ∃ hz : z ∈ D, truncIntegral (p ⟨z, hz⟩) u n < r} = D := by
      ext z
      exact ⟨fun h => h.choose, fun hz => ⟨hz, (hval ⟨z, hz⟩).trans_lt
        (tsub_le_self.trans_lt (lt_of_not_ge hr))⟩⟩
    rw [heq]
    exact hD

private noncomputable def integralValue {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : X → ℝ≥0∞) : ℝ≥0∞ :=
  @lintegral (NullMeasurableSpace X μ) _ μ.completion u

private theorem integralValue_eq_iSup {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {u : X → ℝ≥0∞} (hu : NullMeasurable u μ) : integralValue μ u = ⨆ n, truncIntegral μ u n := by
  have hm (n : ℕ) : @Measurable (NullMeasurableSpace X μ) ℝ≥0∞ _ _
      (fun x => min (u x) n) := hu.measurable'.min measurable_const
  have hmon : Monotone (fun n : ℕ => fun x : NullMeasurableSpace X μ => min (u x) n) :=
    fun _ _ h x => min_le_min_left _ (Nat.cast_le.mpr h)
  have hf (x : NullMeasurableSpace X μ) : (⨆ n : ℕ, min (u x) (n : ℝ≥0∞)) = u x := by
    apply le_antisymm (iSup_le fun _ => min_le_left _ _)
    apply le_of_forall_lt
    intro r hr
    have hr' : r < ⨆ n : ℕ, (n : ℝ≥0∞) := by rw [ENNReal.iSup_natCast]; exact hr.trans_le le_top
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hr'
    exact (lt_min hr hn).trans_le (le_iSup (fun n : ℕ => min (u x) (n : ℝ≥0∞)) n)
  calc
    _ = @lintegral (NullMeasurableSpace X μ) _ μ.completion
        (fun x => ⨆ n : ℕ, min (u x) (n : ℝ≥0∞)) := lintegral_congr fun x => (hf x).symm
    _ = _ := lintegral_iSup hm hmon

private theorem analytic_integralValue {Z X : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {D : Set Z} (hD : AnalyticSet D)
    (p : D → Measure X) (hp : Measurable p) (hprob : ∀ z, IsProbabilityMeasure (p z))
    {u : X → ℝ≥0∞} (hu : ∀ q : ℚ, AnalyticSet {x | u x < ratBound q}) (r : ℝ≥0∞) :
    AnalyticSet {z : Z | ∃ hz : z ∈ D, integralValue (p ⟨z, hz⟩) u < r} := by
  have hi (z : D) : integralValue (p z) u = ⨆ n, truncIntegral (p z) u n := by
    have := hprob z
    exact integralValue_eq_iSup (p z) (analytic_function_null hu (p z))
  have heq : {z : Z | ∃ hz : z ∈ D, integralValue (p ⟨z, hz⟩) u < r} =
      ⋃ q : {q : ℚ // ratBound q < r}, ⋂ n : ℕ,
        {z : Z | ∃ hz : z ∈ D, truncIntegral (p ⟨z, hz⟩) u n < ratBound q} := by
    ext z
    constructor
    · rintro ⟨hz, h⟩
      obtain ⟨q, hq, hqr⟩ := exists_ratBound h
      rw [hi] at hq
      exact mem_iUnion.mpr ⟨⟨q, hqr⟩, mem_iInter.mpr fun n => ⟨hz, (le_iSup _ n).trans_lt hq⟩⟩
    · intro h
      obtain ⟨q, hq⟩ := mem_iUnion.mp h
      obtain ⟨hz, _⟩ := mem_iInter.mp hq 0
      refine ⟨hz, ?_⟩
      rw [hi]
      exact (iSup_le fun n => ((mem_iInter.mp hq n).choose_spec).le).trans_lt q.property
  rw [heq]
  exact AnalyticSet.iUnion fun q => AnalyticSet.iInter fun n =>
    analytic_truncIntegral hD p hp hprob hu n (ratBound q)

private theorem analytic_add {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    {D : Set Z} {a b : D → ℝ≥0∞}
    (ha : ∀ q : ℚ, AnalyticSet {z : Z | ∃ hz : z ∈ D, a ⟨z, hz⟩ < ratBound q})
    (hb : ∀ q : ℚ, AnalyticSet {z : Z | ∃ hz : z ∈ D, b ⟨z, hz⟩ < ratBound q})
    (r : ℝ≥0∞) : AnalyticSet {z : Z | ∃ hz : z ∈ D, a ⟨z, hz⟩ + b ⟨z, hz⟩ < r} := by
  have hsplit {x y : ℝ≥0∞} (h : x + y < r) :
      ∃ q s : ℚ, x < ratBound q ∧ y < ratBound s ∧ ratBound q + ratBound s < r := by
    have hy' : y ≤ x + y := by
      simpa only [zero_add] using add_le_add (show 0 ≤ x from zero_le) (le_refl y)
    have hy : y ≤ r := hy'.trans h.le
    have hyf : y ≠ ⊤ := ne_top_of_le_ne_top h.ne_top hy'
    have hc (w : ℝ≥0∞) : w < r - y ↔ w + y < r :=
      (ENNReal.cancel_of_ne hyf).lt_tsub_iff_right_of_le hy
    obtain ⟨q, hxq, hq⟩ := exists_ratBound ((hc x).mpr h)
    have hqr : ratBound q + y < r := (hc _).mp hq
    have hqle : ratBound q ≤ r :=
      (show ratBound q ≤ ratBound q + y by
        simpa only [add_zero] using add_le_add (le_refl (ratBound q))
          (show 0 ≤ y from zero_le)).trans hqr.le
    have hd (w : ℝ≥0∞) : w < r - ratBound q ↔ ratBound q + w < r :=
      (ENNReal.cancel_of_ne (a := ratBound q) ENNReal.coe_ne_top).lt_tsub_iff_left_of_le hqle
    obtain ⟨s, hys, hs⟩ := exists_ratBound ((hd y).mpr hqr)
    exact ⟨q, s, hxq, hys, (hd _).mp hs⟩
  have heq : {z : Z | ∃ hz : z ∈ D, a ⟨z, hz⟩ + b ⟨z, hz⟩ < r} =
      ⋃ qs : {qs : ℚ × ℚ // ratBound qs.1 + ratBound qs.2 < r},
        {z : Z | ∃ hz : z ∈ D, a ⟨z, hz⟩ < ratBound qs.val.1} ∩
        {z : Z | ∃ hz : z ∈ D, b ⟨z, hz⟩ < ratBound qs.val.2} := by
    ext z
    constructor
    · rintro ⟨hz, hh⟩
      obtain ⟨q, s, hq, hs, hqs⟩ := hsplit hh
      exact mem_iUnion.mpr ⟨⟨(q, s), hqs⟩, ⟨hz, hq⟩, ⟨hz, hs⟩⟩
    · intro hh
      obtain ⟨qs, ⟨hz, hq⟩, ⟨_, hs⟩⟩ := mem_iUnion.mp hh
      exact ⟨hz, (add_le_add hq.le hs.le).trans_lt qs.property⟩
  rw [heq]
  exact AnalyticSet.iUnion fun qs => analytic_inter (ha qs.val.1) (hb qs.val.2)

private theorem universallyMeasurable_subtype {X A : Type*} [MeasurableSpace X]
    [MeasurableSpace A] {f : X → A} (hf : UniversallyMeasurable f) (S : Set X) :
    UniversallyMeasurable (fun x : S => f x.val) := by
  intro μ hμ
  have : IsProbabilityMeasure μ := hμ
  let ν := μ.map (Subtype.val : S → X)
  have hν : IsProbabilityMeasure ν := μ.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
  exact (hf ν hν).comp_quasiMeasurePreserving
    ⟨measurable_subtype_coe, Measure.AbsolutelyContinuous.rfl⟩

private theorem epsilon_selector {X A : Type*} [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace A] [PolishSpace A] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace A] [BorelSpace A] {D : Set (X × A)} (hD : AnalyticSet D)
    (f : D → ℝ≥0∞)
    (hf : ∀ r : ℝ≥0∞, AnalyticSet {z : X × A | ∃ hz : z ∈ D, f ⟨z, hz⟩ < r})
    (e : ℝ≥0∞) (he : e ≠ 0) :
    ∃ φ : StateProjection D → A, UniversallyMeasurable φ ∧
      ∃ hφ : ∀ x : StateProjection D, φ x ∈ ActionSection D x.val,
        ∀ x : StateProjection D,
          f ⟨(x.val, φ x), hφ x⟩ ≤
            (⨅ a : ActionSection D x.val, f ⟨(x.val, a.val), a.property⟩) + e := by
  classical
  by_cases hA : Nonempty A
  swap
  · let h (x : StateProjection D) : False := hA ⟨x.property.choose⟩
    refine ⟨fun x => (h x).elim, ?_, fun x => (h x).elim, fun x => (h x).elim⟩
    intro μ _ B _
    have heq : (fun x : StateProjection D => (h x).elim : StateProjection D → A) ⁻¹' B = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x _ => h x
    rw [heq]
    exact MeasurableSet.empty.nullMeasurableSet
  let G (n : ℕ) : Set (X × A) := {z | ∃ hz : z ∈ D, f ⟨z, hz⟩ < (n : ℝ≥0∞) * e}
  let S (n : ℕ) : Set X := Prod.fst '' G n
  have hS (n : ℕ) : AnalyticSet (S n) := (hf _).image_of_continuous continuous_fst
  obtain ⟨fallback, hfm, hff⟩ := analytic_selector hD
  have hsel (n : ℕ) : ∃ g : X → A, UniversallyMeasurable g ∧
      ∀ x ∈ S n, (x, g x) ∈ G n := analytic_selector (hf _)
  choose g hgm hgg using hsel
  let F : ℕ → X → A
    | 0 => fallback
    | n+1 => g n
  have hF (k : ℕ) : UniversallyMeasurable (F k) := by
    cases k
    · exact hfm
    · exact hgm _
  let select (x : X) : A := F (firstIndex S x) x
  have hselm : UniversallyMeasurable select := by
    intro μ hμ
    have : IsProbabilityMeasure μ := hμ
    change @Measurable (NullMeasurableSpace X μ) A _ _ select
    exact measurable_countable_apply
      (@measurable_firstIndex (NullMeasurableSpace X μ) _ S fun n => analytic_null (hS n) μ)
      (fun k => (hF k μ hμ).measurable')
  have hproj (x : StateProjection D) : x.val ∈ Prod.fst '' D :=
    ⟨(x.val, x.property.choose), x.property.choose_spec, rfl⟩
  let val (x : StateProjection D) : ℝ≥0∞ :=
    ⨅ a : ActionSection D x.val, f ⟨(x.val, a.val), a.property⟩
  have hcut (x : StateProjection D) (n : ℕ) :
      x.val ∈ S n ↔ val x < (n : ℝ≥0∞) * e := by
    change x.val ∈ Prod.fst '' G n ↔ (⨅ a : ActionSection D x.val,
      f ⟨(x.val, a.val), a.property⟩) < _
    rw [iInf_lt_iff]
    constructor
    · rintro ⟨⟨y, a⟩, ⟨hd, hv⟩, hy⟩
      change y = x.val at hy
      subst y
      exact ⟨⟨a, hd⟩, hv⟩
    · rintro ⟨a, ha⟩
      exact ⟨(x.val, a.val), ⟨a.property, ha⟩, rfl⟩
  have hselect (x : StateProjection D) (hx : ∃ n, x.val ∈ S n) :
      select x.val = g (Nat.find hx) x.val := by
    change F (firstIndex S x.val) x.val = _
    rw [firstIndex_spec _ _ hx]
  have hfall (x : StateProjection D) (hx : ¬ ∃ n, x.val ∈ S n) :
      select x.val = fallback x.val := by
    simp [select, firstIndex, hx, F]
  have hfeasible (x : StateProjection D) : (x.val, select x.val) ∈ D := by
    by_cases hx : ∃ n, x.val ∈ S n
    · rw [hselect x hx]
      exact (hgg _ _ (Nat.find_spec hx)).choose
    · rw [hfall x hx]
      exact hff x.val (hproj x)
  refine ⟨fun x => select x.val, universallyMeasurable_subtype hselm _,
    hfeasible, ?_⟩
  intro x
  by_cases hx : ∃ n, x.val ∈ S n
  · have hgx : (x.val, select x.val) ∈ G (Nat.find hx) := by
      rw [hselect x hx]
      exact hgg _ _ (Nat.find_spec hx)
    have hlt : f ⟨(x.val, select x.val), hfeasible x⟩ < (Nat.find hx : ℝ≥0∞) * e :=
      hgx.choose_spec
    have hpos : Nat.find hx ≠ 0 := by
      intro hzero
      simp [hzero] at hlt
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hn : x.val ∉ S k := Nat.find_min hx (by omega)
    have hprev : (k : ℝ≥0∞) * e ≤ val x := le_of_not_gt fun h => hn ((hcut x k).mpr h)
    change f ⟨(x.val, select x.val), hfeasible x⟩ ≤ val x + e
    apply hlt.le.trans
    rw [hk, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add hprev le_rfl
  · have ht : val x = ⊤ := by
      by_contra hf
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt he hf
      exact hx ⟨n, (hcut x n).mpr hn⟩
    change f ⟨(x.val, select x.val), hfeasible x⟩ ≤ val x + e
    simp [ht]

end OMA.Mo236830

open OMA.S_mo_236830 OMA.Mo236830 in
theorem OMA.solution : type_of% @OMA.S_mo_236830.main := by
  classical
  intro X A _ _ _ _ D hD c hc p hp hprob u hu e he
  letI := upgradeStandardBorel X
  letI := upgradeStandardBorel A
  have hd : AnalyticSet D := analytic_iff_borelAnalytic.mpr hD
  have hplo (B : Set X) (hB : MeasurableSet B) (r : ℝ≥0) :
      AnalyticSet {z : X × A | ∃ hz : z ∈ D, p ⟨z, hz⟩ B < (r : ℝ≥0∞)} :=
    analytic_iff_borelAnalytic.mpr (hp B hB r)
  have hpm : Measurable p := kernel_measurable p hplo hprob
  have hul (q : ℚ) : AnalyticSet {x | u x < ratBound q} := by
    have hh : AnalyticSet {x : X | ∃ hx : x ∈ (univ : Set X), u x < ratBound q} :=
      analytic_iff_borelAnalytic.mpr (hu _)
    simpa only [mem_univ, exists_true_left] using hh
  have hcl (q : ℚ) : AnalyticSet {z : X × A | ∃ hz : z ∈ D, c ⟨z, hz⟩ < ratBound q} :=
    analytic_iff_borelAnalytic.mpr (hc _)
  have hobj (r : ℝ≥0∞) :
      AnalyticSet {z : X × A | ∃ hz : z ∈ D, objective c p u ⟨z, hz⟩ < r} :=
    analytic_add (b := fun z => integralValue (p z) u)
      hcl (fun q => analytic_integralValue hd p hpm hprob hul (ratBound q)) r
  exact epsilon_selector hd (objective c p u) hobj e (by exact_mod_cast he.ne')
