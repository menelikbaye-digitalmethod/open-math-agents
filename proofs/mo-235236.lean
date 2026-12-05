import OMAStatements.S_mo_235236
/- References:
ABB, A strongly open set which is not measurable in the weak operator topology, 2016. https://mathoverflow.net/questions/235236
-/
open Set Filter Topology
open scoped BigOperators

namespace OMA235236

abbrev Point (ι : Type) := ι → OnePoint ℕ
abbrev Condition (ι : Type) := Finset ι × (ι → ℕ)

def cylinder {ι : Type} (p : Condition ι) : Set (Point ι) :=
  (p.1 : Set ι).pi fun i => {↑(p.2 i)}

def Extends {ι : Type} (p q : Condition ι) : Prop :=
  p.1 ⊆ q.1 ∧ ∀ i ∈ p.1, q.2 i = p.2 i

lemma extends_refl {ι : Type} (p : Condition ι) : Extends p p :=
  ⟨fun _ h => h, fun _ _ => rfl⟩

lemma extends_trans {ι : Type} {p q r : Condition ι}
    (hpq : Extends p q) (hqr : Extends q r) : Extends p r :=
  ⟨fun _ hi => hqr.1 (hpq.1 hi), fun i hi => (hqr.2 i (hpq.1 hi)).trans (hpq.2 i hi)⟩

lemma isOpen_nat_singleton (n : ℕ) : IsOpen ({↑n} : Set (OnePoint ℕ)) := by
  rw [← Set.image_singleton]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_discrete _)

lemma cylinder_open {ι : Type} (p : Condition ι) : IsOpen (cylinder p) :=
  isOpen_set_pi p.1.finite_toSet fun i _ => isOpen_nat_singleton (p.2 i)

lemma refine_open {ι : Type} (p : Condition ι) {U : Set (Point ι)} (hU : IsOpen U) :
    ∃ q, Extends p q ∧ (cylinder q ⊆ U ∨ Disjoint (cylinder q) U) := by
  classical
  by_cases hd : Disjoint (cylinder p) U
  · exact ⟨p, extends_refl p, Or.inr hd⟩
  have hdense : DenseRange (fun f : ι → ℕ => fun i => (↑(f i) : OnePoint ℕ)) :=
    show DenseRange (Pi.map (fun _ : ι => (OnePoint.some : ℕ → OnePoint ℕ))) from
      DenseRange.piMap (fun _ => OnePoint.denseRange_coe)
  obtain ⟨f, hf⟩ := hdense.exists_mem_open ((cylinder_open p).inter hU)
    (Set.not_disjoint_iff_nonempty_inter.mp hd)
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU _ hf.2
  refine ⟨(p.1 ∪ I, f), ⟨Finset.subset_union_left, ?_⟩, Or.inl ?_⟩
  · intro i hi
    exact OnePoint.coe_injective (hf.1 i hi)
  · intro x hx
    apply hsub
    intro i hi
    have heq : x i = (↑(f i) : OnePoint ℕ) := hx i (Finset.mem_union_right _ hi)
    rw [heq]
    exact (hu i hi).2

/- Agreement on countably many open tests suffices for membership in a given Borel set. -/
lemma borel_code {α : Type} [TopologicalSpace α] {s : Set α}
    (hs : @MeasurableSet α (borel α) s) :
    ∃ U : ℕ → Set α, (∀ n, IsOpen (U n)) ∧
      ∀ x y, (∀ n, x ∈ U n ↔ y ∈ U n) → (x ∈ s ↔ y ∈ s) := by
  classical
  change MeasurableSpace.GenerateMeasurable {s | IsOpen s} s at hs
  induction hs with
  | basic s hs => exact ⟨fun _ => s, fun _ => hs, fun _ _ h => h 0⟩
  | empty => exact ⟨fun _ => ∅, fun _ => isOpen_empty, fun _ _ _ => Iff.rfl⟩
  | compl s _ ih =>
    obtain ⟨U, hU, h⟩ := ih
    exact ⟨U, hU, fun x y hxy => not_congr (h x y hxy)⟩
  | iUnion s _ ih =>
    choose U hU h using ih
    refine ⟨fun n => U n.unpair.1 n.unpair.2, fun n => hU _ _, ?_⟩
    intro x y hxy
    simp only [mem_iUnion]
    exact exists_congr fun k => h k x y fun n => by simpa using hxy (Nat.pair k n)

lemma exists_two_points {ι : Type} {J : Set ι} (hJ : ¬ J.Countable)
    (U : ℕ → Set (Point ι)) (hU : ∀ n, IsOpen (U n)) :
    ∃ x y : Point ι, (∀ i, x i ≠ OnePoint.infty) ∧
      (∃ j ∈ J, y j = OnePoint.infty) ∧ (∀ n, x ∈ U n ↔ y ∈ U n) := by
  classical
  -- Each refinement decides one open test on the whole resulting cylinder.
  choose next hext hdecision using fun n p => refine_open p (hU n)
  let p : ℕ → Condition ι := Nat.rec (∅, fun _ => 0) next
  have hp : ∀ {n m}, n ≤ m → Extends (p n) (p m) := by
    intro n m h
    induction h with
    | refl => exact extends_refl _
    | step _ ih => exact extends_trans ih (hext _ _)
  let s : Set ι := ⋃ n, (p n).1
  have hs : s.Countable := countable_iUnion fun n => (p n).1.finite_toSet.countable
  obtain ⟨j, hj, hjs⟩ : ∃ j ∈ J, j ∉ s := by
    by_contra! h
    exact hJ (hs.mono h)
  have hex (i : ι) (hi : i ∈ s) : ∃ n, i ∈ (p n).1 := by simpa [s] using hi
  let x : Point ι := fun i =>
    if hi : i ∈ s then ↑((p (Classical.choose (hex i hi))).2 i) else ↑(0 : ℕ)
  -- No refinement constrains the chosen coordinate j.
  let y := Function.update x j OnePoint.infty
  have hx (n : ℕ) : x ∈ cylinder (p n) := by
    intro i hi
    have his : i ∈ s := mem_iUnion.mpr ⟨n, hi⟩
    let m := Classical.choose (hex i his)
    have him : i ∈ (p m).1 := Classical.choose_spec (hex i his)
    have hm := (hp (le_max_left m n)).2 i him
    have hn := (hp (le_max_right m n)).2 i hi
    apply mem_singleton_iff.mpr
    simp only [x, dif_pos his]
    exact congrArg (fun n : ℕ => (n : OnePoint ℕ)) (hm.symm.trans hn)
  have hy (n : ℕ) : y ∈ cylinder (p n) := by
    intro i hi
    have hij : i ≠ j := fun h => hjs (mem_iUnion.mpr ⟨n, h ▸ hi⟩)
    simpa only [y, Function.update_of_ne hij] using hx n i hi
  refine ⟨x, y, ?_, ⟨j, hj, Function.update_self ..⟩, ?_⟩
  · intro i
    dsimp [x]
    split <;> exact OnePoint.coe_ne_infty _
  · intro n
    rcases hdecision n (p n) with h | h
    · exact iff_of_true (h (hx (n+1))) (h (hy (n+1)))
    · exact iff_of_false (fun hxn => Set.disjoint_left.mp h (hx (n+1)) hxn)
        (fun hyn => Set.disjoint_left.mp h (hy (n+1)) hyn)

lemma not_borel_basis_drop {ι : Type} {J : Set ι} (hJ : ¬ J.Countable) :
    ¬ @MeasurableSet (Point ι) (borel (Point ι))
      {x | ∃ j ∈ J, x j = OnePoint.infty} := by
  intro h
  obtain ⟨U, hU, h⟩ := borel_code h
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_two_points hJ U hU
  obtain ⟨j, hj, hjeq⟩ := (h x y hxy).mpr hy
  exact hx j hjeq

noncomputable abbrev L2 (ι : Type) := lp (fun _ : ι => ℂ) 2

lemma index_equiv (ι : Type) [Infinite ι] : Nonempty (ι ≃ ι × ℕ) := by
  apply Cardinal.eq.mp
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
  exact (Cardinal.mul_eq_left (Cardinal.aleph0_le_mk ι) (Cardinal.aleph0_le_mk ι)
    Cardinal.aleph0_ne_zero).symm

/- The output coordinate labeled (i, n) receives the input coefficient at i
   exactly when the parameter at i equals n. -/
noncomputable def columnValues {ι : Type} (d : ι ≃ ι × ℕ) (s : Point ι) (x : L2 ι) :
    ι → ℂ := by
  classical
  exact fun k => if s (d k).1 = ↑(d k).2 then x (d k).1 else 0

lemma sum_columnValues_le {ι : Type} (d : ι ≃ ι × ℕ) (s : Point ι) (x : L2 ι)
    (F : Finset ι) : ∑ k ∈ F, ‖columnValues d s x k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  let active (k : ι) : Prop := s (d k).1 = ↑(d k).2
  let I := F.filter active
  let src (k : ι) := (d k).1
  have hinj : Set.InjOn src (I : Set ι) := by
    intro a ha b hb hab
    have ha' : s (d a).1 = ↑(d a).2 := (Finset.mem_filter.mp ha).2
    have hb' : s (d b).1 = ↑(d b).2 := (Finset.mem_filter.mp hb).2
    change (d a).1 = (d b).1 at hab
    apply d.injective
    exact Prod.ext hab (OnePoint.coe_injective (ha'.symm.trans (hab ▸ hb')))
  have hsum : HasSum (fun i : ι => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) x
  calc
    _ = ∑ k ∈ I, ‖x (src k)‖ ^ 2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : s (d k).1 = ↑(d k).2 <;> simp [columnValues, src, h]
    _ = ∑ i ∈ I.image src, ‖x i‖ ^ 2 := (Finset.sum_image (f := fun i => ‖x i‖ ^ 2) hinj).symm
    _ ≤ ‖x‖ ^ 2 := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)

noncomputable def columnLP {ι : Type} (d : ι ≃ ι × ℕ) (s : Point ι) (x : L2 ι) : L2 ι :=
  ⟨columnValues d s x, memℓp_gen (by
    simpa using summable_of_sum_le
      (f := fun k => ‖columnValues d s x k‖ ^ 2) (fun k => sq_nonneg _)
      (sum_columnValues_le d s x))⟩

lemma norm_columnLP_le {ι : Type} (d : ι ≃ ι × ℕ) (s : Point ι) (x : L2 ι) :
    ‖columnLP d s x‖ ≤ ‖x‖ := by
  apply lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ENNReal).toReal) (norm_nonneg x)
  intro F
  simpa [columnLP] using sum_columnValues_le d s x F

noncomputable def columnOperator {ι : Type} (d : ι ≃ ι × ℕ) (s : Point ι) :
    L2 ι →L[ℂ] L2 ι :=
  LinearMap.mkContinuous
    { toFun := columnLP d s
      map_add' := fun x y => by
        apply lp.ext
        funext k
        change columnValues d s (x + y) k = ((columnLP d s x + columnLP d s y : L2 ι) : ι → ℂ) k
        rw [lp.coeFn_add]
        change columnValues d s (x + y) k = columnValues d s x k + columnValues d s y k
        by_cases h : s (d k).1 = ↑(d k).2 <;> simp [columnValues, h]
      map_smul' := fun a x => by
        apply lp.ext
        funext k
        change columnValues d s (a • x) k = ((a • columnLP d s x : L2 ι) : ι → ℂ) k
        rw [lp.coeFn_smul]
        change columnValues d s (a • x) k = a • columnValues d s x k
        by_cases h : s (d k).1 = ↑(d k).2 <;> simp [columnValues, h, lp.coeFn_smul] }
    1 (fun x => by
      change ‖columnLP d s x‖ ≤ 1 * ‖x‖
      simpa only [one_mul] using norm_columnLP_le d s x)

lemma columnOperator_single_infty {ι : Type} [DecidableEq ι] (d : ι ≃ ι × ℕ) (s : Point ι) (j : ι)
    (hj : s j = OnePoint.infty) : columnOperator d s (lp.single 2 j 1) = 0 := by
  classical
  apply lp.ext
  funext k
  change columnValues d s (lp.single 2 j 1) k = 0
  by_cases hk : (d k).1 = j
  · simp [columnValues, hk, hj, Ne.symm (OnePoint.coe_ne_infty (d k).2)]
  · simp [columnValues, lp.single_apply, hk]

lemma columnOperator_single_coe {ι : Type} [DecidableEq ι] (d : ι ≃ ι × ℕ) (s : Point ι) (j : ι) (n : ℕ)
    (hj : s j = ↑n) : columnOperator d s (lp.single 2 j 1) = lp.single 2 (d.symm (j, n)) 1 := by
  classical
  apply lp.ext
  funext k
  change columnValues d s (lp.single 2 j 1) k = _
  have hkey : k = d.symm (j, n) ↔ (d k).1 = j ∧ (d k).2 = n := by
    rw [← d.apply_eq_iff_eq, d.apply_symm_apply, Prod.ext_iff]
  by_cases hk : (d k).1 = j
  · simp [columnValues, lp.single_apply, Pi.single_apply, hk, hj, hkey,
      eq_comm (a := (d k).2) (b := n)]
  · simp [columnValues, lp.single_apply, hk, hkey]

open OMA.S_mo_235236

section

variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : HilbertBasis ι ℂ H) (d : ι ≃ ι × ℕ)

noncomputable def operatorsOf (s : Point ι) : Operators H :=
  e.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((columnOperator d s).comp e.repr.toLinearIsometry.toContinuousLinearMap)

lemma repr_operatorsOf (s : Point ι) (x : H) :
    e.repr (operatorsOf e d s x) = columnOperator d s (e.repr x) := by
  change e.repr (e.repr.symm _) = _
  exact e.repr.apply_symm_apply _

lemma norm_operatorsOf_le (s : Point ι) (x : H) : ‖operatorsOf e d s x‖ ≤ ‖x‖ := by
  rw [← e.repr.norm_map (operatorsOf e d s x), repr_operatorsOf, ← e.repr.norm_map x]
  exact norm_columnLP_le d s (e.repr x)

lemma norm_operatorsOf_basis_lt (s : Point ι) (j : ι) :
    ‖operatorsOf e d s (e j)‖ < 1 ↔ s j = OnePoint.infty := by
  classical
  rw [← e.repr.norm_map (operatorsOf e d s (e j)), repr_operatorsOf, e.repr_self]
  induction h : s j using OnePoint.rec with
  | infty =>
    rw [columnOperator_single_infty d s j h, norm_zero]
    simp
  | coe n =>
    rw [columnOperator_single_coe d s j n h, lp.norm_single (by norm_num)]
    simp [OnePoint.coe_ne_infty]

lemma continuous_basis_test (x : H) (k : ι) :
    Continuous (fun s : Point ι => inner ℂ (operatorsOf e d s x) (e k)) := by
  have hclopen : IsClopen ({↑(d k).2} : Set (OnePoint ℕ)) :=
    ⟨isClosed_singleton, isOpen_nat_singleton _⟩
  have hcont : Continuous (fun s : Point ι => columnValues d s (e.repr x) k) := by
    have hf : Continuous (fun (s : Point ι) => s (d k).1) := continuous_apply (d k).1
    convert (hclopen.preimage hf).continuous_indicator
      (f := fun _ => e.repr x (d k).1) continuous_const using 1
    funext s
    classical
    rw [Set.indicator_apply]
    rfl
  convert Complex.continuous_conj.comp hcont using 1
  funext s
  rw [Function.comp_apply, ← inner_conj_symm, ← e.repr_apply_apply, repr_operatorsOf]
  rfl

lemma continuous_weak_operatorsOf :
    @Continuous (Point ι) (Operators H) _ (weakOperatorTopology H) (operatorsOf e d) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro xy
  have hspan (y : H) (hy : y ∈ Submodule.span ℂ (range e)) :
      Continuous (fun s : Point ι => inner ℂ (operatorsOf e d s xy.1) y) := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact continuous_basis_test e d xy.1 j
    | zero => simpa only [inner_zero_right] using
        (continuous_const : Continuous (fun _ : Point ι => (0 : ℂ)))
    | add y z _ _ hy hz =>
      simpa only [inner_add_right] using! hy.add hz
    | smul a y _ hy =>
      simpa only [inner_smul_right] using! continuous_const.mul hy
  -- Approximation by a finite linear combination is uniform in the parameter.
  have hclosure : xy.2 ∈ closure (Submodule.span ℂ (range e) : Set H) := by
    rw [← Submodule.topologicalClosure_coe, e.dense_span]
    exact Submodule.mem_top
  apply continuous_iff_continuousAt.mpr
  intro s
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R := ‖xy.1‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hclosure (ε / 3 / R) (by positivity)
  have happrox (t : Point ι) :
      dist (inner ℂ (operatorsOf e d t xy.1) xy.2) (inner ℂ (operatorsOf e d t xy.1) z)
        < ε / 3 := by
    rw [dist_eq_norm, ← inner_sub_right]
    apply (norm_inner_le_norm _ _).trans_lt
    rw [← dist_eq_norm]
    calc
      _ ≤ R * dist xy.2 z := by
        gcongr
        exact (norm_operatorsOf_le e d t xy.1).trans (by dsimp [R]; linarith)
      _ < ε / 3 := by
        rwa [mul_comm, ← lt_div_iff₀ hR]
  have hnear : ∀ᶠ t in 𝓝 s,
      dist (inner ℂ (operatorsOf e d t xy.1) z) (inner ℂ (operatorsOf e d s xy.1) z) < ε / 3 :=
    Metric.tendsto_nhds.mp (hspan z hz).continuousAt (ε / 3) (by positivity)
  filter_upwards [hnear] with t ht
  change dist (inner ℂ (operatorsOf e d t xy.1) xy.2) (inner ℂ (operatorsOf e d s xy.1) xy.2) < ε
  have h₁ := dist_triangle
    (inner ℂ (operatorsOf e d t xy.1) xy.2)
    (inner ℂ (operatorsOf e d t xy.1) z)
    (inner ℂ (operatorsOf e d s xy.1) xy.2)
  have h₂ := dist_triangle
    (inner ℂ (operatorsOf e d t xy.1) z)
    (inner ℂ (operatorsOf e d s xy.1) z)
    (inner ℂ (operatorsOf e d s xy.1) xy.2)
  have h₃ := happrox s
  rw [dist_comm] at h₃
  linarith [happrox t]

end

end OMA235236

open OMA.S_mo_235236 OMA235236

theorem OMA.solution : type_of% @OMA.S_mo_235236.main := by
  intro ι H _ _ _ e J hJ _
  constructor
  · let : TopologicalSpace (Operators H) := strongOperatorTopology H
    have heq : basisTest e J = ⋃ j : J, {T | ‖T (e j)‖ < 1} := by
      ext T
      simp only [basisTest, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop]
    rw [heq]
    apply isOpen_iUnion
    intro j
    have hEval : Continuous (fun T : Operators H => T (e j)) :=
      (continuous_apply (e j)).comp continuous_induced_dom
    exact isOpen_lt hEval.norm continuous_const
  · intro hB
    have : Infinite ι := not_finite_iff_infinite.mp fun h => by
      let : Finite ι := h
      exact hJ (Set.to_countable J)
    obtain ⟨d⟩ := index_equiv ι
    let : TopologicalSpace (Operators H) := weakOperatorTopology H
    let : MeasurableSpace (Operators H) := borel _
    let : BorelSpace (Operators H) := ⟨rfl⟩
    let : MeasurableSpace (Point ι) := borel _
    let : BorelSpace (Point ι) := ⟨rfl⟩
    have hcont : Continuous (operatorsOf e d) := continuous_weak_operatorsOf e d
    have heq : operatorsOf e d ⁻¹' basisTest e J = {s | ∃ j ∈ J, s j = OnePoint.infty} := by
      ext s
      change (∃ j ∈ J, ‖operatorsOf e d s (e j)‖ < 1) ↔ ∃ j ∈ J, s j = OnePoint.infty
      simp only [norm_operatorsOf_basis_lt]
    exact not_borel_basis_drop hJ (heq ▸ hB.preimage hcont.measurable)
