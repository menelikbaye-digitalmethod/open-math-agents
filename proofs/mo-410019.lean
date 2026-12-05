import OMAStatements.S_mo_410019

open Set Filter Topology TopologicalSpace MeasureTheory PiNat
namespace OMA.Codim
variable {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y]

-- Outside the largest open set where s is locally meagre, its closure support
-- controls whether a continuous image of Baire space is residual on an open set.
private def smallOpen (s : Set Y) : Set Y :=
  ⋃₀ {u | u ∈ countableBasis Y ∧ IsMeagre (s ∩ u)}

private lemma openSmall (s : Set Y) : IsOpen (smallOpen s) :=
  isOpen_sUnion fun _ h => (isBasis_countableBasis Y).isOpen h.1

private lemma smallMeagre (s : Set Y) : IsMeagre (s ∩ smallOpen s) := by
  let t := {u | u ∈ countableBasis Y ∧ IsMeagre (s ∩ u)}
  have ht : t.Countable := (countable_countableBasis Y).mono fun _ h => h.1
  exact (isMeagre_biUnion ht (f := fun u => s ∩ u) (fun _ h => h.2)).mono
    fun x hx => by
      obtain ⟨u, hu, hxu⟩ := hx.2
      exact mem_iUnion₂.mpr ⟨u, hu, hx.1, hxu⟩

private lemma subsetSmall {s v : Set Y} (hv : IsOpen v) (h : IsMeagre (s ∩ v)) :
    v ⊆ smallOpen s := by
  intro x hx
  obtain ⟨u, hu, hxu, huv⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hx hv
  exact ⟨u, ⟨hu, h.mono (inter_subset_inter_right _ huv)⟩, hxu⟩

private def core (s : Set Y) : Set Y := (closure (smallOpen s))ᶜ

private lemma openCore (s : Set Y) : IsOpen (core s) := isClosed_closure.isOpen_compl

private lemma outsideCore (s : Set Y) : IsMeagre (s \ core s) := by
  have h : IsMeagre (frontier (smallOpen s)) := by
    apply IsNowhereDense.isMeagre
    rw [IsNowhereDense, isClosed_frontier.closure_eq]
    simpa only [frontier_compl] using interior_frontier (openSmall s).isClosed_compl
  have h' := (smallMeagre s).union h
  rw [(openSmall s).frontier_eq] at h'
  apply h'.mono
  intro x hx
  have hcl : x ∈ closure (smallOpen s) := by simpa [core] using hx.2
  by_cases hsm : x ∈ smallOpen s
  · exact Or.inl ⟨hx.1,hsm⟩
  · exact Or.inr ⟨hcl,hsm⟩

private lemma coreSubClosure (s : Set Y) : core s ⊆ closure s := by
  have h : IsMeagre (s ∩ (closure s)ᶜ) := by
    apply IsMeagre.empty.mono
    exact fun x hx => False.elim (hx.2 (subset_closure hx.1))
  intro x hx
  by_contra hn
  exact hx (subset_closure (subsetSmall isClosed_closure.isOpen_compl h hn))

private lemma coreChildren (s : ℕ → Set Y) :
    core (⋃ n, s n) ⊆ closure (⋃ n, core (s n)) := by
  let v := (closure (⋃ n, core (s n)))ᶜ
  have h : IsMeagre ((⋃ n, s n) ∩ v) := by
    rw [iUnion_inter]
    apply isMeagre_iUnion
    intro n
    apply (outsideCore (s n)).mono
    intro x hx
    exact ⟨hx.1, fun hh => hx.2 (subset_closure (mem_iUnion.mpr ⟨n,hh⟩))⟩
  intro x hx
  by_contra hn
  exact hx (subset_closure (subsetSmall isClosed_closure.isOpen_compl h hn))

private def slice (f : (ℕ → ℕ) → Y) (l : List ℕ) : Set Y :=
  f '' {z | res z l.length = l}

omit [TopologicalSpace Y] [SecondCountableTopology Y] in
private lemma sliceSplit (f : (ℕ → ℕ) → Y) (l : List ℕ) :
    slice f l = ⋃ n, slice f (n :: l) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine mem_iUnion.mpr ⟨z l.length, z, ?_, rfl⟩
    simpa [res_succ] using congrArg (List.cons (z l.length)) hz
  · intro hy
    obtain ⟨n,z,hz,rfl⟩ := mem_iUnion.mp hy
    exact ⟨z, (List.cons.inj hz).2, rfl⟩

private lemma branchExists (p : List ℕ → Prop) (h0 : p [])
    (hs : ∀ l, p l → ∃ i, p (i :: l)) :
    ∃ z : ℕ → ℕ, ∀ n, p (res z n) := by
  classical
  let next (l : Subtype p) := (hs l.1 l.2).choose
  let walk : ℕ → Subtype p :=
    Nat.rec ⟨[], h0⟩ fun _ l => ⟨next l :: l.1, (hs l.1 l.2).choose_spec⟩
  let z (n : ℕ) := next (walk n)
  have hw (n) : res z n = (walk n).1 := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (List.cons (z n)) ih
  exact ⟨z, fun n => (hw n).symm ▸ (walk n).2⟩

-- On a residual set of points, membership in the core of a prefix image
-- extends to a child. Continuity identifies each resulting branch limit.
private lemma analyticBaire [T2Space Y] {s : Set Y} (hs : AnalyticSet s) :
    BaireMeasurableSet s := by
  classical
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact isOpen_empty.baireMeasurableSet
  let U (l : List ℕ) := core (slice f l)
  have root : slice f [] = range f := by simp [slice]
  have split (l : List ℕ) : U l ⊆ closure (⋃ n, U (n :: l)) := by
    simpa only [U, ← sliceSplit] using coreChildren (fun n => slice f (n :: l))
  have good : ∀ᵇ x : Y, ∀ l : List ℕ, x ∈ U l → ∃ n, x ∈ U (n :: l) := by
    apply eventually_countable_forall.mpr
    intro l
    have hop := isOpen_iUnion (fun n => openCore (slice f (n :: l)))
    filter_upwards [closure_residualEq hop.isLocallyClosed] with x hx
    intro hxl
    apply mem_iUnion.mp
    exact (Iff.of_eq hx).mp (split l hxl)
  apply BaireMeasurableSet.iff_residualEq_isOpen.mpr
  refine ⟨U [],openCore _,?_⟩
  have hsmall : IsMeagre (range f \ U []) := by
    simpa only [U, root] using outsideCore (slice f [])
  filter_upwards [good, hsmall] with x hx hsm
  apply propext
  constructor
  · exact fun h => Classical.byContradiction fun hn => hsm ⟨h,hn⟩
  · intro h
    obtain ⟨z,hz⟩ := branchExists (fun l => x ∈ U l) h hx
    refine ⟨z, ?_⟩
    by_contra ne
    obtain ⟨a,b,ha,hb,hza,hxb,hab⟩ := t2_separation ne
    obtain ⟨v, ⟨w,n,rfl⟩, hzv, hva⟩ :=
      (isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open (show z ∈ f ⁻¹' a from hza) (ha.preimage hf)
    have hc : x ∈ closure (slice f (res z n)) := coreSubClosure _ (hz n)
    rw [mem_closure_iff] at hc
    obtain ⟨y,hyb,q,hq,rfl⟩ := hc b hb hxb
    have heq : res z n = res w n := by simpa [cylinder_eq_res] using hzv
    have hqa : f q ∈ a := hva (by simpa [cylinder_eq_res, ← heq, slice] using hq)
    exact Set.disjoint_left.mp hab hqa hyb

-- A Baire-measurable invariant set of second category is residual when
-- the preserving homeomorphisms can move each point into every nonempty open set.
private lemma residualOfOrbit {s : Set Y} (hs : BaireMeasurableSet s) (hn : ¬ IsMeagre s)
    (move : ∀ x, ∀ u : Set Y, IsOpen u → u.Nonempty →
      ∃ e : Y ≃ₜ Y, e x ∈ u ∧ ∀ z, e z ∈ s ↔ z ∈ s) : s ∈ residual Y := by
  obtain ⟨u,hu,heq⟩ := hs.residualEq_isOpen
  have hne : u.Nonempty := by
    by_contra! h
    rw [h] at heq
    apply hn
    filter_upwards [heq] with x hx using fun hxs => (Iff.of_eq hx).mp hxs
  choose e he hi using fun x => move x u hu hne
  let v (x : Y) := (e x) ⁻¹' u
  obtain ⟨S,hS,hcover⟩ := TopologicalSpace.countable_cover_nhds
    (f := v) (fun x => ((hu.preimage (e x).continuous).mem_nhds (he x)))
  have hm (x : Y) : IsMeagre (v x \ s) := by
    have h : IsMeagre (u \ s) := by
      filter_upwards [heq] with z hz using fun hz' => hz'.2 ((Iff.of_eq hz).mpr hz'.1)
    apply (h.preimage_of_isOpenMap (e x).continuous (e x).isOpenMap).mono
    exact fun z hz => ⟨hz.1, fun hzs => hz.2 ((hi x z).mp hzs)⟩
  have h := isMeagre_biUnion hS (fun x _ => hm x)
  rw [← compl_compl s]
  apply IsMeagre.mono (s := ⋃ x ∈ S, v x \ s) _ h
  intro z hz
  obtain ⟨x,hx,hzv⟩ := mem_iUnion₂.mp (hcover.symm.subset (mem_univ z))
  exact mem_iUnion₂.mpr ⟨x,hx,hzv,hz⟩

variable {K X : Type} [RCLike K] [AddCommGroup X] [Module K X]
  [TopologicalSpace X] [PolishSpace X] [IsTopologicalAddGroup X] [ContinuousSMul K X]

-- A tuple is bad if its first coordinate is a bounded linear combination
-- of the remaining coordinates modulo A. Every finite dependence admits a bound.
private def bad (A : Submodule K X) (m N : ℕ) : Set (Fin (m+1) → X) :=
  {z | ∃ c : Fin m → K, (∀ i, ‖c i‖ ≤ N) ∧
    z 0 - ∑ i, c i • z i.succ ∈ A}

private lemma analyticBad (A : Submodule K X) (hA : AnalyticSet (A : Set X)) (m N : ℕ) :
    AnalyticSet (bad A m N) := by
  classical
  rw [AnalyticSet] at hA
  rcases hA with h | ⟨a, ha, harta⟩
  · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp h) 0 A.zero_mem)
  let B := Metric.closedBall (0 : K) (N : ℝ)
  let : PolishSpace B := (Metric.isClosed_closedBall : IsClosed B).polishSpace
  let Z := (ℕ → ℕ) × (Fin m → B) × (Fin m → X)
  let F (w : Z) : Fin (m+1) → X :=
    Fin.cons (a w.1 + ∑ i, (w.2.1 i : K) • w.2.2 i) w.2.2
  have hc : Continuous F := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [F,Fin.cons_zero]
      exact (ha.comp continuous_fst).add (continuous_finsetSum _ (fun i _ =>
        (continuous_subtype_val.comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).smul
          ((continuous_apply i).comp (continuous_snd.comp continuous_snd))))
    · simp only [F,Fin.cons_succ]
      exact (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  have hr : range F = bad A m N := by
    ext z
    constructor
    · rintro ⟨⟨p,c,v⟩,rfl⟩
      refine ⟨fun i => (c i : K),fun i => ?_,?_⟩
      · exact (dist_zero_right (c i : K)) ▸ (Metric.mem_closedBall.mp (c i).2)
      · simp only [F,Fin.cons_zero,Fin.cons_succ,add_sub_cancel_right]
        exact harta.subset (mem_range_self _)
    · rintro ⟨c,hc,ha'⟩
      obtain ⟨p,hp⟩ := harta.symm.subset ha'
      let cc (i : Fin m) : B := ⟨c i,by simpa [B,Metric.mem_closedBall,dist_zero_right] using hc i⟩
      refine ⟨⟨p,cc,fun i => z i.succ⟩,funext (fun i => Fin.cases ?_ (fun _ => rfl) i)⟩
      simp [F,cc,hp]
  exact hr ▸ analyticSet_range_of_polishSpace hc

omit [TopologicalSpace X] [PolishSpace X] [IsTopologicalAddGroup X] [ContinuousSMul K X] in
private lemma translateBad (A : Submodule K X) {m N : ℕ} {d : Fin (m+1) → X}
    (hd : ∀ i, d i ∈ A) (z : Fin (m+1) → X) : z + d ∈ bad A m N ↔ z ∈ bad A m N := by
  have eqn (c : Fin m → K) : (z+d) 0 - ∑ i, c i • (z+d) i.succ =
      (z 0 - ∑ i, c i • z i.succ) + (d 0 - ∑ i, c i • d i.succ) := by
    simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib]
    abel
  have hd' (c : Fin m → K) : d 0 - ∑ i, c i • d i.succ ∈ A :=
    A.sub_mem (hd _) (A.sum_mem fun i _ => A.smul_mem _ (hd _))
  constructor <;> rintro ⟨c,hc,h⟩ <;> refine ⟨c,hc,?_⟩
  · rwa [eqn, A.add_mem_iff_left (hd' c)] at h
  · rw [eqn]
    exact A.add_mem h (hd' c)

-- Translations by A preserve this relation. If it were residual, a tuple
-- and all its translates in one direction outside A would satisfy the bound.
-- A linear functional on the quotient rules this out.
private lemma badMeagre (A : Submodule K X) (hA : AnalyticSet (A : Set X))
    (hp : A ≠ ⊤) (hd : Dense (A : Set X)) (m N : ℕ) : IsMeagre (bad A m N) := by
  classical
  by_contra hn
  have hr : bad A m N ∈ residual _ := by
    apply residualOfOrbit (analyticBaire (analyticBad A hA m N)) hn
    intro x u hu hne
    let e := Homeomorph.addLeft x
    have hd' := dense_pi (α := fun _ : Fin (m+1) => X) univ (fun _ _ => hd)
    obtain ⟨d,hdu,had⟩ := hd'.inter_open_nonempty (e ⁻¹' u) ((e.continuous).isOpen_preimage u hu)
      (hne.preimage e.surjective)
    exact ⟨Homeomorph.addRight d,hdu,translateBad A (fun i => had i (mem_univ i))⟩
  obtain ⟨e,he⟩ : ∃ e : X, e ∉ A := by simpa [Submodule.eq_top_iff'] using hp
  have hqe : A.mkQ e ≠ 0 := by simpa using he
  obtain ⟨L,hLe⟩ := Module.Projective.exists_dual_eq_one K hqe
  let F := L.comp A.mkQ
  have hF (a : X) (ha : a ∈ A) : F a = 0 := by
    have h0 : A.mkQ a = 0 := by simpa using ha
    simp only [F,LinearMap.comp_apply,h0,map_zero]
  have hFe : F e = 1 := hLe
  let shift (k : ℕ) : Fin (m+1) → X := Fin.cons ((k : K) • e) 0
  have hr' (k : ℕ) : ∀ᵇ z : Fin (m+1) → X, z + shift k ∈ bad A m N :=
    tendsto_residual_of_isOpenMap (Homeomorph.addRight (shift k)).continuous
      (Homeomorph.addRight (shift k)).isOpenMap hr
  have hh : {z | ∀ k, z + shift k ∈ bad A m N} ∈ residual _ := eventually_countable_forall.mpr hr'
  obtain ⟨z,hz⟩ := (dense_of_mem_residual hh).nonempty
  let bound : ℝ := ∑ i : Fin m, (N : ℝ) * ‖F (z i.succ)‖
  obtain ⟨k,hk⟩ := exists_nat_gt (bound + ‖F (z 0)‖)
  obtain ⟨c,hc,hrel⟩ := hz k
  have heq := hF _ hrel
  simp only [Pi.add_apply,shift,Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,add_zero,
    map_sub,map_add,map_sum,map_smul,hFe,smul_eq_mul,mul_one,sub_eq_zero] at heq
  have hbound : ‖F (z 0) + (k : K)‖ ≤ bound := by
    rw [heq]
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun i _ => by rw [norm_mul]; gcongr; exact hc i
  have htriangle := norm_sub_le (F (z 0) + (k : K)) (F (z 0))
  rw [add_sub_cancel_left,RCLike.norm_natCast] at htriangle
  linarith

open Set Filter Topology TopologicalSpace Metric Function

private lemma projectionOpen {S T X : Type} [TopologicalSpace X] (e : S ↪ T) :
    IsOpenMap (fun x : T → X => x ∘ e) := by
  classical
  apply IsOpenMap.of_sections
  intro x
  let extend (y : S → X) (j : T) := if h : ∃ i, e i = j then y h.choose else x j
  have atImage (y : S → X) (i : S) : extend y (e i) = y i := by
    have h : ∃ i', e i' = e i := ⟨_,rfl⟩
    simp only [extend,dif_pos h]
    rw [e.injective h.choose_spec]
  refine ⟨extend,Continuous.continuousAt ?_,?_,fun y => funext (atImage y)⟩
  · apply continuous_pi
    intro j
    by_cases h : ∃ i, e i = j
    · simpa only [extend,dif_pos h] using (continuous_apply (A := fun _ : S => X) h.choose)
    · simpa only [extend,dif_neg h] using (continuous_const : Continuous (fun _ : S → X => x j))
  · ext j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      exact atImage _ _
    · simp [extend,h]

private abbrev Nodes (n : ℕ) := Fin n → Bool
private abbrev Cells (X : Type) [TopologicalSpace X] (n : ℕ) :=
  {u : Nodes n → Set X // ∀ t, IsOpen (u t) ∧ (u t).Nonempty}

-- Refine all cylinders simultaneously. Only finitely many choices of
-- arity, constraint and distinct nodes occur at each level.
private lemma refineLevel {X : Type} [MetricSpace X] [CompleteSpace X]
    (D : (m : ℕ) → ℕ → Set (Fin (m+1) → X))
    (ho : ∀ m j, IsOpen (D m j)) (hd : ∀ m j, Dense (D m j))
    (n : ℕ) (u : Cells X n) :
    ∃ v : Cells X (n+1),
      (∀ t : Nodes (n+1), closure (v.1 t) ⊆ u.1 (t ∘ Fin.castSucc)) ∧
      (∀ t, ∀ x ∈ v.1 t, ∀ y ∈ v.1 t, dist x y ≤ 2 / (n+1 : ℝ)) ∧
      ∀ (m j : Fin (n+1)) (e : Fin (m.val+1) ↪ Nodes (n+1)) (y : Nodes (n+1) → X),
        (∀ t, y t ∈ v.1 t) → y ∘ e ∈ D m j := by
  classical
  let T := Nodes (n+1)
  let I := (m : Fin (n+1)) × Fin (n+1) × (Fin (m.val+1) ↪ T)
  let cond (i : I) : Set (T → X) := (fun x => x ∘ i.2.2) ⁻¹' D i.1 i.2.1
  have condO (i : I) : IsOpen (cond i) :=
    (ho ..).preimage (continuous_pi fun j => continuous_apply (i.2.2 j))
  have condD (i : I) : Dense (cond i) := (hd i.1 i.2.1).preimage (projectionOpen i.2.2)
  let V : Set (T → X) := univ.pi (fun t : T => u.1 (t ∘ Fin.castSucc))
  have hv : IsOpen V := isOpen_set_pi (Set.toFinite univ) (fun t _ => (u.2 _).1)
  have hne : V.Nonempty :=
    ⟨fun t => (u.2 (t ∘ Fin.castSucc)).2.choose, fun t _ => (u.2 _).2.choose_spec⟩
  obtain ⟨w,hvW,hw⟩ := (dense_iInter_of_isOpen condO condD).inter_open_nonempty V hv hne
  have hU : IsOpen ((⋂ i, cond i) ∩ V) := (isOpen_iInter_of_finite condO).inter hv
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hU w ⟨hw,hvW⟩
  let r := min (ε/2) (1/(n+1 : ℝ))
  have hr : 0 < r := lt_min (by linarith) (by positivity)
  have hrε : r < ε := (min_le_left ..).trans_lt (by linarith)
  let v (t : T) := ball (w t) r
  have hall (y : T → X) (hy : ∀ t, y t ∈ closure (v t)) : y ∈ (⋂ i, cond i) ∩ V := by
    apply hsub
    exact (dist_pi_lt_iff hε).mpr fun t => lt_of_le_of_lt (closure_ball_subset_closedBall (hy t)) hrε
  have hc (t : T) : w t ∈ v t := mem_ball_self hr
  refine ⟨⟨v,fun t => ⟨isOpen_ball,_,hc t⟩⟩,?_,?_,?_⟩
  · intro t a ha
    let y := Function.update w t a
    have hy (s : T) : y s ∈ closure (v s) := by
      by_cases hs : s = t
      · simpa [y,hs] using ha
      · simpa [y,Function.update_of_ne hs] using subset_closure (hc s)
    simpa [y] using (hall y hy).2 t (mem_univ t)
  · intro t x hx y hy
    have hx' : dist x (w t) < r := hx
    have hy' : dist y (w t) < r := hy
    have h := dist_triangle_right x y (w t)
    have h' : r ≤ 1/(n+1 : ℝ) := min_le_right ..
    rw [show (2 : ℝ) / (n+1) = 1/(n+1) + 1/(n+1) by ring]
    linarith
  · intro m j e y hy
    exact mem_iInter.mp (hall y (fun t => subset_closure (hy t))).1 (⟨m,j,e⟩ : I)

private def cut (z : ℕ → Bool) (n : ℕ) : Nodes n := fun i => z i.val

private lemma cutsInjective {k : ℕ} (e : Fin k ↪ (ℕ → Bool)) :
    ∀ᶠ n : ℕ in atTop, Injective (fun i => cut (e i) (n+1)) := by
  classical
  change ∀ᶠ n : ℕ in atTop, ∀ i j : Fin k, cut (e i) (n+1) = cut (e j) (n+1) → i = j
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ => h
  have ne := e.injective.ne h
  obtain ⟨t,ht⟩ : ∃ t, e i t ≠ e j t := by
    by_contra! h'
    exact ne (funext h')
  filter_upwards [eventually_ge_atTop t] with n hn
  intro heq
  exact (ht (congrFun heq (⟨t,by omega⟩ : Fin (n+1)))).elim

-- Along each binary branch the nested cells have diameters tending to zero.
-- Distinct branches eventually have different prefixes, so their limits
-- satisfy each dense open constraint.
private lemma avoidDense {X : Type} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (D : (m : ℕ) → ℕ → Set (Fin (m+1) → X))
    (ho : ∀ m j, IsOpen (D m j)) (hd : ∀ m j, Dense (D m j)) :
    ∃ f : (ℕ → Bool) → X, ∀ m j, ∀ e : Fin (m+1) ↪ (ℕ → Bool), f ∘ e ∈ D m j := by
  classical
  let u : (n : ℕ) → Cells X n := Nat.rec ⟨fun _ => univ,fun _ => ⟨isOpen_univ,univ_nonempty⟩⟩
    (fun n v => (refineLevel D ho hd n v).choose)
  have prop (n : ℕ) := (refineLevel D ho hd n (u n)).choose_spec
  let S (z : ℕ → Bool) (n : ℕ) := (u n).1 (cut z n)
  have hcl (z : ℕ → Bool) (n : ℕ) : closure (S z (n+1)) ⊆ S z n :=
    (prop n).1 (cut z (n+1))
  have hanti (z) : Antitone (S z) :=
    antitone_nat_of_succ_le fun n => subset_closure.trans (hcl z n)
  have hex (z : ℕ → Bool) : ∃ p : X, ∀ n, p ∈ S z n := by
    let a (n : ℕ) := ((u n).2 (cut z n)).2.choose
    have ha (n : ℕ) : a n ∈ S z n := ((u n).2 (cut z n)).2.choose_spec
    have hcau : CauchySeq a := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < ε/2 by linarith)
      refine ⟨k+1,fun i hi j hj => ?_⟩
      have hdist := (prop k).2.1 (cut z (k+1)) (a i) (hanti z hi (ha i))
        (a j) (hanti z hj (ha j))
      change dist (a i) (a j) ≤ 2/(k+1 : ℝ) at hdist
      rw [show (2 : ℝ)/(k+1) = 1/(k+1) + 1/(k+1) by ring] at hdist
      linarith
    obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hcau
    refine ⟨p,fun n => hcl z n (mem_closure_of_tendsto hp ?_)⟩
    exact (eventually_ge_atTop (n+1)).mono fun i hi => hanti z hi (ha i)
  choose f hf using hex
  refine ⟨f,?_⟩
  intro m j e
  obtain ⟨n,hinj,hm,hj⟩ := ((cutsInjective e).and
    ((eventually_ge_atTop m).and (eventually_ge_atTop j))).exists
  let g : Fin (m+1) ↪ Nodes (n+1) := ⟨fun i => cut (e i) (n+1),hinj⟩
  let y (t : Nodes (n+1)) :=
    if h : ∃ i, g i = t then f (e h.choose) else ((u (n+1)).2 t).2.choose
  have hy (t) : y t ∈ (u (n+1)).1 t := by
    by_cases h : ∃ i, g i = t
    · change (if h' : ∃ i, g i = t then f (e h'.choose) else _) ∈ _
      rw [dif_pos h]
      exact (congrArg ((u (n+1)).1) h.choose_spec).subset (hf (e h.choose) (n+1))
    · simpa only [y,dif_neg h] using ((u (n+1)).2 t).2.choose_spec
  have heq : y ∘ g = f ∘ e := by
    funext i
    have h : ∃ j, g j = g i := ⟨i,rfl⟩
    simp only [Function.comp_apply,y,dif_pos h,g.injective h.choose_spec]
  have result := (prop n).2.2 ⟨m,by omega⟩ ⟨j,by omega⟩ g y hy
  rwa [heq] at result

-- Induct on the length of a finite subfamily by excluding the first
-- vector from the span of the tail in the quotient.
private lemma independentOfAvoid {K X I : Type} [RCLike K] [AddCommGroup X] [Module K X]
    (A : Submodule K X) (f : I → X)
    (avoid : ∀ m, ∀ e : Fin (m+1) ↪ I, f ∘ e ∉ ⋃ N, bad A m N) :
    LinearIndependent K (A.mkQ ∘ f) := by
  classical
  have hfin (n : ℕ) (e : Fin n ↪ I) : LinearIndependent K (A.mkQ ∘ f ∘ e) := by
    induction n with
    | zero => exact linearIndependent_empty_type
    | succ n ih =>
      apply linearIndependent_finSucc.mpr
      refine ⟨ih ((Fin.succEmb n).trans e),?_⟩
      intro h
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
      obtain ⟨N,hN⟩ := exists_nat_gt ‖c‖
      apply avoid n e
      apply mem_iUnion.mpr
      refine ⟨N,c,fun i => (norm_le_pi_norm c i).trans hN.le,?_⟩
      have heq : A.mkQ ((f ∘ e) 0 - ∑ i, c i • (f ∘ e) i.succ) = 0 := by
        rw [map_sub,map_sum,sub_eq_zero]
        simpa only [map_smul,Fin.tail,Function.comp_apply] using hc.symm
      exact (Submodule.Quotient.mk_eq_zero A).mp heq
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  let p := (Fintype.equivFin s).symm
  exact (linearIndependent_equiv p).mp (hfin _ (p.toEmbedding.trans (Function.Embedding.subtype _)))

private lemma codimension {K X : Type} [RCLike K] [AddCommGroup X] [Module K X]
    [TopologicalSpace X] [PolishSpace X] [IsTopologicalAddGroup X] [ContinuousSMul K X]
    (A : Submodule K X) (hp : A ≠ ⊤) (hd : Dense (A : Set X))
    (ha : MeasureTheory.AnalyticSet (A : Set X)) :
    Module.rank K (X ⧸ A) = Cardinal.mk ℝ := by
  classical
  apply le_antisymm
  · obtain ⟨g,-,hg⟩ := PolishSpace.exists_nat_nat_continuous_surjective X
    calc
      Module.rank K (X ⧸ A) ≤ Cardinal.mk (X ⧸ A) := rank_le_card _ _
      _ ≤ Cardinal.mk (ℕ → ℕ) := Cardinal.mk_le_of_surjective (A.mkQ_surjective.comp hg)
      _ = Cardinal.mk ℝ := by rw [← Cardinal.power_def,Cardinal.mk_nat,Cardinal.aleph0_power_aleph0,Cardinal.mk_real]
  · have hsets (m : ℕ) : ∃ D : ℕ → Set (Fin (m+1) → X),
        (∀ j, IsOpen (D j)) ∧ (∀ j, Dense (D j)) ∧ (⋂ j, D j) ⊆ (⋃ N, bad A m N)ᶜ := by
      have hr := isMeagre_iUnion (badMeagre A ha hp hd m)
      obtain ⟨t,ht,htG,htD⟩ := mem_residual.mp hr
      obtain ⟨D,hDo,rfl⟩ := htG.eq_iInter_nat
      exact ⟨D,hDo,fun j => htD.mono (iInter_subset _ j),ht⟩
    choose D hDo hDd hsub using hsets
    let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
    obtain ⟨f,hf⟩ := avoidDense D hDo hDd
    have hi := independentOfAvoid A f (fun m e => hsub m (mem_iInter.mpr (fun j => hf m j e)))
    exact (by rw [← Cardinal.power_def,Cardinal.mk_bool,Cardinal.mk_nat,Cardinal.two_power_aleph0,Cardinal.mk_real] :
      Cardinal.mk ℝ = Cardinal.mk (ℕ → Bool)).le.trans hi.cardinal_le_rank

end OMA.Codim

theorem OMA.solution : type_of% @OMA.S_mo_410019.main := by
  intro K X _ _ _ _ _ _ _ A hp hd ha
  exact OMA.Codim.codimension A hp hd ha
