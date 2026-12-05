import OMAStatements.S_mo_323012

open CategoryTheory Opposite Simplicial Set Metric Topology

namespace Mo323012

universe u

-- The interval has two vertices and one open edge.
private abbrev Cell (n : ℕ) : Type u :=
  match n with
  | 0 => ULift (Fin 2)
  | 1 => ULift Unit
  | _ + 2 => ULift Empty

private noncomputable def endpoint (i : Cell.{u} 0) : TopCat.I.{u} :=
  if i.down = 0 then 0 else 1

private noncomputable def parameter (t : Fin 1 → ℝ) : TopCat.I.{u} :=
  TopCat.I.homeomorph.symm (projIcc 0 1 zero_le_one ((t 0 + 1) / 2))

private def coord (x : TopCat.I.{u}) : ℝ := TopCat.I.homeomorph x

private theorem coord_zero : coord (0 : TopCat.I.{u}) = 0 := by
  simp [coord]

private theorem coord_one : coord (1 : TopCat.I.{u}) = 1 := by
  simp [coord]

private theorem coord_injective : Function.Injective coord.{u} :=
  Subtype.val_injective.comp TopCat.I.homeomorph.injective

private theorem coord_parameter (t : Fin 1 → ℝ) (ht : -1 ≤ t 0 ∧ t 0 ≤ 1) :
    coord (parameter.{u} t) = (t 0 + 1) / 2 := by
  have hm : (t 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simp [coord, parameter, projIcc_of_mem _ hm]

private theorem ball_one (t : Fin 1 → ℝ) : t ∈ ball 0 1 ↔ -1 < t 0 ∧ t 0 < 1 := by
  rw [mem_ball, dist_pi_lt_iff zero_lt_one]
  simp [Fin.forall_fin_one, abs_lt]

private theorem closed_ball_one (t : Fin 1 → ℝ) :
    t ∈ closedBall 0 1 ↔ -1 ≤ t 0 ∧ t 0 ≤ 1 := by
  rw [mem_closedBall, dist_pi_le_iff zero_le_one]
  simp [Fin.forall_fin_one, abs_le]

private noncomputable def cellMap : (n : ℕ) → Cell.{u} n →
    PartialEquiv (Fin n → ℝ) TopCat.I.{u} := fun n i =>
  match n, i with
  | 0, i =>
    { toFun := fun _ => endpoint i
      invFun := fun _ => 0
      source := ball 0 1
      target := {endpoint i}
      map_source' := by simp
      map_target' := by simp
      left_inv' := fun _ _ => Subsingleton.elim _ _
      right_inv' := by simp }
  | 1, _ =>
    { toFun := parameter
      invFun := fun x _ => 2 * coord x - 1
      source := ball 0 1
      target := {x | coord x ∈ Ioo (0 : ℝ) 1}
      map_source' := by
        intro t ht
        obtain ⟨hl, hr⟩ := (ball_one t).mp ht
        change coord (parameter t) ∈ Ioo (0 : ℝ) 1
        rw [coord_parameter t ⟨hl.le, hr.le⟩]
        exact ⟨by linarith, by linarith⟩
      map_target' := by
        intro x hx
        change 0 < coord x ∧ coord x < 1 at hx
        rw [ball_one]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      left_inv' := by
        intro t ht
        obtain ⟨hl, hr⟩ := (ball_one t).mp ht
        ext j
        rw [Fin.eq_zero j]
        rw [coord_parameter t ⟨hl.le, hr.le⟩]
        ring
      right_inv' := by
        intro x hx
        change 0 < coord x ∧ coord x < 1 at hx
        apply coord_injective
        change coord (parameter (fun _ => 2 * coord x - 1)) = coord x
        rw [coord_parameter _ ⟨by linarith [hx.1], by linarith [hx.2]⟩]
        ring }
  | _ + 2, i => i.down.elim

private theorem continuous_coord : Continuous coord.{u} :=
  continuous_subtype_val.comp TopCat.I.homeomorph.continuous

private theorem continuous_parameter : Continuous parameter.{u} :=
  TopCat.I.homeomorph.symm.continuous.comp
    (continuous_projIcc.comp (((continuous_apply 0).add continuous_const).div_const 2))

private theorem endpoint_injective : Function.Injective endpoint.{u} := by
  intro i j h
  apply ULift.ext
  have h' := congrArg coord h
  change coord (endpoint i) = coord (endpoint j) at h'
  rcases Fin.eq_zero_or_eq_succ i.down with hi | ⟨a, hi⟩
  · rcases Fin.eq_zero_or_eq_succ j.down with hj | ⟨b, hj⟩
    · exact hi.trans hj.symm
    · have hj' : j.down = 1 := by simpa [Fin.eq_zero b] using hj
      simp [endpoint, hi, hj', coord_zero, coord_one] at h'
  · have hi' : i.down = 1 := by simpa [Fin.eq_zero a] using hi
    rcases Fin.eq_zero_or_eq_succ j.down with hj | ⟨b, hj⟩
    · simp [endpoint, hi', hj, coord_zero, coord_one] at h'
    · have hj' : j.down = 1 := by simpa [Fin.eq_zero b] using hj
      exact hi'.trans hj'.symm

private theorem open_zero (i : Cell.{u} 0) :
    cellMap 0 i '' ball 0 1 = {endpoint i} := by
  ext x
  constructor
  · rintro ⟨t, _, rfl⟩
    rfl
  · intro hx
    exact ⟨0, by simp, (mem_singleton_iff.mp hx).symm⟩

private theorem open_one (i : Cell.{u} 1) :
    cellMap 1 i '' ball 0 1 = {x | coord x ∈ Ioo (0 : ℝ) 1} := by
  exact (cellMap 1 i).image_source_eq_target

private theorem open_zero_disjoint_one (i : Cell.{u} 0) (j : Cell.{u} 1) :
    Disjoint (cellMap 0 i '' ball 0 1) (cellMap 1 j '' ball 0 1) := by
  rw [open_zero, open_one, disjoint_singleton_left]
  by_cases hi : i.down = 0 <;> simp [endpoint, hi, coord_zero, coord_one]

private theorem interval_cw : Nonempty (CWComplex (univ : Set TopCat.I.{u})) := by
  refine ⟨CWComplex.mkFinite _ Cell cellMap ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n => exact ⟨fun i => i.down.elim⟩
  · intro n
    rcases n with _ | _ | n <;> infer_instance
  · intro n
    rcases n with _ | _ | n
    · intro i; rfl
    · intro i; rfl
    · intro i; exact i.down.elim
  · intro n
    rcases n with _ | _ | n
    · intro i; exact continuousOn_const
    · intro i; exact continuous_parameter.continuousOn
    · intro i; exact i.down.elim
  · intro n
    rcases n with _ | _ | n
    · intro i; exact continuousOn_const
    · intro i
      exact (continuous_pi fun _ => (continuous_const.mul continuous_coord).sub
        continuous_const).continuousOn
    · intro i; exact i.down.elim
  · rintro ⟨n, i⟩ _ ⟨m, j⟩ _ hij
    change Disjoint (cellMap n i '' ball 0 1) (cellMap m j '' ball 0 1)
    rcases n with _ | _ | n <;> rcases m with _ | _ | m
    · rw [open_zero, open_zero, disjoint_singleton]
      exact fun h => hij (congrArg (Sigma.mk 0) (endpoint_injective h))
    · exact open_zero_disjoint_one i j
    · exact j.down.elim
    · exact (open_zero_disjoint_one j i).symm
    · exact (hij (congrArg (Sigma.mk 1) (Subsingleton.elim i j))).elim
    · exact j.down.elim
    · exact i.down.elim
    · exact i.down.elim
    · exact i.down.elim
  · intro n
    rcases n with _ | _ | n
    · intro i t ht
      change dist t 0 = 1 at ht
      rw [Subsingleton.elim t 0, dist_self] at ht
      norm_num at ht
    · intro i t ht
      have hd : dist t 0 = 1 := ht
      have hle := (closed_ball_one t).mp hd.le
      have ht' : t 0 = 1 ∨ t 0 = -1 := by
        have habs : |t 0| = 1 := by
          apply le_antisymm (abs_le.mpr hle)
          by_contra! h
          exact (not_lt_of_ge hd.ge) ((ball_one t).2 (abs_lt.mp h))
        exact (abs_eq zero_le_one).1 habs
      have hp := coord_parameter.{u} t hle
      rcases ht' with ht' | ht'
      · refine mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨Nat.zero_lt_one, mem_iUnion.2
          ⟨⟨1⟩, ⟨0, by simp, ?_⟩⟩⟩⟩
        change endpoint ⟨1⟩ = parameter t
        apply coord_injective
        rw [hp, ht']
        norm_num [endpoint, coord_one]
      · refine mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨Nat.zero_lt_one, mem_iUnion.2
          ⟨⟨0⟩, ⟨0, by simp, ?_⟩⟩⟩⟩
        change endpoint ⟨0⟩ = parameter t
        apply coord_injective
        rw [hp, ht']
        norm_num [endpoint, coord_zero]
    · intro i; exact i.down.elim
  · refine eq_univ_of_forall fun x => ?_
    have hx := (TopCat.I.homeomorph x).property
    change 0 ≤ coord x ∧ coord x ≤ 1 at hx
    let t : Fin 1 → ℝ := fun _ => 2 * coord x - 1
    have ht : -1 ≤ t 0 ∧ t 0 ≤ 1 := ⟨by dsimp [t]; linarith [hx.1],
      by dsimp [t]; linarith [hx.2]⟩
    refine mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨⟨()⟩, t, (closed_ball_one t).mpr ht, ?_⟩⟩
    change parameter t = x
    apply coord_injective
    rw [coord_parameter t ht]
    dsimp [t]
    ring

open Classical in
private noncomputable def label (x : TopCat.I.{u}) : Fin 2 :=
  if x = 0 then 1 else 0

private noncomputable def mark (x : TopCat.I.{u}) : TopCat.I.{u} :=
  TopCat.stdSimplexHomeomorphI (stdSimplex.vertex (label x))

-- Extend the vertex labels affinely across each singular simplex.
private noncomputable def labelSimplex (n : SimplexCategoryᵒᵖ)
    (s : (TopCat.toSSet.obj TopCat.I.{u}).obj n) :
    C(stdSimplex ℝ (Fin (n.unop.len + 1)), TopCat.I.{u}) :=
  ⟨fun z => TopCat.stdSimplexHomeomorphI
      (stdSimplex.map (fun i => label (TopCat.I.toSSetObjEquiv n s (stdSimplex.vertex i))) z),
    TopCat.stdSimplexHomeomorphI.continuous.comp (stdSimplex.continuous_map _)⟩

private noncomputable def relabel : TopCat.toSSet.obj TopCat.I.{u} ⟶
    TopCat.toSSet.obj TopCat.I.{u} where
  app n := ↾fun s => (TopCat.I.toSSetObjEquiv n).symm (labelSimplex n s)
  naturality := by
    intro m n f
    apply ConcreteCategory.hom_ext
    intro s
    apply (TopCat.I.toSSetObjEquiv n).injective
    ext z : 1
    change TopCat.I.toSSetObjEquiv n
        ((TopCat.I.toSSetObjEquiv n).symm (labelSimplex n ((TopCat.toSSet.obj TopCat.I).map f s))) z
      = TopCat.I.toSSetObjEquiv n
        ((TopCat.toSSet.obj TopCat.I).map f
          ((TopCat.I.toSSetObjEquiv m).symm (labelSimplex m s))) z
    rw [Equiv.apply_symm_apply]
    rw [← f.op_unop]
    rw [TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply]
    change TopCat.stdSimplexHomeomorphI (stdSimplex.map _ z) =
      TopCat.stdSimplexHomeomorphI (stdSimplex.map _ (stdSimplex.map f.unop z))
    rw [stdSimplex.map_comp_apply]
    congr 2
    funext i
    have h := TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.I.{u}) f.unop s
      (stdSimplex.vertex i)
    rw [stdSimplex.map_vertex] at h
    exact congrArg label h

private theorem relabel_vertex (x : TopCat.I.{u}) :
    relabel.app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm x) =
      TopCat.toSSetObj₀Equiv.symm (mark x) := by
  apply TopCat.toSSetObj₀Equiv.injective
  simp only [Equiv.apply_symm_apply, relabel, TopCat.toSSetObj₀Equiv_apply]
  change TopCat.I.toSSetObjEquiv (op ⦋0⦌)
    ((TopCat.I.toSSetObjEquiv _).symm (labelSimplex _ (TopCat.toSSetObj₀Equiv.symm x)))
      default = mark x
  rw [Equiv.apply_symm_apply]
  have hz : (default : stdSimplex ℝ (Fin (⦋0⦌.len + 1))) = stdSimplex.vertex 0 :=
    Subsingleton.elim _ _
  rw [hz]
  unfold labelSimplex mark
  simp [TopCat.toSSetObj₀Equiv_symm_apply]

private noncomputable def testMap : SSet.toTop.obj (TopCat.toSSet.obj TopCat.I.{u}) ⟶ TopCat.I.{u} :=
  SSet.toTop.map relabel ≫ sSetTopAdj.counit.app TopCat.I

private theorem testMap_const (x : TopCat.I.{u}) :
    SSet.toTop.map (TopCat.toSSet.map (TopCat.const (X := TopCat.I) x)) ≫ testMap =
      sSetTopAdj.counit.app TopCat.I ≫ TopCat.const (mark x) := by
  have hconst : TopCat.toSSet.map (TopCat.const (X := TopCat.I) x) ≫ relabel =
      TopCat.toSSet.map (TopCat.const (X := TopCat.I) (mark x)) := by
    rw [TopCat.toSSet_map_const, TopCat.toSSet_map_const, SSet.const_comp, relabel_vertex]
  rw [testMap, ← Category.assoc, ← SSet.toTop.map_comp, hconst]
  exact sSetTopAdj.counit.naturality (TopCat.const (X := TopCat.I) (mark x))

private theorem mark_not_continuous : ¬ Continuous mark.{u} := by
  classical
  intro hm
  let g := coord.{u} ∘ mark
  have hg := continuous_coord.comp hm
  have h0 : ∀ x, x = 0 → g x = 1 := by
    rintro _ rfl
    simp [g, mark, label, coord_one]
  have h1 : ∀ x, x ≠ 0 → g x = 0 := by
    intro x hx
    simp [g, mark, label, hx, coord_zero]
  have hne : (1 : TopCat.I.{u}) ≠ 0 := by
    intro h
    have hh := congrArg coord h
    rw [coord_one, coord_zero] at hh
    exact one_ne_zero hh
  have : ConnectedSpace TopCat.I.{u} :=
    TopCat.I.homeomorph.symm.surjective.connectedSpace TopCat.I.homeomorph.symm.continuous
  have hcon : _root_.IsPreconnected (g '' univ) := isPreconnected_univ.image _ hg.continuousOn
  have hz : (0 : ℝ) ∈ g '' univ := ⟨1, mem_univ _, h1 _ hne⟩
  have ho : (1 : ℝ) ∈ g '' univ := ⟨0, mem_univ _, h0 _ rfl⟩
  obtain ⟨x, -, hx⟩ := hcon.ordConnected.out hz ho
    (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  by_cases h : x = 0
  · rw [h0 x h] at hx
    norm_num at hx
  · rw [h1 x h] at hx
    norm_num at hx

open OMA.S_mo_323012 in
theorem noNaturalTransformation :
    ¬ Nonempty (incl.{u} ⟶ realizedSingular.{u}) := by
  rintro ⟨η⟩
  let X : CWSpaces.{u} := ⟨TopCat.I, inferInstanceAs (T2Space (ULift unitInterval)),
    interval_cw⟩
  have hcont : Continuous fun x : TopCat.I.{u} => testMap (η.app X x) :=
    testMap.hom.continuous.comp (η.app X).hom.continuous
  apply mark_not_continuous
  convert hcont using 1
  funext x
  let f : X ⟶ X := ObjectProperty.homMk (TopCat.const x)
  have hn := η.naturality f
  change TopCat.const x ≫ η.app X =
    η.app X ≫ SSet.toTop.map (TopCat.toSSet.map (TopCat.const x)) at hn
  have hh := congrArg (fun k => k ≫ testMap) hn
  rw [Category.assoc, Category.assoc, testMap_const, ← Category.assoc] at hh
  exact (ConcreteCategory.congr_hom hh (0 : TopCat.I.{u})).symm

end Mo323012

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323012.main) := by
  rintro ⟨η, _⟩
  exact Mo323012.noNaturalTransformation ⟨η⟩
