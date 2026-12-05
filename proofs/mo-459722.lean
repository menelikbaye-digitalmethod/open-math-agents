import OMAStatements.S_mo_459722

open Set Function Filter Topology
open scoped unitInterval Manifold ContDiff

namespace OMA.S_mo_459722

section Charts

variable {G B E : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace B] [TopologicalSpace E] [MulAction Gᵐᵒᵖ E]
  {p : C(E, B)}

private theorem chart_coord_smul {t : Bundle.Trivialization G p} (ht : IsEquivariantTrivialization t)
    {x : E} (hx : p x ∈ t.baseSet) (g : G) :
    (t (MulOpposite.op g • x)).2 = (t x).2 * g := by
  calc
    _ = (t (MulOpposite.op g • t.invFun (p x, (t x).2))).2 :=
      congrArg (fun z : E => (t (MulOpposite.op g • z)).2)
        (t.symm_apply_mk_proj (t.mem_source.mpr hx)).symm
    _ = _ := by
      rw [ht _ hx]
      change (t (t.toOpenPartialHomeomorph.symm (p x, (t x).2 * g))).2 = _
      rw [t.apply_symm_apply' hx]

private theorem same_fiber_smul (P : PrincipalBundle G p) {x y : E} (hxy : p x = p y) :
    ∃ g : G, MulOpposite.op g • x = y := by
  obtain ⟨t, ht, he⟩ := P.chart (p x)
  let g := (t x).2⁻¹ * (t y).2
  refine ⟨g, ?_⟩
  calc
    _ = MulOpposite.op g • t.invFun (p x, (t x).2) :=
      congrArg (MulOpposite.op g • ·) (t.symm_apply_mk_proj (t.mem_source.mpr ht)).symm
    _ = t.invFun (p y, (t y).2) := by rw [he _ ht, hxy]; simp [g]
    _ = y := t.symm_apply_mk_proj (t.mem_source.mpr (hxy ▸ ht))

private theorem free_smul (P : PrincipalBundle G p) {x : E} {g : G}
    (h : MulOpposite.op g • x = x) : g = 1 := by
  obtain ⟨t, ht, he⟩ := P.chart (p x)
  apply mul_left_cancel (a := (t x).2)
  simpa only [mul_one, h] using (chart_coord_smul he ht g).symm

private theorem bundle_open_quotient (P : PrincipalBundle G p) : IsOpenQuotientMap p where
  surjective b := by
    obtain ⟨t, ht, _⟩ := P.chart b
    exact ⟨t.invFun (b, 1), t.proj_symm_apply' ht⟩
  continuous := p.continuous
  isOpenMap := IsOpenMap.of_nhds_le fun x => by
    obtain ⟨t, ht, _⟩ := P.chart (p x)
    exact (t.map_proj_nhds (t.mem_source.mpr ht)).ge

private theorem bundle_base_t2 [T2Space E] [CompactSpace G] [ContinuousSMul Gᵐᵒᵖ E]
    (P : PrincipalBundle G p) : T2Space B := by
  apply (t2Space_iff_of_isOpenQuotientMap (bundle_open_quotient P)).mpr
  have hc : IsClosed {z : (E × E) × Gᵐᵒᵖ | z.2 • z.1.1 = z.1.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hp := (isClosedMap_fst_of_compactSpace (X := E × E) (Y := Gᵐᵒᵖ)) _ hc
  convert hp using 1
  ext z
  constructor
  · intro hz
    obtain ⟨g, hg⟩ := same_fiber_smul P (show p z.1 = p z.2 from hz)
    exact ⟨(z, MulOpposite.op g), hg, rfl⟩
  · rintro ⟨⟨w, g⟩, hg, rfl⟩
    change g • w.1 = w.2 at hg
    change p w.1 = p w.2
    rw [← hg, P.smul_proj]

private theorem chart_lift_smul {t : Bundle.Trivialization G p} (ht : IsEquivariantTrivialization t)
    {x : E} {b : B} (hx : p x ∈ t.baseSet) (hb : b ∈ t.baseSet) (g : Gᵐᵒᵖ) :
    t.lift (g • x) b = g • t.lift x b := by
  obtain ⟨g, rfl⟩ := MulOpposite.op_surjective g
  unfold Bundle.Trivialization.lift
  rw [chart_coord_smul ht hx, ht _ hb]

end Charts

section Isomorphism

variable {G B E₁ E₂ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace B] [TopologicalSpace E₁] [TopologicalSpace E₂]
  [MulAction Gᵐᵒᵖ E₁] [ContinuousSMul Gᵐᵒᵖ E₁] [MulAction Gᵐᵒᵖ E₂]
  {p₁ : C(E₁, B)} {p₂ : C(E₂, B)}

private theorem equivariant_iso (P₁ : PrincipalBundle G p₁) (P₂ : PrincipalBundle G p₂)
    (h : C(E₁, E₂)) (hp : ∀ x, p₂ (h x) = p₁ x)
    (he : ∀ (g : Gᵐᵒᵖ) x, h (g • x) = g • h x) :
    ∃ e : E₁ ≃ₜ E₂, (∀ x, p₂ (e x) = p₁ x) ∧
      (∀ (g : Gᵐᵒᵖ) x, e (g • x) = g • e x) := by
  have hinj : Injective h := by
    intro x y hxy
    have hbase : p₁ x = p₁ y := by rw [← hp x, ← hp y, hxy]
    obtain ⟨g, hg⟩ := same_fiber_smul P₁ hbase
    have hfix : MulOpposite.op g • h x = h x := by rw [← he, hg, hxy]
    have hone : g = 1 := free_smul P₂ hfix
    simpa [hone] using hg
  have hsurj : Surjective h := by
    intro y
    obtain ⟨x, hx⟩ := (bundle_open_quotient P₁).surjective (p₂ y)
    obtain ⟨g, hg⟩ := same_fiber_smul P₂ ((hp x).trans hx)
    exact ⟨MulOpposite.op g • x, (he _ _).trans hg⟩
  let e := Equiv.ofBijective h ⟨hinj, hsurj⟩
  have hd (y : E₂) : h (e.symm y) = y := e.apply_symm_apply y
  have hinv : Continuous e.symm := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨t₁, ht₁, _⟩ := P₁.chart (p₂ y)
    obtain ⟨t₂, ht₂, he₂⟩ := P₂.chart (p₂ y)
    let section₁ := fun b : B => t₁.invFun (b, 1)
    let c := fun b : B => (t₂ (h (section₁ b))).2
    let localInv := fun z : E₂ =>
      MulOpposite.op ((c (p₂ z))⁻¹ * (t₂ z).2) • section₁ (p₂ z)
    have hsection : ContinuousAt section₁ (p₂ y) :=
      t₁.continuousAt_symm_prodMk_left ht₁
    have hsection_proj {b : B} (hb : b ∈ t₁.baseSet) : p₁ (section₁ b) = b :=
      t₁.proj_symm_apply' hb
    have hc : ContinuousAt c (p₂ y) := by
      have hx : h (section₁ (p₂ y)) ∈ t₂.source :=
        t₂.mem_source.mpr (by rw [hp, hsection_proj ht₁]; exact ht₂)
      have hh : ContinuousAt (fun b => h (section₁ b)) (p₂ y) :=
        h.continuous.continuousAt.comp' hsection
      exact (ContinuousAt.comp' (f := fun b => h (section₁ b)) (x := p₂ y)
        (t₂.toOpenPartialHomeomorph.continuousAt hx) hh).snd
    have hloc : ContinuousAt localInv y := by
      have ht₂c : ContinuousAt (fun z => (t₂ z).2) y :=
        (t₂.toOpenPartialHomeomorph.continuousAt (t₂.mem_source.mpr ht₂)).snd
      exact (MulOpposite.continuous_op.continuousAt.comp'
        ((hc.comp' p₂.continuous.continuousAt).inv.mul ht₂c)).smul
          (hsection.comp' p₂.continuous.continuousAt)
    refine hloc.congr ?_
    have hn : ∀ᶠ z in 𝓝 y, p₂ z ∈ t₁.baseSet ∩ t₂.baseSet :=
      p₂.continuous.continuousAt.preimage_mem_nhds
        ((t₁.open_baseSet.inter t₂.open_baseSet).mem_nhds ⟨ht₁, ht₂⟩)
    filter_upwards [hn] with z hz
    apply hinj
    rw [hd]
    have hs : p₂ (h (section₁ (p₂ z))) ∈ t₂.baseSet := by
      rw [hp, hsection_proj hz.1]
      exact hz.2
    have hcoord : (t₂ (h (localInv z))).2 = (t₂ z).2 := by
      change (t₂ (h (MulOpposite.op _ • section₁ (p₂ z)))).2 = _
      rw [he, chart_coord_smul he₂ hs]
      change c (p₂ z) * ((c (p₂ z))⁻¹ * (t₂ z).2) = _
      simp
    have hproj : p₂ (h (localInv z)) = p₂ z := by
      rw [hp]
      exact (P₁.smul_proj _ _).trans (hsection_proj hz.1)
    calc
      _ = t₂.invFun (p₂ (h (localInv z)), (t₂ (h (localInv z))).2) :=
        (t₂.symm_apply_mk_proj (t₂.mem_source.mpr (hproj.symm ▸ hz.2))).symm
      _ = z := by rw [hproj, hcoord]; exact t₂.symm_apply_mk_proj (t₂.mem_source.mpr hz.2)
  exact ⟨⟨e, h.continuous, hinv⟩, hp, he⟩

end Isomorphism

section Transport

variable {G B E₁ E₂ : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace B] [TopologicalSpace E₁] [TopologicalSpace E₂]
  [MulAction Gᵐᵒᵖ E₁] [MulAction Gᵐᵒᵖ E₂]

/-- A continuous equivariant map covering a prescribed map of bases. -/
private structure Lift (G : Type*) {B E₁ E₂ : Type*} [Group G]
    [TopologicalSpace B] [TopologicalSpace E₁] [TopologicalSpace E₂]
    [MulAction Gᵐᵒᵖ E₁] [MulAction Gᵐᵒᵖ E₂]
    (p₁ : C(E₁, B)) (p₂ : C(E₂, B)) (a : C(B, B)) where
  map : C(E₁, E₂)
  proj_eq : ∀ x, p₂ (map x) = a (p₁ x)
  equiv : ∀ (g : Gᵐᵒᵖ) x, map (g • x) = g • map x

variable {p₁ : C(E₁, B)} {p₂ : C(E₂, B)}

open Classical in
/-- Keep the current point where the base position is unchanged. Otherwise use the
same group coordinate in the chosen chart. -/
private noncomputable def movePoint (t : Bundle.Trivialization G p₂)
    {a b : C(B, B)} (k : Lift G p₁ p₂ a) (x : E₁) : E₂ :=
  if a (p₁ x) = b (p₁ x) then k.map x else t.lift (k.map x) (b (p₁ x))

private noncomputable def moveChart (P₁ : PrincipalBundle G p₁)
    (t : Bundle.Trivialization G p₂) (ht : IsEquivariantTrivialization t)
    {a b : C(B, B)} (k : Lift G p₁ p₂ a)
    (hm : ∀ z : B, (a z ∈ t.baseSet ∧ b z ∈ t.baseSet) ∨
      (∀ᶠ w in 𝓝 z, a w = b w)) : Lift G p₁ p₂ b where
  map := ⟨movePoint t (b := b) k, by
    apply continuous_iff_continuousAt.mpr
    intro x
    rcases hm (p₁ x) with ⟨ha, hb⟩ | heq
    · have hk : p₂ (k.map x) ∈ t.baseSet := by rw [k.proj_eq]; exact ha
      have hkc : ContinuousAt (fun y => (t (k.map y)).2) x :=
        ((t.toOpenPartialHomeomorph.continuousAt (t.mem_source.mpr hk)).comp'
          k.map.continuous.continuousAt).snd
      have hbc : ContinuousAt (fun y => b (p₁ y)) x :=
        b.continuous.continuousAt.comp' p₁.continuous.continuousAt
      have hct : ContinuousAt (fun y => t.lift (k.map y) (b (p₁ y))) x :=
        (t.toOpenPartialHomeomorph.continuousAt_symm (t.mem_target.mpr hb)).comp'
          (hbc.prodMk hkc)
      refine hct.congr ?_
      filter_upwards [p₁.continuous.continuousAt.preimage_mem_nhds
        ((t.open_baseSet.preimage a.continuous).mem_nhds ha)] with y hy
      classical
      unfold movePoint
      split
      · rename_i h
        rw [← h, ← k.proj_eq, t.lift_self]
        rw [k.proj_eq]
        exact hy
      · rfl
    · refine k.map.continuous.continuousAt.congr ?_
      filter_upwards [p₁.continuous.continuousAt.eventually heq] with y hy
      simp [movePoint, hy]⟩
  proj_eq x := by
    classical
    change p₂ (movePoint t (b := b) k x) = _
    unfold movePoint
    split
    · rename_i h
      exact (k.proj_eq x).trans h
    · rename_i h
      rcases hm (p₁ x) with ⟨_, hb⟩ | heq
      · exact t.proj_lift hb
      · exact (h heq.self_of_nhds).elim
  equiv g x := by
    classical
    change movePoint t (b := b) k (g • x) = g • movePoint t (b := b) k x
    unfold movePoint
    rw [P₁.smul_proj, k.equiv]
    split
    · rfl
    · rename_i h
      rcases hm (p₁ x) with ⟨ha, hb⟩ | heq
      · exact chart_lift_smul ht (by rw [k.proj_eq]; exact ha) hb g
      · exact (h heq.self_of_nhds).elim

private theorem moveChart_unchanged (P₁ : PrincipalBundle G p₁)
    (t : Bundle.Trivialization G p₂) (ht : IsEquivariantTrivialization t)
    {a b : C(B, B)} (k : Lift G p₁ p₂ a)
    (hm : ∀ z : B, (a z ∈ t.baseSet ∧ b z ∈ t.baseSet) ∨
      (∀ᶠ w in 𝓝 z, a w = b w))
    {x : E₁} (h : a (p₁ x) = b (p₁ x)) :
    (moveChart P₁ t ht k hm).map x = k.map x := by
  change movePoint t (b := b) k x = _
  simp [movePoint, h]

private def atTime (F : C(I × B, B)) (a : C(B, I)) : C(B, B) :=
  F.comp (a.prodMk (ContinuousMap.id B))

private theorem atTime_apply (F : C(I × B, B)) (a : C(B, I)) (z : B) :
    atTime F a z = F (a z, z) := rfl

private def clamped (a b : C(B, I)) (c : I) : C(B, I) :=
  ⟨fun z => max (a z) (min (b z) c), a.continuous.max (b.continuous.min continuous_const)⟩

private theorem clamped_apply (a b : C(B, I)) (c : I) (z : B) :
    clamped a b c z = max (a z) (min (b z) c) := rfl

/-- A finite subdivision and a chart for each interval, valid throughout one open base set. -/
private structure ChartSubdivision (G : Type*) {B E : Type*} [TopologicalSpace G]
    [TopologicalSpace B] [TopologicalSpace E] [Group G] [MulAction Gᵐᵒᵖ E]
    (p : C(E, B)) (F : C(I × B, B)) (U : Set B) where
  cuts : ℕ → I
  start : cuts 0 = 0
  stop : ℕ
  finish : cuts stop = 1
  mono : Monotone cuts
  chart : ℕ → Bundle.Trivialization G p
  rightChart : ∀ n, IsEquivariantTrivialization (chart n)
  covers : ∀ n t b, t ∈ Icc (cuts n) (cuts (n + 1)) → b ∈ U → F (t, b) ∈ (chart n).baseSet

private theorem exists_chart_subdivision (P₂ : PrincipalBundle G p₂) (F : C(I × B, B)) (z : B) :
    ∃ U : Set B, IsOpen U ∧ z ∈ U ∧ Nonempty (ChartSubdivision G p₂ F U) := by
  classical
  choose C hC hR using P₂.chart
  have hf : Continuous (fun t : I => F (t, z)) := by fun_prop
  obtain ⟨s, hzero, hmono, ⟨N, hN⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun b => (fun t : I => F (t, z)) ⁻¹' (C b).baseSet)
      (fun b => (C b).open_baseSet.preimage hf)
      (fun t _ => mem_iUnion.mpr ⟨F (t, z), hC (F (t, z))⟩)
  -- Use a finite intersection even though the subdivision is indexed by naturals.
  -- Every interval after the last cut is the singleton containing that cut.
  choose index hindex using hsub
  have tube (n : ℕ) :
      ∃ V : Set B, IsOpen V ∧ z ∈ V ∧
        ∀ t b, t ∈ Icc (s n) (s (n + 1)) → b ∈ V → F (t, b) ∈ (C (index n)).baseSet := by
    obtain ⟨W, V, _, hVo, hW, hz, hWV⟩ :=
      generalized_tube_lemma (isClosed_Icc.isCompact : IsCompact (Icc (s n) (s (n + 1))))
        (isCompact_singleton (x := z)) ((C (index n)).open_baseSet.preimage F.continuous) (by
          rintro ⟨t, b⟩ ⟨ht, hb⟩
          change b ∈ {z} at hb
          rw [mem_singleton_iff] at hb
          subst b
          exact hindex n ht)
    exact ⟨V, hVo, hz rfl, fun t b ht hb => hWV ⟨hW ht, hb⟩⟩
  choose V hVo hz hV using tube
  refine ⟨⋂ n ∈ Finset.range (N + 1), V n, isOpen_biInter_finset fun n _ => hVo n,
    mem_iInter₂.mpr fun n _ => hz n,
    ⟨⟨s, hzero, N, hN N le_rfl, hmono, fun n => C (index (min n N)), fun n => hR _, ?_⟩⟩⟩
  intro n t b ht hb
  have hv : b ∈ V (min n N) :=
    mem_iInter₂.mp hb _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right n N)))
  apply hV _ _ _ _ hv
  by_cases h : n ≤ N
  · simpa [min_eq_left h] using ht
  · have hNn : N ≤ n := (Nat.le_of_not_ge h)
    simpa [min_eq_right hNn, hN _ hNn, hN _ (by omega : N ≤ n + 1),
      hN N le_rfl, hN _ (by omega : N ≤ N + 1)] using ht

private theorem subdivision_step_domains {F : C(I × B, B)} {U : Set B} (r : ChartSubdivision G p₂ F U)
    (a b : C(B, I)) (hlocal : ∀ z ∉ U, ∀ᶠ w in 𝓝 z, a w = b w)
    (n : ℕ) (z : B) :
    (atTime F (clamped a b (r.cuts n)) z ∈ (r.chart n).baseSet ∧
      atTime F (clamped a b (r.cuts (n + 1))) z ∈ (r.chart n).baseSet) ∨
    (∀ᶠ w in 𝓝 z, atTime F (clamped a b (r.cuts n)) w =
      atTime F (clamped a b (r.cuts (n + 1))) w) := by
  have hcd : r.cuts n ≤ r.cuts (n + 1) := r.mono (Nat.le_succ n)
  by_cases hz : z ∈ U
  · by_cases hlow : b z < r.cuts n
    · right
      filter_upwards [b.continuous.continuousAt.eventually_lt continuousAt_const hlow] with w hw
      simp only [atTime_apply, clamped_apply, min_eq_left hw.le,
        min_eq_left (hw.le.trans hcd)]
    by_cases hhigh : r.cuts (n + 1) < a z
    · right
      filter_upwards [continuousAt_const.eventually_lt a.continuous.continuousAt hhigh] with w hw
      have h₁ : min (b w) (r.cuts n) ≤ a w := (min_le_right _ _).trans (hcd.trans hw.le)
      have h₂ : min (b w) (r.cuts (n + 1)) ≤ a w := (min_le_right _ _).trans hw.le
      simp only [atTime_apply, clamped_apply, max_eq_left h₁, max_eq_left h₂]
    left
    have h₁ : r.cuts n ≤ b z := le_of_not_gt hlow
    have h₂ : a z ≤ r.cuts (n + 1) := le_of_not_gt hhigh
    have hi {t : I} (h₃ : r.cuts n ≤ t) (h₄ : t ≤ r.cuts (n + 1)) :
        clamped a b t z ∈ Icc (r.cuts n) (r.cuts (n + 1)) := by
      rw [clamped_apply]
      exact ⟨(le_min h₁ h₃).trans (le_max_right _ _),
        max_le h₂ ((min_le_right _ _).trans h₄)⟩
    exact ⟨r.covers n _ z (hi le_rfl hcd) hz, r.covers n _ z (hi hcd le_rfl) hz⟩
  · right
    filter_upwards [hlocal z hz] with w hw
    rw [atTime_apply, atTime_apply, clamped_apply, clamped_apply, ← hw,
      max_eq_left (min_le_left _ _), max_eq_left (min_le_left _ _)]

/-- Advance between two continuous times, along a chart subdivision on the region
where the change is supported. -/
private noncomputable def transportSubdivision (P₁ : PrincipalBundle G p₁)
    {F : C(I × B, B)} {U : Set B} (r : ChartSubdivision G p₂ F U)
    (a b : C(B, I)) (hab : ∀ z, a z ≤ b z)
    (hlocal : ∀ z ∉ U, ∀ᶠ w in 𝓝 z, a w = b w)
    (k : Lift G p₁ p₂ (atTime F a)) :
    {l : Lift G p₁ p₂ (atTime F b) // ∀ x, a (p₁ x) = b (p₁ x) → l.map x = k.map x} := by
  let initial : Lift G p₁ p₂ (atTime F (clamped a b (r.cuts 0))) :=
    ⟨k.map, fun x => by
      have ha : (0 : I) ≤ a (p₁ x) := (a (p₁ x)).property.1
      have hb : (0 : I) ≤ b (p₁ x) := (b (p₁ x)).property.1
      rw [atTime_apply, clamped_apply, r.start, min_eq_right hb, max_eq_left ha]
      exact k.proj_eq x, k.equiv⟩
  let stage := Nat.rec (motive := fun n => Lift G p₁ p₂ (atTime F (clamped a b (r.cuts n))))
    initial (fun n l => moveChart P₁ (r.chart n) (r.rightChart n) l
      (subdivision_step_domains r a b hlocal n))
  refine ⟨⟨(stage r.stop).map, fun x => ?_, (stage r.stop).equiv⟩, ?_⟩
  · have hb : b (p₁ x) ≤ (1 : I) := (b (p₁ x)).property.2
    calc
      _ = F (clamped a b (r.cuts r.stop) (p₁ x), p₁ x) := (stage r.stop).proj_eq x
      _ = _ := by rw [atTime_apply, clamped_apply, r.finish, min_eq_left hb, max_eq_right (hab _)]
  · intro x hx
    have stable (n : ℕ) : (stage n).map x = k.map x := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change (moveChart P₁ (r.chart n) (r.rightChart n) (stage n)
          (subdivision_step_domains r a b hlocal n)).map x = _
        apply Eq.trans (moveChart_unchanged P₁ (r.chart n) (r.rightChart n) (stage n) _ ?_) ih
        rw [atTime_apply, atTime_apply, clamped_apply, clamped_apply, ← hx,
          max_eq_left (min_le_left _ _), max_eq_left (min_le_left _ _)]
    exact stable r.stop

private def bumpTime (ρ : BumpCovering ℕ B (univ : Set B)) (n : ℕ) : C(B, I) :=
  ⟨fun z => ⟨ρ n z, ρ.nonneg n z, ρ.le_one n z⟩, (ρ n).continuous.subtype_mk _⟩

private def timeAfter (ρ : BumpCovering ℕ B (univ : Set B)) : ℕ → C(B, I)
  | 0 => ContinuousMap.const B 0
  | n + 1 => ⟨fun z => max (timeAfter ρ n z) (bumpTime ρ n z),
      (timeAfter ρ n).continuous.max (bumpTime ρ n).continuous⟩

private theorem timeAfter_succ (ρ : BumpCovering ℕ B (univ : Set B)) (n : ℕ) (z : B) :
    timeAfter ρ (n + 1) z = max (timeAfter ρ n z) (bumpTime ρ n z) := rfl

private theorem timeAfter_eq_of_zero (ρ : BumpCovering ℕ B (univ : Set B)) (n : ℕ) {z : B}
    (hz : ρ n z = 0) : timeAfter ρ n z = timeAfter ρ (n + 1) z := by
  rw [timeAfter_succ, max_eq_left]
  exact (show bumpTime ρ n z = 0 from Subtype.ext hz).le.trans bot_le

private theorem bump_eventually_zero (ρ : BumpCovering ℕ B (univ : Set B)) (z : B) :
    ∃ N : ℕ, ∀ᶠ w in 𝓝 z, ∀ n ≥ N, ρ n w = 0 := by
  obtain ⟨s, hs⟩ := ρ.locallyFinite.exists_finset_support z
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  refine ⟨N, ?_⟩
  filter_upwards [hs] with w hw n hn
  by_contra hz
  exact (not_lt_of_ge hn) (Finset.mem_range.mp (hN (hw hz)))

private theorem timeAfter_eq_one (ρ : BumpCovering ℕ B (univ : Set B)) {z : B} {N : ℕ}
    (hN : ∀ n ≥ N, ρ n z = 0) : timeAfter ρ N z = 1 := by
  let i := ρ.ind z (mem_univ z)
  have hi : ρ i z = 1 := ρ.ind_apply z (mem_univ z)
  have hiN : i < N := by
    by_contra hn
    have he := hN i (le_of_not_gt hn)
    rw [hi] at he
    exact one_ne_zero he
  have hmono : Monotone (fun n => timeAfter ρ n z) :=
    monotone_nat_of_le_succ fun n => by rw [timeAfter_succ]; exact le_max_left _ _
  have hiTop : bumpTime ρ i z = 1 := Subtype.ext hi
  apply le_antisymm le_top
  calc
    1 = bumpTime ρ i z := hiTop.symm
    _ ≤ timeAfter ρ (i + 1) z := by rw [timeAfter_succ]; exact le_max_right _ _
    _ ≤ timeAfter ρ N z := hmono hiN

/-- Extend the lifted map through the homotopy by successively taking the maximum
of the current time and a bump function supported in one subdivision domain.
Near each base point only finitely many steps can move the lift. -/
private theorem lift_along [Nonempty B] [LindelofSpace B] [NormalSpace B] [ParacompactSpace B]
    (P₁ : PrincipalBundle G p₁) (P₂ : PrincipalBundle G p₂)
    (F : C(I × B, B)) (k : Lift G p₁ p₂ (atTime F (ContinuousMap.const B 0))) :
    Nonempty (Lift G p₁ p₂ (atTime F (ContinuousMap.const B 1))) := by
  classical
  choose U hU hmem hsubdivision using exists_chart_subdivision P₂ F
  obtain ⟨idx, hcover⟩ := isLindelof_univ.indexed_countable_subcover U hU
    (fun z _ => mem_iUnion.mpr ⟨z, hmem z⟩)
  obtain ⟨ρ, hρ⟩ := BumpCovering.exists_isSubordinate isClosed_univ
    (fun i : ℕ => U (idx i)) (fun i => hU (idx i)) hcover
  let subdivision (n : ℕ) := (hsubdivision (idx n)).some
  have advance (n : ℕ) (z : B) : timeAfter ρ n z ≤ timeAfter ρ (n + 1) z := by
    rw [timeAfter_succ]
    exact le_max_left _ _
  have agree (n : ℕ) (z : B) (hz : z ∉ U (idx n)) :
      ∀ᶠ w in 𝓝 z, timeAfter ρ n w = timeAfter ρ (n + 1) w := by
    have hc : z ∈ (tsupport (ρ n))ᶜ := fun h => hz (hρ n h)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with w hw
    apply timeAfter_eq_of_zero
    by_contra h
    exact hw (subset_closure h)
  let step (n : ℕ) (l : Lift G p₁ p₂ (atTime F (timeAfter ρ n))) :=
    transportSubdivision P₁ (subdivision n) _ _ (advance n) (agree n) l
  let stage := Nat.rec (motive := fun n => Lift G p₁ p₂ (atTime F (timeAfter ρ n)))
    k (fun n l => (step n l).val)
  have stage_eq {N : ℕ} {x : E₁} (hz : ∀ n ≥ N, ρ n (p₁ x) = 0) {m : ℕ}
      (hm : N ≤ m) : (stage m).map x = (stage N).map x := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      exact ((step m (stage m)).property x (timeAfter_eq_of_zero ρ m (hz m hm))).trans ih
  choose N hN using bump_eventually_zero ρ
  let result (x : E₁) := (stage (N (p₁ x))).map x
  have locally_stage {m : ℕ} {x : E₁} (hz : ∀ n ≥ m, ρ n (p₁ x) = 0) :
      (stage m).map x = result x := by
    have ha := stage_eq hz (m := max m (N (p₁ x))) (le_max_left _ _)
    have hb := stage_eq (hN (p₁ x)).self_of_nhds (m := max m (N (p₁ x))) (le_max_right _ _)
    exact ha.symm.trans hb
  refine ⟨⟨⟨result, ?_⟩, ?_, ?_⟩⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    refine (stage (N (p₁ x))).map.continuous.continuousAt.congr ?_
    filter_upwards [p₁.continuous.continuousAt.eventually (hN (p₁ x))] with y hy
    exact locally_stage hy
  · intro x
    calc
      _ = F (timeAfter ρ (N (p₁ x)) (p₁ x), p₁ x) := (stage (N (p₁ x))).proj_eq x
      _ = _ := by
        rw [atTime_apply, timeAfter_eq_one ρ (hN (p₁ x)).self_of_nhds]
        rfl
  · intro g x
    change result (g • x) = g • result x
    unfold result
    rw [P₁.smul_proj, (stage (N (p₁ x))).equiv]

end Transport

end OMA.S_mo_459722

open OMA.S_mo_459722 in
theorem OMA.solution : type_of% @OMA.S_mo_459722.main := by
  intro G B E₁ E₂ d n₁ n₂
    _ _ _ _ _ _ _ _
    _ _ _ _ _
    _ _ _ _ _
    _ _ _ _
    p₁ p₂ P₁ P₂ h f he hp _ hom
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
  have : Nonempty B := Nonempty.map p₁ inferInstance
  have quotient := bundle_open_quotient P₁
  have : T2Space B := bundle_base_t2 P₁
  have : SecondCountableTopology B :=
    quotient.isQuotientMap.secondCountableTopology quotient.isOpenMap
  have : LocallyCompactSpace E₁ := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n₁)) E₁
  have : WeaklyLocallyCompactSpace B := quotient.weaklyLocallyCompactSpace
  obtain ⟨F⟩ := hom
  have k : Lift G p₁ p₂ (atTime F.toContinuousMap (ContinuousMap.const B 0)) := by
    refine ⟨h, fun x => ?_, he⟩
    rw [atTime_apply]
    exact (hp x).trans (F.apply_zero _).symm
  obtain ⟨l⟩ := lift_along P₁ P₂ F.toContinuousMap k
  apply equivariant_iso P₁ P₂ l.map _ l.equiv
  intro x
  rw [l.proj_eq, atTime_apply]
  exact F.apply_one _
