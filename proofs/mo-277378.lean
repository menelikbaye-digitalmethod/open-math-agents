import OMAStatements.S_mo_277378

/- Crux. For every quiver V, every source s of V, every commutative ring R,
and every R-module M, there is a short exact sequence of representations
  0 → ⨁ (a : Σ t : V, s ⟶ t), L_{a.1}(M) → L_s(M) → U_s(M) → 0.
Here L_t is the left adjoint of evaluation at t and U_s is the right adjoint
of evaluation at s. The first map sends a summand indexed by a path p
from a.1 to w to the summand indexed by a followed by p. The second map
is the mate of the map (L_s M)(s) → M that is the identity on the trivial
path. At w ≠ s every path from s has a unique first arrow, and at w = s
the trivial path is the only path. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open OMA.S_mo_277378

universe u v r m

namespace OMA.Mo277378

noncomputable section

variable {V : Type u} [Quiver.{v} V]

private abbrev Out (s : V) := Σ t : V, s ⟶ t

private lemma eq_of_path_to_source {s w : V} (hs : IsSource s) (p : Quiver.Path w s) :
    w = s := by
  cases p with
  | nil => rfl
  | cons p a => exact ((hs _).false a).elim

private lemma path_to_source_eq_nil {s : V} (hs : IsSource s) (p : Quiver.Path s s) :
    p = .nil := by
  cases p with
  | nil => rfl
  | cons p a => exact ((hs _).false a).elim

private def splitFirst {s : V} : {w : V} → Quiver.Path s w →
    (PLift (s = w)) ⊕ (Σ a : Out s, Quiver.Path a.1 w)
  | _, .nil => .inl ⟨rfl⟩
  | w, .cons p b =>
    match splitFirst p with
    | .inl ⟨h⟩ => .inr ⟨⟨w, h.symm ▸ b⟩, .nil⟩
    | .inr ⟨a, q⟩ => .inr ⟨a, q.cons b⟩

private lemma splitFirst_prefix {s t w : V} (a : s ⟶ t) (p : Quiver.Path t w) :
    splitFirst (a.toPath.comp p) = .inr ⟨⟨t, a⟩, p⟩ := by
  induction p with
  | nil => rfl
  | cons p b ih =>
    rw [Quiver.Path.comp_cons, splitFirst, ih]

private def prepend {s w : V} (p : Σ a : Out s, Quiver.Path a.1 w) :
    Quiver.Path s w := p.1.2.toPath.comp p.2

private lemma prefix_bijective {s w : V} (hw : w ≠ s) :
    Function.Bijective (prepend (s := s) (w := w)) := by
  constructor
  · rintro ⟨⟨i, a⟩, p⟩ ⟨⟨j, b⟩, q⟩ h
    have h' := congrArg (splitFirst (s := s) (w := w)) h
    apply Sum.inr.inj
    simpa only [prepend, splitFirst_prefix] using h'
  · intro p
    have hp : p.length ≠ 0 := fun h => hw (p.eq_of_length_zero h).symm
    obtain ⟨i, a, q, h, _⟩ := (p.length_ne_zero_iff_eq_comp).1 hp
    exact ⟨⟨⟨i, a⟩, q⟩, h.symm⟩

private lemma path_vertices_nodup
    (ha : ∀ w : V, ∀ p : Quiver.Path w w, p.length = 0)
    {a b : V} (p : Quiver.Path a b) : p.vertices.Nodup := by
  induction p with
  | nil => simp
  | @cons b c p e ih =>
    rw [Quiver.Path.vertices_cons, List.nodup_concat]
    refine ⟨?_, ih⟩
    intro h
    obtain ⟨_, q, _⟩ := p.exists_eq_comp_of_mem_vertices h
    exact Nat.succ_ne_zero _ (ha c (q.cons e))

private lemma finite_bounded_paths [Finite V] [∀ i j : V, Finite (i ⟶ j)] (n : ℕ) :
    ∀ i j : V, Finite (Quiver.Path.BoundedPaths i j n) := by
  induction n with
  | zero =>
    intro i j
    exact Finite.of_subsingleton
  | succ n ih =>
    intro i j
    letI (t : V) : Finite (Quiver.Path.BoundedPaths i t n) := ih i t
    let f : PLift (i = j) ⊕ (Σ t : V, Quiver.Path.BoundedPaths i t n × (t ⟶ j)) →
        Quiver.Path.BoundedPaths i j (n + 1) :=
      fun x => match x with
      | .inl ⟨h⟩ => ⟨h ▸ Quiver.Path.nil, by subst j; exact Nat.zero_le _⟩
      | .inr ⟨_, p, e⟩ => ⟨p.1.cons e, Nat.succ_le_succ p.2⟩
    refine Finite.of_surjective f ?_
    rintro ⟨p, hp⟩
    cases p with
    | nil => exact ⟨.inl ⟨rfl⟩, rfl⟩
    | cons p e => exact ⟨.inr ⟨_, ⟨p, Nat.le_of_succ_le_succ hp⟩, e⟩, rfl⟩

private lemma finite_paths [Finite V] [∀ i j : V, Finite (i ⟶ j)]
    (ha : ∀ w : V, ∀ p : Quiver.Path w w, p.length = 0)
    (i j : V) : Finite (Quiver.Path i j) := by
  letI := Fintype.ofFinite V
  letI := finite_bounded_paths (Fintype.card V) i j
  let f (p : Quiver.Path i j) : Quiver.Path.BoundedPaths i j (Fintype.card V) :=
    ⟨p, Nat.le_of_succ_le (by
      simpa only [Quiver.Path.vertices_length] using (path_vertices_nodup ha p).length_le_card)⟩
  exact Finite.of_injective f (fun _ _ h => congrArg Subtype.val h)

variable (D : Type*) [Category* D] [Abelian D]
  [HasCoproducts.{max u v} D] [HasProducts.{max u v} D]

private abbrev ev (s : V) := (evaluation (Paths V) D).obj ((Paths.of V).obj s)

private abbrev L (s : V) := evaluationLeftAdjoint D ((Paths.of V).obj s)

private abbrev U (s : V) := evaluationRightAdjoint D ((Paths.of V).obj s)

private def prefixNat {s t : V} (a : s ⟶ t) (M : D) :
    (L D t).obj M ⟶ (L D s).obj M where
  app w := Sigma.desc (fun p => Sigma.ι (fun _ : (Paths.of V).obj s ⟶ w => M)
    ((Paths.of V).map a ≫ p))
  naturality i j f := by
    apply Sigma.hom_ext
    intro p
    let S := (Paths.of V).obj s
    let T := (Paths.of V).obj t
    let a' : S ⟶ T := (Paths.of V).map a
    let I (b c : Paths V) := fun _ : b ⟶ c => M
    change Sigma.ι (I T i) p ≫
        (Sigma.desc (fun q : T ⟶ i => Sigma.ι (I T j) (q ≫ f)) ≫
          Sigma.desc (fun q : T ⟶ j => Sigma.ι (I S j) (a' ≫ q))) =
      Sigma.ι (I T i) p ≫
        (Sigma.desc (fun q : T ⟶ i => Sigma.ι (I S i) (a' ≫ q)) ≫
          Sigma.desc (fun q : S ⟶ i => Sigma.ι (I S j) (q ≫ f)))
    simp only [Sigma.ι_desc_assoc, Sigma.ι_desc]
    exact congrArg (β := M ⟶ (∐ fun _ : S ⟶ j => M))
      (fun q : S ⟶ j => Sigma.ι (fun _ : S ⟶ j => M) q)
      (Category.assoc a' p f).symm

private lemma prefixNat_ι {s t : V} (a : s ⟶ t) (M : D) (w : Paths V)
    (p : (Paths.of V).obj t ⟶ w) :
    Sigma.ι (fun _ : (Paths.of V).obj t ⟶ w => M) p ≫ (prefixNat D a M).app w =
      Sigma.ι (fun _ : (Paths.of V).obj s ⟶ w => M) ((Paths.of V).map a ≫ p) := by
  exact Sigma.ι_desc _ _

private def sourceInclusion (s : V) (M : D) :
    (∐ fun a : Out s => (L D a.1).obj M) ⟶ (L D s).obj M :=
  Sigma.desc (fun a : Out s => prefixNat D a.2 M)

private abbrev toSource (s : V) (T : Paths V ⥤ D) :=
  (evaluationAdjunctionLeft D ((Paths.of V).obj s)).unit.app T

private def sourceFold (s : V) (M : D) : (ev D s).obj ((L D s).obj M) ⟶ M :=
  Sigma.desc (fun _ : (Paths.of V).obj s ⟶ (Paths.of V).obj s => 𝟙 M)

private def sourceProjection (s : V) (M : D) : (L D s).obj M ⟶ (U D s).obj M :=
  toSource D s ((L D s).obj M) ≫ (U D s).map (sourceFold D s M)

private lemma appSigma_hom_ext {J : Type (max u v)} (f : J → Paths V ⥤ D)
    (w : V) {Y : D} {a b : (∐ f).obj ((Paths.of V).obj w) ⟶ Y}
    (h : ∀ j, (Sigma.ι f j).app ((Paths.of V).obj w) ≫ a =
      (Sigma.ι f j).app ((Paths.of V).obj w) ≫ b) : a = b := by
  have hc : IsIso (sigmaComparison (ev D w) f) := inferInstance
  apply (cancel_epi (sigmaComparison (ev D w) f)).mp
  apply Sigma.hom_ext
  intro j
  rw [ι_comp_sigmaComparison_assoc, ι_comp_sigmaComparison_assoc]
  exact h j

private lemma rightSourceZero (s : V) (hs : IsSource s) (M : D) (w : V) (hw : w ≠ s) :
    IsZero (((U D s).obj M).obj ((Paths.of V).obj w)) := by
  haveI : IsEmpty ((Paths.of V).obj w ⟶ (Paths.of V).obj s) :=
    ⟨fun p => hw (eq_of_path_to_source hs p)⟩
  apply (IsZero.iff_id_eq_zero _).2
  change 𝟙 (∏ᶜ fun _ : (Paths.of V).obj w ⟶ (Paths.of V).obj s => M) = 0
  apply Pi.hom_ext
  intro p
  exact isEmptyElim p

private lemma leftSourceZero (s : V) (hs : IsSource s) (M : D) :
    IsZero ((∐ fun a : Out s => (L D a.1).obj M).obj ((Paths.of V).obj s)) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply appSigma_hom_ext D _ s
  intro a
  apply Sigma.hom_ext
  intro p
  exact ((hs s).false (Eq.mp (congrArg (fun x : V => s ⟶ x)
    (eq_of_path_to_source hs p)) a.2)).elim

private def sourceLoopUnique (s : V) (hs : IsSource s) :
    Unique ((Paths.of V).obj s ⟶ (Paths.of V).obj s) where
  default := 𝟙 _
  uniq p := path_to_source_eq_nil hs p

private lemma toSource_iso (s : V) (hs : IsSource s) (T : Paths V ⥤ D) :
    IsIso ((toSource D s T).app ((Paths.of V).obj s)) := by
  let w := (Paths.of V).obj s
  letI := sourceLoopUnique s hs
  let e := productUniqueIso (fun _ : w ⟶ w => T.obj w)
  have he : (toSource D s T).app w = e.inv := by
    apply Pi.hom_ext
    intro p
    change Pi.lift (fun q : w ⟶ w => T.map q ≫ 𝟙 (T.obj w)) ≫ Pi.π _ p =
      e.inv ≫ Pi.π _ p
    have hp : p = 𝟙 w := path_to_source_eq_nil hs p
    subst p
    simp [e, sourceLoopUnique]
  exact he.symm ▸ e.isIso_inv

private lemma sourceProjection_iso (s : V) (hs : IsSource s) (M : D) :
    IsIso ((sourceProjection D s M).app ((Paths.of V).obj s)) := by
  let w := (Paths.of V).obj s
  letI := sourceLoopUnique s hs
  let e := coproductUniqueIso (fun _ : w ⟶ w => M)
  have he : e.hom = sourceFold D s M := by
    apply Sigma.hom_ext
    intro p
    change Sigma.ι _ p ≫ e.hom = Sigma.ι _ p ≫ Sigma.desc (fun _ : w ⟶ w => 𝟙 M)
    simp [e]
  letI : IsIso (sourceFold D s M) := he ▸ e.isIso_hom
  letI : IsIso ((toSource D s ((L D s).obj M)).app w) := toSource_iso D s hs _
  change IsIso ((toSource D s ((L D s).obj M)).app w ≫
    ((U D s).map (sourceFold D s M)).app w)
  letI : IsIso (((U D s).map (sourceFold D s M)).app w) :=
    (ev D s).map_isIso ((U D s).map (sourceFold D s M))
  infer_instance

private lemma sourceInclusion_iso (s : V) (M : D) (w : V) (hw : w ≠ s) :
    IsIso ((sourceInclusion D s M).app ((Paths.of V).obj w)) := by
  classical
  let P := Σ a : Out s, (Paths.of V).obj a.1 ⟶ (Paths.of V).obj w
  let e : P ≃ ((Paths.of V).obj s ⟶ (Paths.of V).obj w) :=
    Equiv.ofBijective _ (prefix_bijective hw)
  let j := (Paths.of V).obj w
  let I (t : V) := fun _ : (Paths.of V).obj t ⟶ j => M
  let F (a : Out s) := (L D a.1).obj M
  let ι (a : Out s) : (∐ I a.1) ⟶ (∐ F).obj j := (Sigma.ι F a).app j
  let f : (∐ F).obj j ⟶ ∐ I s := (sourceInclusion D s M).app j
  let g (p : P) : M ⟶ (∐ F).obj j := Sigma.ι (I p.1.1) p.2 ≫ ι p.1
  have hι (a : Out s) : ι a ≫ f = (prefixNat D a.2 M).app j :=
    congrArg (fun k : F a ⟶ (L D s).obj M => k.app j)
      (Sigma.ι_desc (fun a : Out s => prefixNat D a.2 M) a)
  have fac (p : P) : g p ≫ f = Sigma.ι (I s) (e p) := by
    change (Sigma.ι (I p.1.1) p.2 ≫ ι p.1) ≫ f = _
    calc
      _ = Sigma.ι (I p.1.1) p.2 ≫ (ι p.1 ≫ f) := Category.assoc _ _ _
      _ = _ := congrArg (fun k => Sigma.ι (I p.1.1) p.2 ≫ k) (hι p.1) |>.trans
        (prefixNat_ι D p.1.2 M j p.2)
  let k : (∐ I s) ⟶ (∐ F).obj j := Sigma.desc (fun p => g (e.symm p))
  refine ⟨⟨k, ?_, ?_⟩⟩
  · apply appSigma_hom_ext D _ w
    intro a
    apply Sigma.hom_ext
    intro p
    change Sigma.ι (I a.1) p ≫ (ι a ≫ (f ≫ k)) = Sigma.ι (I a.1) p ≫ (ι a ≫ 𝟙 _)
    have h : (g ⟨a, p⟩ ≫ f) ≫ k = g ⟨a, p⟩ := by
      rw [fac]
      change Sigma.ι (I s) (e ⟨a, p⟩) ≫ Sigma.desc (fun q => g (e.symm q)) = _
      rw [Sigma.ι_desc, e.symm_apply_apply]
    simpa only [g, Category.assoc, Category.comp_id] using h
  · apply Sigma.hom_ext
    intro p
    change Sigma.ι (I s) p ≫ (Sigma.desc (fun q => g (e.symm q)) ≫ f) =
      Sigma.ι (I s) p ≫ 𝟙 (∐ I s)
    rw [Sigma.ι_desc_assoc, fac, e.apply_symm_apply, Category.comp_id]

private def sourceComplex (s : V) (hs : IsSource s) (M : D) :
    ShortComplex (Paths V ⥤ D) :=
  ShortComplex.mk (sourceInclusion D s M) (sourceProjection D s M) (by
    apply NatTrans.ext
    funext w
    change _ ≫ _ = 0
    by_cases h : w = (Paths.of V).obj s
    · subst w
      exact (leftSourceZero D s hs M).eq_of_src _ _
    · exact (rightSourceZero D s hs M w h).eq_of_tgt _ _)

private lemma shortExact_pointwise {S : ShortComplex (Paths V ⥤ D)}
    (h : ∀ w : V, (S.map (ev D w)).ShortExact) : S.ShortExact where
  mono_f := @NatTrans.mono_of_mono_app _ _ _ _ _ _ S.f (fun w => (h w).mono_f)
  epi_g := @NatTrans.epi_of_epi_app _ _ _ _ _ _ S.g (fun w => (h w).epi_g)
  exact := by
    rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
    intro w
    exact ((ShortComplex.exact_iff_isZero_homology _).1 (h w).exact).of_iso
      (S.mapHomologyIso (ev D w)).symm

private lemma sourceComplex_exact (s : V) (hs : IsSource s) (M : D) :
    (sourceComplex D s hs M).ShortExact := by
  classical
  apply shortExact_pointwise D
  intro w
  let S := (sourceComplex D s hs M).map (ev D w)
  change S.ShortExact
  by_cases h : w = s
  · subst w
    have hf : IsZero S.X₁ := leftSourceZero D s hs M
    haveI : IsIso S.g := sourceProjection_iso D s hs M
    exact { exact := (S.exact_iff_mono (hf.eq_of_src _ _)).2 inferInstance
            mono_f := hf.mono _
            epi_g := inferInstance }
  · have hg : IsZero S.X₃ := rightSourceZero D s hs M w h
    haveI : IsIso S.f := sourceInclusion_iso D s M w h
    exact { exact := (S.exact_iff_epi (hg.eq_of_tgt _ _)).2 inferInstance
            mono_f := inferInstance
            epi_g := hg.epi _ }

private instance leftIsLeftAdjoint (j : V) : (L D j).IsLeftAdjoint :=
  (evaluationAdjunctionRight D ((Paths.of V).obj j)).isLeftAdjoint

private instance rightIsRightAdjoint (s : V) : (U D s).IsRightAdjoint :=
  (evaluationAdjunctionLeft D ((Paths.of V).obj s)).isRightAdjoint

private instance leftPreservesFiniteLimits [∀ i j : Paths V, Finite (i ⟶ j)] (j : V) :
    PreservesFiniteLimits (L D j) := by
  apply preservesFiniteLimits_of_evaluation
  intro w
  let J := Discrete ((Paths.of V).obj j ⟶ w)
  let F : D ⥤ J ⥤ D := Functor.const J
  let G : (J ⥤ D) ⥤ D := colim
  have hG : PreservesFiniteLimits G := by
    letI := HasFiniteBiproducts.of_hasFiniteProducts (C := D)
    change PreservesFiniteLimits (colim : (Discrete ((Paths.of V).obj j ⟶ w) ⥤ D) ⥤ D)
    infer_instance
  let e : F ⋙ G ≅ L D j ⋙ (evaluation (Paths V) D).obj w :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro M N f
      change G.map (F.map f) ≫ 𝟙 _ = 𝟙 _ ≫
        Sigma.desc (fun p : (Paths.of V).obj j ⟶ w => f ≫ Sigma.ι (fun _ => N) p)
      rw [Category.comp_id, Category.id_comp]
      rfl)
  letI := comp_preservesFiniteLimits F G
  exact preservesFiniteLimits_of_natIso e

private instance rightPreservesFiniteColimits [∀ i j : Paths V, Finite (i ⟶ j)] (s : V) :
    PreservesFiniteColimits (U D s) := by
  apply preservesFiniteColimits_of_evaluation
  intro w
  let J := Discrete (w ⟶ (Paths.of V).obj s)
  let F : D ⥤ J ⥤ D := Functor.const J
  let G : (J ⥤ D) ⥤ D := lim
  have hG : PreservesFiniteColimits G := by
    letI := HasFiniteBiproducts.of_hasFiniteProducts (C := D)
    change PreservesFiniteColimits (lim : (Discrete (w ⟶ (Paths.of V).obj s) ⥤ D) ⥤ D)
    infer_instance
  let e : F ⋙ G ≅ U D s ⋙ (evaluation (Paths V) D).obj w :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro M N f
      change G.map (F.map f) ≫ 𝟙 _ = 𝟙 _ ≫
        Pi.lift (fun p : w ⟶ (Paths.of V).obj s => Pi.π (fun _ => M) p ≫ f)
      rw [Category.comp_id, Category.id_comp]
      rfl)
  letI := comp_preservesFiniteColimits F G
  exact preservesFiniteColimits_of_natIso e

private instance leftAdditive [∀ i j : Paths V, Finite (i ⟶ j)] (j : V) :
    (L D j).Additive :=
  (L D j).additive_of_preserves_binary_products

private instance rightAdditive (s : V) : (U D s).Additive :=
  (U D s).additive_of_preserves_binary_products

section DerivedAdjunction

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]

private def cochainAdjunction (adj : F ⊣ G) :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⊣
      G.mapHomologicalComplex (ComplexShape.up ℤ) :=
  Adjunction.mkOfUnitCounit {
    unit := {
      app K := {
        f i := adj.unit.app (K.X i)
        comm' i j _ := (adj.unit.naturality (K.d i j)).symm }
      naturality K K' f := by
        apply HomologicalComplex.hom_ext
        intro i
        exact adj.unit.naturality (f.f i) }
    counit := {
      app K := {
        f i := adj.counit.app (K.X i)
        comm' i j _ := (adj.counit.naturality (K.d i j)).symm }
      naturality K K' f := by
        apply HomologicalComplex.hom_ext
        intro i
        exact adj.counit.naturality (f.f i) }
    left_triangle := by
      apply NatTrans.ext
      funext K
      apply HomologicalComplex.hom_ext
      intro i
      change F.map (adj.unit.app (K.X i)) ≫ (𝟙 _ ≫
        adj.counit.app (F.obj (K.X i))) = 𝟙 _
      rw [Category.id_comp]
      exact adj.left_triangle_components _
    right_triangle := by
      apply NatTrans.ext
      funext K
      apply HomologicalComplex.hom_ext
      intro i
      change adj.unit.app (G.obj (K.X i)) ≫ (𝟙 _ ≫
        G.map (adj.counit.app (K.X i))) = 𝟙 _
      rw [Category.id_comp]
      exact adj.right_triangle_components _ }

private def extAdjunction (adj : F ⊣ G)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [HasExt A] [HasExt B] (X : A) (Y : B) (n : ℕ) :
    Ext (F.obj X) Y n ≃ Ext X (G.obj Y) n := by
  letI := HasDerivedCategory.standard A
  letI := HasDerivedCategory.standard B
  let c := ComplexShape.up ℤ
  letI : CatCommSq (F.mapHomologicalComplex c) (DerivedCategory.Q (C := A))
      (DerivedCategory.Q (C := B)) F.mapDerivedCategory :=
    ⟨F.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (G.mapHomologicalComplex c) (DerivedCategory.Q (C := B))
      (DerivedCategory.Q (C := A)) G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  let a := (cochainAdjunction adj).localization
    (DerivedCategory.Q (C := A)) (HomologicalComplex.quasiIso A c)
    (DerivedCategory.Q (C := B)) (HomologicalComplex.quasiIso B c)
    F.mapDerivedCategory G.mapDerivedCategory
  let x := (DerivedCategory.singleFunctor A 0).obj X
  let y := (DerivedCategory.singleFunctor B 0).obj Y
  let k : ℤ := n
  exact Ext.homEquiv.trans
    ((Iso.homCongr ((F.mapDerivedCategorySingleFunctor 0).app X).symm
      (Iso.refl (y⟦k⟧))).trans
    ((a.homEquiv x (y⟦k⟧)).trans
    ((Iso.homCongr (Iso.refl x)
      ((G.mapDerivedCategory.commShiftIso k).app y ≪≫
        (shiftFunctor (DerivedCategory A) k).mapIso
          ((G.mapDerivedCategorySingleFunctor 0).app Y))).trans
      Ext.homEquiv.symm)))

end DerivedAdjunction

private def offSourceInclusion (s : V) (hs : IsSource s) (X X' : Paths V ⥤ D)
    (hz : IsZero (X'.obj ((Paths.of V).obj s)))
    (h : ∀ w : V, w ≠ s → X'.obj ((Paths.of V).obj w) = X.obj ((Paths.of V).obj w))
    (ha : ∀ (i j : V) (a : i ⟶ j) (hi : i ≠ s),
      X'.map ((Paths.of V).map a) ≫ eqToHom (h j (fun hj => (hs i).false (hj ▸ a))) =
        eqToHom (h i hi) ≫ X.map ((Paths.of V).map a)) : X' ⟶ X := by
  classical
  let f (w : Paths V) : X'.obj w ⟶ X.obj w :=
    if hw : (w : V) = s then 0 else eqToHom (h w hw)
  have fe (w : V) (hw : w ≠ s) : f ((Paths.of V).obj w) = eqToHom (h w hw) :=
    dif_neg hw
  have hf (i j : V) (a : i ⟶ j) :
      X'.map ((Paths.of V).map a) ≫ f ((Paths.of V).obj j) =
        f ((Paths.of V).obj i) ≫ X.map ((Paths.of V).map a) := by
    by_cases hi : i = s
    · subst i
      exact hz.eq_of_src _ _
    · have hj : j ≠ s := fun hj => (hs i).false (hj ▸ a)
      rw [fe i hi, fe j hj]
      exact ha i j a hi
  refine { app := fun w => f w, naturality := fun i j p => ?_ }
  induction p using Paths.induction_fixed_source with
  | id =>
    change X'.map (𝟙 i) ≫ f i = f i ≫ X.map (𝟙 i)
    rw [X'.map_id i, X.map_id i, Category.id_comp, Category.comp_id]
  | comp p q ih =>
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, hf,
      ← Category.assoc (X'.map p), ih, Category.assoc]

private def offSourceComplex (s : V) (hs : IsSource s) (X X' : Paths V ⥤ D)
    (hz : IsZero (X'.obj ((Paths.of V).obj s)))
    (h : ∀ w : V, w ≠ s → X'.obj ((Paths.of V).obj w) = X.obj ((Paths.of V).obj w))
    (ha : ∀ (i j : V) (a : i ⟶ j) (hi : i ≠ s),
      X'.map ((Paths.of V).map a) ≫ eqToHom (h j (fun hj => (hs i).false (hj ▸ a))) =
        eqToHom (h i hi) ≫ X.map ((Paths.of V).map a)) : ShortComplex (Paths V ⥤ D) :=
  ShortComplex.mk (offSourceInclusion D s hs X X' hz h ha) (toSource D s X) (by
    apply NatTrans.ext
    funext w
    change _ ≫ _ = 0
    by_cases hw : (w : V) = s
    · have hw' : w = (Paths.of V).obj s := hw
      subst w
      exact hz.eq_of_src _ _
    · exact (rightSourceZero D s hs ((ev D s).obj X) w hw).eq_of_tgt _ _)

private lemma offSourceComplex_exact (s : V) (hs : IsSource s) (X X' : Paths V ⥤ D)
    (hz : IsZero (X'.obj ((Paths.of V).obj s)))
    (h : ∀ w : V, w ≠ s → X'.obj ((Paths.of V).obj w) = X.obj ((Paths.of V).obj w))
    (ha : ∀ (i j : V) (a : i ⟶ j) (hi : i ≠ s),
      X'.map ((Paths.of V).map a) ≫ eqToHom (h j (fun hj => (hs i).false (hj ▸ a))) =
        eqToHom (h i hi) ≫ X.map ((Paths.of V).map a)) :
    (offSourceComplex D s hs X X' hz h ha).ShortExact := by
  classical
  apply shortExact_pointwise D
  intro w
  let S := (offSourceComplex D s hs X X' hz h ha).map (ev D w)
  change S.ShortExact
  by_cases hw : w = s
  · subst w
    letI : IsIso S.g := toSource_iso D s hs X
    exact { exact := (S.exact_iff_mono (hz.eq_of_src _ _)).2 inferInstance
            mono_f := hz.mono _
            epi_g := inferInstance }
  · have hg : IsZero S.X₃ := rightSourceZero D s hs ((ev D s).obj X) w hw
    letI : IsIso S.f := by
      have hf : S.f = eqToHom (h w hw) := by
        change (if hw' : w = s then 0 else eqToHom (h w hw')) = _
        simp only [dif_neg hw]
      rw [hf]
      exact (eqToIso (h w hw)).isIso_hom
    exact { exact := (S.exact_iff_epi (hg.eq_of_tgt _ _)).2 inferInstance
            mono_f := inferInstance
            epi_g := hg.epi _ }

universe b k

private abbrev rankOne (R : Type r) [Ring R] : ModuleCat.{max r k} R :=
  ModuleCat.of R (ULift.{k} R)

private def freeInjection (R : Type r) [Ring R] {I : Type b} (i : I) :
    rankOne.{r, max b k} R ⟶ ModuleCat.of R (ULift.{k} I →₀ R) :=
  ModuleCat.ofHom ((Finsupp.lsingle (ULift.up i)).comp ULift.moduleEquiv.toLinearMap)

private def freeCofan (R : Type r) [Ring R] (I : Type b) :
    Cofan (fun _ : I => rankOne.{r, max b k} R) :=
  Cofan.mk (ModuleCat.of R (ULift.{k} I →₀ R))
    (fun i => freeInjection.{r, b, k} R i)

private def freeCofan_isColimit (R : Type r) [CommRing R] (I : Type b) :
    IsColimit (freeCofan.{r, b, k} R I) := by
  let d : ULift.{max b k} R ≃ₗ[R] R := ULift.moduleEquiv
  let g (t : Cofan (fun _ : I => rankOne.{r, max b k} R)) (j : ULift.{k} I) :=
    (t.inj j.down).hom.comp d.symm.toLinearMap
  refine Cofan.IsColimit.mk _ (fun t => ModuleCat.ofHom (Finsupp.lsum R (g t))) ?_ ?_
  · intro t i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Finsupp.lsum R (g t) (Finsupp.single (ULift.up i) (d x)) = _
    rw [Finsupp.lsum_single]
    exact congrArg (t.inj i).hom (d.symm_apply_apply x)
  · intro t f hf
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro j x
    change f.hom (Finsupp.single j x) = Finsupp.lsum R (g t) (Finsupp.single j x)
    rw [Finsupp.lsum_single]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hf j.down)) (d.symm x)

private def freeCoproductIso (R : Type r) [CommRing R] (I : Type b) :
    (∐ fun _ : I => rankOne.{r, max b k} R) ≅ ModuleCat.of R (ULift.{k} I →₀ R) :=
  colimit.isoColimitCocone ⟨freeCofan.{r, b, k} R I, freeCofan_isColimit.{r, b, k} R I⟩

private lemma freeCoproductIso_ι (R : Type r) [CommRing R] {I : Type b} (i : I) :
    Sigma.ι _ i ≫ (freeCoproductIso.{r, b, k} R I).hom =
      freeInjection.{r, b, k} R i := by
  let t : ColimitCocone (Discrete.functor (fun _ : I => rankOne.{r, max b k} R)) :=
    ⟨freeCofan.{r, b, k} R I, freeCofan_isColimit.{r, b, k} R I⟩
  exact colimit.isoColimitCocone_ι_hom t (Discrete.mk i)

private def regularSummandIso (R : Type r) [CommRing R] (j : V) :
    (L (ModuleCat.{max u v r m} R) j).obj (rankOne.{r, max u v m} R) ≅
      (uliftCoyoneda.{m}.obj (Opposite.op ((Paths.of V).obj j))) ⋙
        freeModule.{r, max m u v} R := by
  let J := (Paths.of V).obj j
  refine NatIso.ofComponents (fun w => freeCoproductIso.{r, max u v, m} R (J ⟶ w)) ?_
  intro i w f
  apply Sigma.hom_ext
  intro p
  let E (z : Paths V) := freeCoproductIso.{r, max u v, m} R (J ⟶ z)
  let f' : ULift.{m} (J ⟶ i) → ULift.{m} (J ⟶ w) := fun q => ⟨q.down ≫ f⟩
  change Sigma.ι _ p ≫ (Sigma.desc (fun q : J ⟶ i => Sigma.ι _ (q ≫ f)) ≫ (E w).hom) =
    Sigma.ι _ p ≫ ((E i).hom ≫ ModuleCat.ofHom (Finsupp.lmapDomain R R f'))
  rw [Sigma.ι_desc_assoc, freeCoproductIso_ι, ← Category.assoc, freeCoproductIso_ι]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change Finsupp.single (f' (ULift.up p)) x.down =
    Finsupp.mapDomain f' (Finsupp.single (ULift.up p) x.down)
  exact (Finsupp.mapDomain_single (f := f') (a := ULift.up p) (b := x.down)).symm

section ExtCoproduct

variable {A : Type*} [Category* A] [Abelian A] [HasExt A]

private def extCongr {X X' Y Y' : A} (e : X ≅ X') (f : Y ≅ Y') (n : ℕ) :
    Ext X Y n ≃ Ext X' Y' n := by
  letI := HasDerivedCategory.standard A
  let F := DerivedCategory.singleFunctor A 0
  exact Ext.homEquiv.trans ((Iso.homCongr (F.mapIso e)
    ((shiftFunctor (DerivedCategory A) (n : ℤ)).mapIso (F.mapIso f))).trans
    Ext.homEquiv.symm)

private lemma ext_from_coproduct {J : Type*} [Finite J] (f : J → A) (Y : A) (n : ℕ)
    (h : ∀ j, Subsingleton (Ext (f j) Y n)) : Subsingleton (Ext (∐ f) Y n) := by
  letI := Fintype.ofFinite J
  letI := HasFiniteBiproducts.of_hasFiniteProducts (C := A)
  letI (j : J) := h j
  let e := (extCongr (biproduct.isoCoproduct f).symm (Iso.refl Y) n).trans
    (Ext.biproductAddEquiv (biproduct.isBilimit f) Y n).toEquiv
  exact e.injective.subsingleton

private lemma ext_into_coproduct {J : Type*} [Finite J] (X : A) (f : J → A) (n : ℕ)
    (h : ∀ j, Subsingleton (Ext X (f j) n)) : Subsingleton (Ext X (∐ f) n) := by
  letI := Fintype.ofFinite J
  letI := HasFiniteBiproducts.of_hasFiniteProducts (C := A)
  letI (j : J) := h j
  let e := (extCongr (Iso.refl X) (biproduct.isoCoproduct f).symm n).trans
    (Ext.addEquivBiproduct X (biproduct.isBilimit f) n).toEquiv
  exact e.injective.subsingleton

private lemma ext_into_summand {J : Type*} [Finite J] (X : A) (f : J → A) (j : J)
    (n : ℕ) (h : Subsingleton (Ext X (∐ f) n)) : Subsingleton (Ext X (f j) n) := by
  classical
  letI := Fintype.ofFinite J
  letI := HasFiniteBiproducts.of_hasFiniteProducts (C := A)
  let e := biproduct.isoCoproduct f
  let i := biproduct.ι f j ≫ e.hom
  let p := e.inv ≫ biproduct.π f j
  have hip : i ≫ p = 𝟙 _ := by simp [i, p]
  refine (show Function.Injective (fun x : Ext X (f j) n =>
    x.comp (Ext.mk₀ i) (add_zero n)) from ?_).subsingleton
  intro x y hxy
  have hp := congrArg (fun z : Ext X (∐ f) n => z.comp (Ext.mk₀ p) (add_zero n)) hxy
  simpa only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hip, Ext.comp_mk₀_id]
    using hp

end ExtCoproduct

set_option maxHeartbeats 1200000 in
private lemma transferExt [Finite V] [∀ i j : V, Finite (i ⟶ j)]
    [∀ i j : Paths V, Finite (i ⟶ j)]
    (s : V) (hs : IsSource s) (R : Type r) [CommRing R]
    (X X' : QuiverRepresentation.{u, v, r, m} R V)
    (hz : IsZero (X'.obj ((Paths.of V).obj s)))
    (hAgr : AgreesOffSource.{u, v, r, m} hs X X')
    (hX : PositiveExtVanishes.{u, v, r, m} X (regularRepresentation.{u, v, r, m} R V)) :
    PositiveExtVanishes.{u, v, r, m} X' (regularRepresentation.{u, v, r, m} R V) := by
  classical
  letI : Finite (Paths V) := ‹Finite V›
  letI : Finite (Out s) := inferInstance
  let D := ModuleCat.{max u v r m} R
  letI : HasProducts.{max u v} D := fun I =>
    (ModuleCat.hasLimitsOfSize.{max u v, max u v, max u v r m, r} (R := R)).has_limits_of_shape
      (Discrete I)
  letI : HasCoproducts.{max u v} D := inferInstanceAs (HasCoproducts.{max u v} (ModuleCat.{max u v r m} R))
  letI := HasExt.standard (Paths V ⥤ D)
  letI := HasExt.standard D
  let M := rankOne.{r, max u v m} R
  let Q : Paths V ⥤ D := regularRepresentation.{u, v, r, m} R V
  let J (j : Paths V) : Paths V ⥤ D := (L (V := V) D (j : V)).obj M
  let eQ : (∐ J) ≅ Q := Sigma.mapIso (fun j => regularSummandIso.{u,v,r,m} (V := V) R (j : V))
  have hJ (j : V) (n : ℕ) (hn : 0 < n) : Subsingleton (Ext X ((L (V := V) D j).obj M) n) := by
    haveI : Subsingleton (Ext X Q n) := hX n hn
    exact ext_into_summand X J ((Paths.of V).obj j) n
      ((extCongr (Iso.refl X) eQ n).injective.subsingleton)
  have hU (n : ℕ) (hn : 0 < n) : Subsingleton (Ext X ((U (V := V) D s).obj M) n) := by
    let S := sourceComplex (V := V) D s hs M
    have hS : S.ShortExact := sourceComplex_exact (V := V) D s hs M
    let K (a : Out s) : Paths V ⥤ D := (L (V := V) D a.1).obj M
    haveI : Subsingleton (Ext X S.X₁ (n + 1)) :=
      ext_into_coproduct X K (n + 1)
        (fun a => hJ a.1 (n + 1) (by omega))
    haveI : Subsingleton (Ext X S.X₂ n) := hJ s n hn
    change Subsingleton (Ext X S.X₃ n)
    refine subsingleton_of_forall_eq 0 (fun e => ?_)
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ X hS e
      (rfl : n + 1 = n + 1) (Subsingleton.elim _ _)
    rw [← hx, Subsingleton.elim x 0, Ext.zero_comp]
  let N : D := (ev (V := V) D s).obj X
  have hN (n : ℕ) (hn : 0 < n) : Subsingleton (Ext N M n) := by
    haveI := hU n hn
    let adj : ev (V := V) D s ⊣ U (V := V) D s :=
      evaluationAdjunctionLeft D ((Paths.of V).obj s)
    exact (extAdjunction adj X M n).injective.subsingleton
  have hQ (w : V) (n : ℕ) (hn : 0 < n) :
      Subsingleton (Ext N ((ev (V := V) D w).obj Q) n) := by
    let B (j : Paths V) : D := (ev (V := V) D w).obj (J j)
    have hB (j : Paths V) : Subsingleton (Ext N (B j) n) := by
      change Subsingleton (Ext N (∐ fun _ : j ⟶ (Paths.of V).obj w => M) n)
      exact ext_into_coproduct N _ n (fun _ => hN n hn)
    haveI : Subsingleton (Ext N (∐ B) n) := ext_into_coproduct N B n hB
    let e := asIso (sigmaComparison (ev (V := V) D w) J) ≪≫ (ev (V := V) D w).mapIso eQ
    exact (extCongr (Iso.refl N) e.symm n).injective.subsingleton
  have hL (w : V) (n : ℕ) (hn : 0 < n) :
      Subsingleton (Ext ((L (V := V) D w).obj N) Q n) := by
    haveI := hQ w n hn
    let adj : L (V := V) D w ⊣ ev (V := V) D w :=
      evaluationAdjunctionRight D ((Paths.of V).obj w)
    exact (extAdjunction adj N Q n).injective.subsingleton
  intro n hn
  have hU' : Subsingleton (Ext ((U (V := V) D s).obj N) Q (n + 1)) := by
    let S := sourceComplex (V := V) D s hs N
    have hS : S.ShortExact := sourceComplex_exact (V := V) D s hs N
    let K (a : Out s) : Paths V ⥤ D := (L (V := V) D a.1).obj N
    haveI : Subsingleton (Ext S.X₁ Q n) :=
      ext_from_coproduct K Q n (fun a => hL a.1 n hn)
    haveI : Subsingleton (Ext S.X₂ Q (n + 1)) := hL s (n + 1) (by omega)
    change Subsingleton (Ext S.X₃ Q (n + 1))
    refine subsingleton_of_forall_eq 0 (fun e => ?_)
    have hdegree : 1 + n = n + 1 := Nat.add_comm _ _
    obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₃ hS Q e (Subsingleton.elim _ _) hdegree
    rw [← hx, Subsingleton.elim x 0, Ext.comp_zero]
  obtain ⟨h, hA⟩ := hAgr
  let S := offSourceComplex (V := V) D s hs X X' hz h hA
  have hS : S.ShortExact := offSourceComplex_exact (V := V) D s hs X X' hz h hA
  haveI : Subsingleton (Ext S.X₂ Q n) := hX n hn
  haveI : Subsingleton (Ext S.X₃ Q (n + 1)) := hU'
  change Subsingleton (Ext S.X₁ Q n)
  refine subsingleton_of_forall_eq 0 (fun e => ?_)
  have hdegree : 1 + n = n + 1 := Nat.add_comm _ _
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hS Q e hdegree (Subsingleton.elim _ _)
  rw [← hx, Subsingleton.elim x 0, Ext.comp_zero]

end
end OMA.Mo277378

open OMA.Mo277378 in
theorem OMA.solution : type_of% @OMA.S_mo_277378.main := by
  intro V q fV fA ha s hs R rc rn X X' hz hAgr hX
  letI (i j : Paths V) : Finite (i ⟶ j) := finite_paths ha i j
  exact transferExt s hs R X X' hz hAgr hX
