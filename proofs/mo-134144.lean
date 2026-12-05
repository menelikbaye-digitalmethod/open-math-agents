import OMAStatements.S_mo_134144
import Mathlib
open CategoryTheory OMA.S_mo_134144
universe u
variable {k : Type u} [Field k]
open IsLocalRing
noncomputable section
private def valF (A : Obj k) := {x : A.R ⧸ nilradical A.R // ∃ y ∈ maximalIdeal A.R, Ideal.Quotient.mk _ y = x}
private def zeroF (A : Obj k) : valF A := ⟨0, 0, (maximalIdeal A.R).zero_mem, map_zero _⟩
private lemma nilMap {A B : Obj k} (f : A ⟶ B) : nilradical A.R ≤ Ideal.comap f.f.toRingHom (nilradical B.R) := by
  intro x hx
  exact mem_nilradical.mpr ((mem_nilradical.mp hx).map f.f)
private def redMap {A B : Obj k} (f : A ⟶ B) := Ideal.quotientMap (nilradical B.R) f.f.toRingHom (nilMap f)
private def mapF {A B : Obj k} (f : A ⟶ B) (x : valF A) : valF B :=
  ⟨redMap f x.val, by
    obtain ⟨a, ha, hax⟩ := x.property
    refine ⟨f.f a, ?_, ?_⟩
    · exact (mem_maximalIdeal _).2 (fun h => (mem_maximalIdeal _).1 ha (IsLocalHom.map_nonunit (f := f.f) a h))
    · rw [← hax]
      rfl⟩
private def funF : Obj k ⥤ Type u where
  obj := valF
  map f := TypeCat.ofHom (mapF f)
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    obtain ⟨a, ha, hax⟩ := x.property
    change redMap (𝟙 A) x.val = x.val
    rw [← hax]
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    obtain ⟨a, ha, hax⟩ := x.property
    change redMap (f ≫ g) x.val = redMap g (redMap f x.val)
    rw [← hax]
    rfl
private lemma art_sub (A : Art k) : Subsingleton (valF A.obj) := by
  letI : IsArtinianRing A.obj.R := A.property
  have hn : maximalIdeal A.obj.R ≤ nilradical A.obj.R := by
    intro a ha
    change a ∈ (⊥ : Ideal A.obj.R).radical
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro I hI
    letI : I.IsPrime := hI.2
    rwa [eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime I)]
  have hz (x : valF A.obj) : x = zeroF A.obj := by
    apply Subtype.ext
    obtain ⟨a, ha, hax⟩ := x.property
    change x.val = 0
    rw [← hax]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hn ha)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩
private def intoHat (G : Art k ⥤ Type u) (B : Art k) (x : G.obj B) : Hat G B.obj :=
  ⟨fun C f => G.map (InducedCategory.homMk f : B ⟶ C) x, by
    intro C D f g
    exact (FunctorToTypes.map_comp_apply G (InducedCategory.homMk f : B ⟶ C) g x).symm⟩
private lemma intoHat_inj (G : Art k ⥤ Type u) (B : Art k) : Function.Injective (intoHat G B) := by
  intro x y h
  have h' := congrArg (fun z : Hat G B.obj => z.val B (𝟙 B.obj)) h
  change G.map (𝟙 B) x = G.map (𝟙 B) y at h'
  simpa using h'
private def seriesObj (k : Type u) [Field k] : Obj k where
  R := PowerSeries k
  residue := by
    refine ⟨(algebraMap k _).injective, ?_⟩
    intro x
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective (R := PowerSeries k) x
    refine ⟨PowerSeries.constantCoeff f, ?_⟩
    rw [IsScalarTower.algebraMap_apply k (PowerSeries k), ResidueField.algebraMap_eq]
    apply Ideal.Quotient.eq.mpr
    apply (mem_maximalIdeal _).2
    change ¬ IsUnit _
    rw [PowerSeries.algebraMap_apply, PowerSeries.isUnit_iff_constantCoeff]
    simp
  complete := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
private lemma series_not_sub (k : Type u) [Field k] : ¬ Subsingleton (valF (seriesObj k)) := by
  intro h
  have hx : (PowerSeries.X : PowerSeries k) ∈ maximalIdeal (PowerSeries k) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.subset_span (by simp)
  let x : valF (seriesObj k) := ⟨Ideal.Quotient.mk _ PowerSeries.X, PowerSeries.X, hx, rfl⟩
  have h' := congrArg Subtype.val (h.elim x (zeroF (seriesObj k)))
  have hn : IsNilpotent (PowerSeries.X : PowerSeries k) := mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp h')
  exact PowerSeries.X_ne_zero hn.eq_zero

theorem OMA.solution : type_of% @OMA.S_mo_134144.main := by
  intro k _ _
  refine ⟨funF, ?_⟩
  rintro ⟨G, h⟩
  have hs (B : Art k) : Subsingleton (G.obj B) := by
    obtain ⟨e⟩ := h B.obj
    exact ⟨fun x y => intoHat_inj G B (e.symm.injective ((art_sub B).elim _ _))⟩
  obtain ⟨e⟩ := h (seriesObj k)
  apply series_not_sub k
  refine ⟨fun x y => e.injective (Subtype.ext ?_)⟩
  exact funext fun B => funext fun f => (hs B).elim _ _
