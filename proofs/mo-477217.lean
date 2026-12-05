import OMAStatements.S_mo_477217

-- Problem: fully faithful endofunctors of abelian categories (MathOverflow 477217)
-- Upstream: formal-conjectures statements/mo-477217.lean (declaration OMA.S_mo_477217.main)
-- Disproof (as in the comment by R. van Dobben de Bruyn, reindexing graded vector spaces):
-- C = ℕ-graded ℚ-vector spaces (functors Discrete ℕ ⥤ ModuleCat ℚ), F the shift
-- (F X)₀ = 0, (F X)ₙ₊₁ = Xₙ. F is fully faithful, but the constant family ℚ is not in its
-- essential image since (F Y)₀ = 0.

namespace OMA.P477217

open CategoryTheory

abbrev C := Discrete ℕ ⥤ ModuleCat.{0} ℚ

/-- The shifted family. -/
def objF (X : C) : ℕ → ModuleCat.{0} ℚ
  | 0 => ModuleCat.of ℚ PUnit
  | n + 1 => X.obj ⟨n⟩

def mapF {X Y : C} (f : X ⟶ Y) : ∀ n, objF X n ⟶ objF Y n
  | 0 => 𝟙 _
  | n + 1 => f.app ⟨n⟩

def F : C ⥤ C where
  obj X := Discrete.functor (objF X)
  map f := Discrete.natTrans (fun n => mapF f n.as)
  map_id X := by
    ext ⟨n⟩ : 2
    cases n <;> rfl
  map_comp f g := by
    ext ⟨n⟩ : 2
    cases n
    · exact (Category.id_comp (𝟙 (ModuleCat.of ℚ PUnit))).symm
    · rfl

instance : F.Faithful where
  map_injective {X Y} f g h := by
    ext ⟨n⟩ : 2
    exact congrArg (fun φ => NatTrans.app φ ⟨n + 1⟩) h

instance : F.Full where
  map_surjective {X Y} g := by
    refine ⟨Discrete.natTrans (fun n => g.app ⟨n.as + 1⟩), ?_⟩
    ext ⟨n⟩ : 2
    cases n
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Subsingleton.elim (α := PUnit) _ _
    · rfl

end OMA.P477217

open OMA.P477217 CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477217.main) := by
  intro h
  have hF := h C F
  let X0 : C := (Functor.const _).obj (ModuleCat.of ℚ ℚ)
  have hes : F.EssSurj := hF.essSurj
  let e := F.objObjPreimageIso X0
  let L := (e.app ⟨0⟩).toLinearEquiv
  have h10 : (1 : ℚ) = 0 :=
    L.symm.injective (Subsingleton.elim (α := PUnit) _ _)
  exact one_ne_zero h10
