import OMAStatements.S_mo_325004
import Mathlib

open CategoryTheory AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_325004.main := by
  intro k _ X Y Z sY sZ _ _ _ _ _ _ _ _ _ g hg f _ _ _ hfin
  have hsep : IsSeparated (g ≫ sZ) := by rw [hg]; infer_instance
  have : IsSeparated g := IsSeparated.of_comp g sZ
  have : UniversallyClosed f := UniversallyClosed.of_comp_of_isSeparated f g
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨inferInstance, ⟨?_⟩⟩
  have hcl : IsClosed (Set.range f.base) := f.isClosedMap.isClosed_range
  have hop : IsOpen (Set.range f.base) := IsOpenImmersion.isOpen_range f
  obtain ⟨x⟩ := ‹Nonempty X›
  have hne : (Set.range f.base).Nonempty := ⟨_, x, rfl⟩
  have := (IsClopen.eq_univ ⟨hcl, hop⟩ hne)
  rw [← Set.range_eq_univ]; exact this
