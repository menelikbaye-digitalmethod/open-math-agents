import OMAStatements.S_mo_333346
import Mathlib
open CategoryTheory OMA.S_mo_333346

theorem OMA.solution : type_of% @OMA.S_mo_333346.main := by
  let T := Sheaf.canonicalTopology Site
  let J : GrothendieckTopology Site := {
    sieves := fun X S => S ∈ T X ∧ ∀ (L : Site), Local L → ∀ f : L ⟶ X, S.arrows f
    top_mem' := by
      intro X
      exact ⟨T.top_mem X, fun _ _ _ => trivial⟩
    pullback_stable' := by
      intro X Y S f hs
      exact ⟨T.pullback_stable f hs.1, fun L hl g => hs.2 L hl (g ≫ f)⟩
    transitive' := by
      intro X S hs R hr
      refine ⟨T.transitive hs.1 R (fun _ _ hf => (hr hf).1), ?_⟩
      intro L hl f
      have hi : R.arrows (𝟙 L ≫ f) := (hr (hs.2 L hl f)).2 L hl (𝟙 L)
      simpa using hi }
  refine ⟨J, ⟨?_, ?_⟩, fun _ _ => Iff.rfl⟩
  · refine ⟨⟨?_⟩, ?_⟩
    · intro X S hs
      exact hs.1
    · intro L hl S hs
      exact Sieve.id_mem_iff_eq_top.mp (hs.2 L hl (𝟙 L))
  · intro K hk X S hs
    change Admissible K at hk
    refine ⟨hk.1.le_canonical X hs, ?_⟩
    intro L hl f
    have he := hk.2 L hl _ (K.pullback_stable f hs)
    have hi : S.arrows (𝟙 L ≫ f) := Sieve.id_mem_iff_eq_top.mpr he
    simpa using hi
