import OMAStatements.S_mo_201234
import Mathlib

open AlgebraicGeometry CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201234.main) := by
  intro h
  have H := h Scheme.zariskiPrecoverage (Or.inl rfl)
  let X : Scheme.{0} := Spec (CommRingCat.of ℤ)
  let R : Presieve X := fun _ g => IsOpenImmersion g
  have hR : R ∈ Scheme.zariskiPrecoverage X := by
    refine ⟨?_, ?_⟩
    · intro x
      exact ⟨_, Scheme.forget.map (𝟙 X), Presieve.map_map (show R (𝟙 X) from inferInstance), x, rfl⟩
    · intro Y g hg
      exact hg
  have hf : (show MorphismProperty Scheme from @Surjective) (𝟙 X) := by
    show Surjective (𝟙 X)
    infer_instance
  have key := H.comp hR (Scheme.emptyTo X) (show R (Scheme.emptyTo X) from inferInstance) hf
  have hs : Function.Surjective (Scheme.emptyTo X ≫ 𝟙 X).base := key.surj
  let p : X := (⟨⊥, Ideal.bot_prime⟩ : PrimeSpectrum ℤ)
  obtain ⟨y, _⟩ := hs p
  exact PEmpty.elim y
