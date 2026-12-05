import OMAStatements.S_mo_342268
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342268.main := by
  intro N _ χ
  obtain ⟨ζ₀, hζ₀⟩ :=
    HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) N
  let c := hζ₀.autToPow ℚ
  refine ⟨χ.comp c, ?_, ?_⟩
  · intro ζ hζ σ a ha
    have hc : c σ = hζ.autToPow ℚ σ := by
      change hζ₀.autToPow ℚ σ = hζ.autToPow ℚ σ
      rw [hζ₀.autToPow_eq_modularCyclotomicCharacter N ℚ σ,
        hζ.autToPow_eq_modularCyclotomicCharacter N ℚ σ]
    have heq : hζ.autToPow ℚ σ = a := by
      apply Units.ext
      apply ZMod.val_injective N
      apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      exact (hζ.autToPow_spec ℚ σ).trans ha
    change χ (c σ) = χ a
    rw [hc, heq]
  · intro ρ hρ
    apply MonoidHom.ext
    intro σ
    exact hρ ζ₀ hζ₀ σ (c σ) (hζ₀.autToPow_spec ℚ σ).symm
