import Mathlib

open Matrix
open scoped Matrix

namespace OMA.S_mo_438543

/-- Reconstruct an eigenbasis of the real symmetric involution from the block
decompositions in the question. The candidate vectors are the columns of the
identity plus or minus the reconstructed matrix.
Source: https://mathoverflow.net/questions/438543 -/
theorem main :
    ∀ (m : ℕ) (U V W : Matrix (Fin m) (Fin m) ℝ) (dG dH dX : Fin m → ℝ),
      Uᵀ * U = 1 → Vᵀ * V = 1 → IsUnit W →
      let X := W⁻¹ * diagonal dX * W
      let E := fromBlocks (Uᵀ * diagonal dG * U) X Xᵀ (Vᵀ * diagonal dH * V)
      E * E = 1 →
      let e := Pi.basisFun ℝ (Fin m ⊕ Fin m)
      let candidates := Set.range (fun i => e i + E *ᵥ e i) ∪
        Set.range (fun i => e i - E *ᵥ e i)
      ∃ (S : Set ((Fin m ⊕ Fin m) → ℝ)) (b : Module.Basis S ℝ ((Fin m ⊕ Fin m) → ℝ)),
        Set.range b ⊆ candidates ∧ ∀ i, E *ᵥ b i = b i ∨ E *ᵥ b i = -b i := by
  sorry

end OMA.S_mo_438543
