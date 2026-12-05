import Mathlib

/-! # How much more cyclic vectors are there than hypercyclic vectors?
Source: https://mathoverflow.net/questions/343415

We interpret size in the sense of Baire category, and also describe the
Borel complexity of the set of cyclic vectors itself.
-/
namespace OMA.S_mo_343415

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

def orbit (T : X →L[𝕜] X) (x : X) : Set X := Set.range (fun n : ℕ => T^[n] x)

def HC (T : X →L[𝕜] X) := {x | Dense (orbit T x)}

def C (T : X →L[𝕜] X) := {x | Dense (Submodule.span 𝕜 (orbit T x) : Set X)}

theorem main : ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nontrivial X] (T : X →L[𝕜] X),
    (HC T).Nonempty → HC T ⊆ C T ∧ Dense (C T) ∧ IsGδ (C T) ∧ IsMeagre (C T \ HC T) := by
  sorry

end OMA.S_mo_343415
