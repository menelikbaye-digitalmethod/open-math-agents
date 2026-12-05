import Mathlib

/-!
# The SO(3) conjugation rule

Evan J. Scott, *Two Sufficient Conditions for a Polyhedron to be (Locally)
Rupert*, Theorem 3.4. https://arxiv.org/abs/2208.12912

For a unit axis a, `rotate a θ` is the rotation by θ given by Rodrigues'
formula. Conjugating it by an element of SO(3) gives rotation by θ about
the transformed axis. The conjugation rule applies in particular when the
conjugating matrix is itself expressed as a rotation about a second axis.
-/

namespace OMA.S_arxiv_2208_12912

open Matrix

noncomputable def rotate (a : Fin 3 → ℝ) (θ : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Real.cos θ • v + Real.sin θ • (a ⨯₃ v) +
    ((1 - Real.cos θ) * (a ⬝ᵥ v)) • a

theorem main : ∀ (R : Matrix (Fin 3) (Fin 3) ℝ),
    R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
    ∀ (a : Fin 3 → ℝ), a ⬝ᵥ a = 1 → ∀ (θ : ℝ) (v : Fin 3 → ℝ),
      rotate (R *ᵥ a) θ v = R *ᵥ rotate a θ (Rᵀ *ᵥ v) := by
  sorry

end OMA.S_arxiv_2208_12912
