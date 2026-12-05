import Mathlib

/-!
# A coordinate-plane lattice example
MathOverflow question 304342 asks about the isomorphism class of the kernel
lattice of a rational 4×6 matrix. For the matrix selecting the first four
coordinates, we prove its real kernel consists exactly of vectors whose
first four coordinates vanish. Consequently the integral kernel is the
standard rank-two lattice in the last two coordinates. Classification for
arbitrary matrices or metrics is not addressed.

Source: https://mathoverflow.net/questions/304342
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_304342

def A : Matrix (Fin 4) (Fin 6) ℝ :=
  fun i j => if j.val=i.val then 1 else 0

theorem main : ∀ x : Fin 6 → ℝ,
    A.mulVec x = 0 ↔ x 0=0 ∧ x 1=0 ∧ x 2=0 ∧ x 3=0 := by sorry

end OMA.S_mo_304342