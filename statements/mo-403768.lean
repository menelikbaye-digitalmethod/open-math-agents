import Mathlib

/-!
# Geometric characterisation of polynomials between normed spaces

Source: https://mathoverflow.net/questions/403768

The question asks for a regularity condition under which an n-th order segmental
map is a polynomial of degree at most n in the specified multilinear sense.
The theorem states that C^n regularity is sufficient. A disproof would give a
C^n segmental map without the required multilinear expansion.

Formalization notes:
* The spaces are real normed vector spaces, with no completeness or finite dimension
  assumed. The segment parameters and the multilinearity are over the reals.
* A curve has domain the subtype of real numbers in [0,1]. The recursion for
  `segmentCurves` is exactly the recursion for the source classes B_n.
  Continuity is automatic from the constant curves and the affine interpolation step.
* Segmentality means that composition with the map takes every curve of (B_1)
  into B_n. The conclusion uses the source's single common center and one
  continuous multilinear map for each arity from 0 through n. The family is
  indexed by all natural numbers, with only those first n+1 maps used.
-/

namespace OMA.S_mo_403768

open scoped BigOperators ContDiff

def segmentCurves (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ℕ → Set (Set.Icc (0 : ℝ) 1 → V)
  | 0 => {b | ∃ v : V, b = fun _ => v}
  | n + 1 => {b | ∃ l ∈ segmentCurves V n, ∃ r ∈ segmentCurves V n,
      b = fun (t : Set.Icc (0 : ℝ) 1) => (1 - t.val) • l t + t.val • r t}

theorem main : ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (n : ℕ) (f : X → Y),
    ContDiff ℝ (n : ℕ∞ω) f →
    (∀ b ∈ segmentCurves X 1, f ∘ b ∈ segmentCurves Y n) →
    ∃ x : X, ∃ T : (i : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin i => X) Y,
      ∀ y : X, f y = ∑ i ∈ Finset.range (n + 1), T i (fun _ => y - x) := by
  sorry

end OMA.S_mo_403768
