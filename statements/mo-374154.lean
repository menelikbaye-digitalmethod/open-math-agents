import Mathlib

/-!
Title: Embeddings of Hirzebruch surfaces
Source: https://mathoverflow.net/questions/374154

On the affine chart in the question, the complete split section space has one
coordinate for each pair `(i,j)` with `0 ≤ i ≤ d` and `0 ≤ j ≤ k+i*n`.
The coordinate is the monomial `x^j y^i`.  This is the corresponding
coordinate-map formulation of the requested explicit description.
-/
namespace OMA.S_mo_374154

def sectionCoordinates (n d k : ℕ) (p : ℂ × ℂ) :
    (i : Fin (d + 1)) → Fin (k + i.val * n + 1) → ℂ :=
  fun i j => p.1 ^ j.val * p.2 ^ i.val

/-- The monomial coordinates of the complete linear system separate points on
its affine chart. -/
theorem main :
    ∀ n d k : ℕ, 1 ≤ d → 1 ≤ k →
      Function.Injective (sectionCoordinates n d k) := by
  sorry

end OMA.S_mo_374154
