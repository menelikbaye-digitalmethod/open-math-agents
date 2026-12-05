import Mathlib

/-!
# Is the left regularizer for elliptic BVP a left inverse for the principal part?
https://mathoverflow.net/questions/137270

Test the proposed left inversion on the Neumann Laplacian on the interval
(-1,1). The data consist of the second derivative in the interior and the
outward first derivatives at the endpoints. Recovery is required only on the
interval, and only for smooth inputs extending across its boundary.
-/
namespace OMA.S_mo_137270

abbrev Ω := Set.Ioo (-1 : ℝ) 1

noncomputable def A (u : ℝ → ℝ) : (Ω → ℝ) × ℝ × ℝ :=
  (fun x => deriv (deriv u) x, -deriv u (-1), deriv u 1)

theorem main : ∃ R : ((Ω → ℝ) × ℝ × ℝ) → Ω → ℝ,
    ∀ u : ℝ → ℝ, ContDiff ℝ ⊤ u → ∀ x : Ω, R (A u) x = u x := by sorry

end OMA.S_mo_137270
