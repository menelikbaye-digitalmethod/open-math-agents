import Mathlib

/-! # Filling geodesic triangles by geodesic segments
https://mathoverflow.net/questions/330921

A sufficient condition: the manifold is real hyperbolic space (of any positive dimension).
In the future unit hyperboloid model the closed geodesic arc is the intersection of the
hyperboloid with the nonnegative linear span of its endpoints.
-/
namespace OMA.S_mo_330921
abbrev Spatial (n : ℕ) := EuclideanSpace ℝ (Fin n)
def Hyp (n : ℕ) := {u : ℝ × Spatial n // 0 < u.1 ∧ u.1 ^ 2 - ‖u.2‖ ^ 2 = 1}
def arc {n : ℕ} (x y : Hyp n) : Set (Hyp n) :=
  {p | ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ p.val = r • x.val + s • y.val}
theorem main : ∀ (n : ℕ) (_ : 0 < n) (x y z : Hyp n) (p : Hyp n), p ∈ arc x y →
    ∀ a ∈ arc p z, ∃ q ∈ arc y z, a ∈ arc q x := by sorry
end OMA.S_mo_330921
