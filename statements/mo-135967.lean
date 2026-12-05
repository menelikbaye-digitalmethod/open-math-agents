import Mathlib

/-! Source: https://mathoverflow.net/questions/135967 -/

namespace OMA.S_mo_135967

open Set

/-- The quadratic form of a real matrix. -/
noncomputable def form {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, a i j * x i * x j

/-- A matrix pencil contains a copositive form, nonzero as a quadratic form,
exactly when the origin is outside the relative interior of the convex hull
of its joint quadratic values on the nonnegative orthant. The subtype
topology on their linear span supplies the relative interior. -/
theorem main :
    ∀ (n : ℕ) (a b : Matrix (Fin n) (Fin n) ℝ),
      let joint := fun x : {x : Fin n → ℝ // ∀ i, 0 ≤ x i} =>
        (form a x.val, form b x.val)
      let s := Submodule.span ℝ (range joint)
      let jointInSpan := fun x => (⟨joint x, Submodule.subset_span (mem_range_self x)⟩ : s)
      (∃ c d : ℝ, (∀ x, 0 ≤ c * (joint x).1 + d * (joint x).2) ∧
        ∃ x, c * (joint x).1 + d * (joint x).2 ≠ 0) ↔
      (0 : s) ∉ interior (convexHull ℝ (range jointInSpan)) := by sorry

end OMA.S_mo_135967
