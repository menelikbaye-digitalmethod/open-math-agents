import Mathlib

/-! # "Boundaries" in Free Simplicial Monoids
Source: https://mathoverflow.net/questions/384313

The face-word construction is natural in simplicial sets, but is not a
shifted simplicial monoid morphism: already from degree two to degree zero,
no choice of individual face maps makes its face square commute. -/

open CategoryTheory Simplicial

namespace OMA.S_mo_384313

abbrev Cells (X : SSet) (n : ℕ) := X.obj (Opposite.op (SimplexCategory.mk n))

/-- Existence and naturality of the ordered boundary, together with the
obstruction to the proposed simplicial compatibility. Multiplicities are retained. -/
theorem main :
    ∃ boundary : (X : SSet) → (n : ℕ) → FreeMonoid (Cells X (n + 1)) →* FreeMonoid (Cells X n),
      (∀ (X : SSet) (n : ℕ) (w : FreeMonoid (Cells X (n + 1))),
        FreeMonoid.toList (boundary X n w) =
          (FreeMonoid.toList w).flatMap (fun x => List.ofFn fun i : Fin (n + 2) => X.δ i x)) ∧
      (∀ {X Y : SSet} (f : X ⟶ Y) (n : ℕ),
        (FreeMonoid.map (fun x => f.app (Opposite.op (SimplexCategory.mk n)) x)).comp (boundary X n) =
          (boundary Y n).comp (FreeMonoid.map (fun x => f.app (Opposite.op (SimplexCategory.mk (n + 1))) x))) ∧
      (∀ (X : SSet) (x : Cells X 2) (i : Fin 2) (j : Fin 3),
        FreeMonoid.map (fun y => X.δ i y) (boundary X 1 (FreeMonoid.of x)) ≠
          boundary X 0 (FreeMonoid.map (fun y => X.δ j y) (FreeMonoid.of x))) := by
  sorry

end OMA.S_mo_384313
