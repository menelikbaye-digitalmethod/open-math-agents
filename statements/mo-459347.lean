import Mathlib

/-! # Alternative construction for the loop space (?)
Source: https://mathoverflow.net/questions/459347

The proposed formula for a map of joins is tested at the first non-injective
map of finite ordinals.  When two positive-weight summands are sent to one
join vertex, that vertex would have to carry both labels simultaneously.
-/

namespace OMA.S_mo_459347

/-- Compatibility of labels with the displayed join formula at all summands
whose coefficients are positive.  A genuine target join representative has
only one label at each target vertex. -/
def labelCompatible {X : Type*} {n m : ℕ}
    (φ : Fin n → Fin m) (w : Fin n → ℝ) (x : Fin n → X) (y : Fin m → X) : Prop :=
  ∀ i, 0 < w i → y (φ i) = x i

/-- The formula in the question is not a map on joins for arbitrary maps in
`Δ`: already the constant map `[1] → [0]` merges two positive summands with
different labels, which cannot be represented by one target label. -/
theorem main :
    ¬ ∃ y : Fin 1 → Bool,
      labelCompatible (φ := fun _ : Fin 2 => (0 : Fin 1))
        (w := fun _ : Fin 2 => (1 / 2 : ℝ))
        (x := ![false, true]) y := by sorry

end OMA.S_mo_459347
