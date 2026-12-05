import Mathlib
/-! # Coordinates for Laminations: geometric versus shear
https://mathoverflow.net/questions/358971

This is the standard local counting relation in a cut-open quadrilateral.
-/
namespace OMA.S_mo_358971

def sign (i j : Fin 4) : ℤ :=
  if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else
  if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -1 else 0

def ends (i j k : Fin 4) : ℤ := (if i = k then 1 else 0) + (if j = k then 1 else 0)

theorem main : ∀ (E : Type) [Fintype E] (side : E → Fin 4 → E)
    (A : E → Type) [∀ e, Fintype (A e)] (p q : (e : E) → A e → Fin 4)
    (geom : E → ℕ), (∀ e a, p e a ≠ q e a) →
    (∀ e k, (geom (side e k) : ℤ) = ∑ a, ends (p e a) (q e a) k) →
    ∀ e, (∑ a, sign (p e a) (q e a)) =
      ((geom (side e 0) : ℤ) - geom (side e 1) + geom (side e 2) - geom (side e 3)) / 2 := by sorry
end OMA.S_mo_358971
