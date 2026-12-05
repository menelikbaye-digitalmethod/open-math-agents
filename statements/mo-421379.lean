import Mathlib
/-! # What is a closed monoidal metric space?
https://mathoverflow.net/questions/421379

For a Lawvere metric the enriched order between maps is pointwise distance zero.
Left closedness is expressed by a nonexpansive right adjoint to each left multiplication, with unit and counit in this order. This is equivalent to representability of its distance profiles.
-/
namespace OMA.S_mo_421379
open scoped ENNReal

theorem main : ∀ {X : Type*} (d : X → X → ℝ≥0∞) (mul : X → X → X) (e : X)
    (refl : ∀ x, d x x = 0) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (tensor : ∀ a b x y, d (mul a x) (mul b y) ≤ d a b + d x y)
    (assoc : ∀ a b c, d (mul (mul a b) c) (mul a (mul b c)) = 0 ∧ d (mul a (mul b c)) (mul (mul a b) c) = 0)
    (unit : ∀ a, (d (mul e a) a = 0 ∧ d a (mul e a) = 0) ∧ (d (mul a e) a = 0 ∧ d a (mul a e) = 0)),
    (∃ R : X → X → X, (∀ a y z, d (R a y) (R a z) ≤ d y z) ∧
      (∀ a x, d x (R a (mul a x)) = 0) ∧ (∀ a y, d (mul a (R a y)) y = 0)) ↔
    ∀ a y, ∃ r, ∀ x, d (mul a x) y = d x r := by sorry
end OMA.S_mo_421379
