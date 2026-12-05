import Mathlib

/-! # How many linear independent vector fields can be constructed on a general manifold with χ(M)=0?
https://mathoverflow.net/questions/235432
-/
namespace OMA.S_mo_235432

/-- The flat models are the torus (`false`) and the Klein bottle (`true`),
quotients of the plane by the vertical unit translation and the horizontal unit
translation (with reflection of the vertical coordinate for the Klein bottle).
A continuous vector field in covering coordinates is a continuous map equivariant
for the differentials of these generators. -/
def HasFields (twist : Bool) (n : ℕ) : Prop :=
  ∃ v : Fin n → ℝ → ℝ → ℝ × ℝ,
    (∀ i, Continuous (fun p : ℝ × ℝ => v i p.1 p.2)) ∧
    (∀ i x y, v i x (y + 1) = v i x y) ∧
    (∀ i x y, v i (x + 1) (if twist then -y else y) =
      ((v i x y).1, if twist then -(v i x y).2 else (v i x y).2)) ∧
    (∀ x y, LinearIndependent ℝ (fun i => v i x y))

/-- Euler characteristic from the square cell structures: in either gluing all
four corners form one vertex, opposite sides give two edges, and the interior
is the only two-cell. -/
def euler (_ : Bool) : ℤ := 1 - 2 + 1

/-- Equal Euler characteristic and equal dimension do not determine the span. -/
theorem main :
    euler false = 0 ∧ euler true = 0 ∧
    HasFields false 2 ∧ ¬ HasFields false 3 ∧
    HasFields true 1 ∧ ¬ HasFields true 2 := by sorry

end OMA.S_mo_235432
