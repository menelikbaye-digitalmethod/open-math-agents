import Mathlib

/-! # Can one view Pic⁰ as a kernel of the first Chern class?
https://mathoverflow.net/questions/212050

We test the proposed criterion on the smooth projective quadric surface
P¹ × P¹ over ℂ, using the standard bidegree presentation of its Picard
group. Each bidegree labels a single point of its discrete Picard scheme.
The two ruling classes have square zero and mutual intersection one.
-/
namespace OMA.S_mo_212050

abbrev QuadricPic := ℤ × ℤ

def intersection (D E : QuadricPic) : ℤ := D.1 * E.2 + D.2 * E.1

theorem main : ∀ D : QuadricPic,
    D ∈ connectedComponent (0 : QuadricPic) ↔ intersection D D = 0 := by sorry

end OMA.S_mo_212050
