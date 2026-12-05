import Mathlib

/-!
Source: https://mathoverflow.net/questions/445748
Formalization: AI-generated with Codex, submitted by @Genbox.

Graded commutativity makes the square of a degree-one class 2-torsion.
The additive-group calculation below shows that if such a square is both
nonzero and divisible by two, then its half has order four. Consequently,
when the target cohomology group has no element of order four, the proposed
nonzero divisible square is impossible. Cohomology and graded
commutativity themselves are not constructed here.
-/
namespace OMA.S_mo_445748

theorem main : ∀ {A : Type*} [AddCommGroup A] (x y : A) (ht : x + x = 0) (hdiv : x = y + y) (hne : x ≠ 0),
    y + y ≠ 0 ∧ y + y + y + y = 0 ∧ y ≠ 0 := by
  sorry

end OMA.S_mo_445748
