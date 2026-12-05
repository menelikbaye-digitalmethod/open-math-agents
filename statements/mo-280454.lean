import Mathlib
/-! # What is nice in projective manifolds?
https://mathoverflow.net/questions/280454
A topological consequence of projectivity: every complex projective algebraic set is compact. Projective space is the quotient of nonzero coordinate vectors by complex scaling, with its quotient topology. The equations satisfy the homogeneous scaling law.
-/
namespace OMA.S_mo_280454
abbrev V (n : ℕ) := Fin (n+1) → ℂ
abbrev NZ (n : ℕ) := {x : V n // x ≠ 0}
def rel (n : ℕ) (x y : NZ n) : Prop := ∃ c : ℂ, c ≠ 0 ∧ y.val = c • x.val
abbrev P (n : ℕ) := Quot (rel n)
theorem main : ∀ (n : ℕ) (ι : Type) (F : ι → MvPolynomial (Fin (n+1)) ℂ) (d : ι → ℕ),
  (∀ i (c : ℂ) (x : V n), MvPolynomial.eval (c • x) (F i) = c ^ d i * MvPolynomial.eval x (F i)) →
  IsCompact ((Quot.mk (rel n)) '' {x : NZ n | ∀ i, MvPolynomial.eval x.val (F i) = 0}) := by sorry
end OMA.S_mo_280454
