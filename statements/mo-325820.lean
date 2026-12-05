import Mathlib

/-! # Relative position on flag variety
https://mathoverflow.net/questions/325820

Counterexample to both questions: the flags of SL₂ are the points of P¹,
and the orbit of the simple reflection consists of ordered distinct points.
We show the first projection does not even have a regular section, and
that its fibers have no SL₂-natural torsor structure for the constant Ga.
-/
namespace OMA.S_mo_325820
open Polynomial
abbrev Flag := Option ℂ -- [z:1] or [1:0]
noncomputable def ratio (a b : ℂ) : Flag := if b = 0 then none else some (a/b)

/-- Regular self-maps of the projective line in homogeneous polynomial coordinates:
`P,Q` are the dehomogenizations of two degree `d` forms with no common zero. -/
def Regular (f : Flag → Flag) : Prop := ∃ (d : ℕ) (P Q : ℂ[X]),
  P.natDegree ≤ d ∧ Q.natDegree ≤ d ∧
  (∀ z, P.eval z ≠ 0 ∨ Q.eval z ≠ 0) ∧ (P.coeff d ≠ 0 ∨ Q.coeff d ≠ 0) ∧
  (∀ z, f (some z) = ratio (P.eval z) (Q.eval z)) ∧ f none = ratio (P.coeff d) (Q.coeff d)

noncomputable def mobius (a b c d : ℂ) : Flag → Flag
  | none => ratio a c
  | some z => ratio (a*z+b) (c*z+d)

/-- A family of simply transitive actions on the second flag over each first flag,
invariant under simultaneous change of flags by determinant-one matrices.
The values on the diagonal are unused. -/
def NaturalTorsor : Prop := ∃ A : ℂ → Flag → Flag → Flag,
  (∀ t x y, y ≠ x → A t x y ≠ x) ∧
  (∀ x y, y ≠ x → A 0 x y = y) ∧
  (∀ s t x y, y ≠ x → A (s+t) x y = A s x (A t x y)) ∧
  (∀ x y z, y ≠ x → z ≠ x → ∃! t, A t x y = z) ∧
  (∀ a b c d : ℂ, a*d-b*c = 1 → ∀ t x y, y ≠ x →
    mobius a b c d (A t x y) = A t (mobius a b c d x) (mobius a b c d y))

/-- A section is precisely `x ↦ (x,f x)` with `f` regular and fixed-point-free.
In particular a product trivialization, which supplies a constant-coordinate section,
is impossible. -/
theorem main : (¬ ∃ f, Regular f ∧ ∀ x, f x ≠ x) ∧ ¬ NaturalTorsor := by sorry
end OMA.S_mo_325820
