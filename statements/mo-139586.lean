import Mathlib

/-! # Surfaces in P³ with many simple isolated singularities
Source: https://mathoverflow.net/questions/139586

Example attaining the classical four-node bound in degree three: the Cayley cubic.
We work on nonzero homogeneous coordinate tuples, so each coordinate axis
represents one projective point. The last clauses give the common chart
equation and a rational local normal form at the origins of the four charts.
-/
namespace OMA.S_mo_139586

noncomputable section

def F (a b c d : ℂ) := a*b*c + a*b*d + a*c*d + b*c*d

/-- The hypersurface Jacobian criterion, with the four partials of F written out. -/
def singular (a b c d : ℂ) : Prop := F a b c d = 0 ∧
  b*c+b*d+c*d = 0 ∧ a*c+a*d+c*d = 0 ∧ a*b+a*d+b*d = 0 ∧ a*b+a*c+b*c = 0

def f (x y z : ℂ) := x*y+x*z+y*z+x*y*z

def T (x : ℂ) := 3*x/(3-x)
def S (x : ℂ) := 3*x/(3+x)

theorem main :
  (∀ a b c d : ℂ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) →
    (singular a b c d ↔
    ((a ≠ 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
     (b ≠ 0 ∧ a = 0 ∧ c = 0 ∧ d = 0) ∨
     (c ≠ 0 ∧ a = 0 ∧ b = 0 ∧ d = 0) ∨
     (d ≠ 0 ∧ a = 0 ∧ b = 0 ∧ c = 0)))) ∧
  (∀ x y z, F 1 x y z = f x y z ∧ F x 1 y z = f x y z ∧
    F x y 1 z = f x y z ∧ F x y z 1 = f x y z) ∧
  (∀ x, (3-x ≠ 0 → S (T x) = x) ∧ (3+x ≠ 0 → T (S x) = x)) ∧
  (∀ x y z, 3-x ≠ 0 → 3-y ≠ 0 → 3-z ≠ 0 →
    f (T x) (T y) (T z) * ((3-x)*(3-y)*(3-z)) = 27*(x*y+x*z+y*z)) ∧
  (∃ M : Matrix (Fin 3) (Fin 3) ℂ, M.det ≠ 0 ∧ ∀ u : Fin 3 → ℂ,
    let v := M.mulVec u
    v 0*v 1+v 0*v 2+v 1*v 2 = u 0^2+u 1^2+u 2^2) := by
  sorry
end
end OMA.S_mo_139586
