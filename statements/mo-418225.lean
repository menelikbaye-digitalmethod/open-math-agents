import Mathlib

/-! # Question about adjoint orbits
Source: https://mathoverflow.net/questions/418225

A simultaneous counterexample in the connected compact real semisimple matrix
Lie group SO(3). Its Lie algebra is the skew matrices; its Cartan involution
is the identity. For the compact-group question we also use a nonidentity
inner involution, conjugation by a half-turn. Orthogonal conjugation gives
both the group action and its differential on the matrix Lie algebra.
-/
namespace OMA.S_mo_418225
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
abbrev G := Matrix.specialOrthogonalGroup (Fin 3) ℝ

def orbit (x : M) : Set M := (fun g : M => g * x * g.transpose) '' (G : Set M)

/-- Membership of the sum in the orbit is equivalent to its generating that orbit. -/
def represents (θ : M → M) (x : M) (b : M × M) : Prop :=
  b.1.transpose = -b.1 ∧ b.2.transpose = -b.2 ∧
  θ b.1 = b.1 ∧ θ b.2 = -b.2 ∧ b.1 + b.2 ∈ orbit x

theorem main : ∃ (x d : M), x.transpose = -x ∧ IsClosed (orbit x) ∧ d ∈ G ∧ d * d = 1 ∧
    (∃ y : M, y.transpose = -y ∧ d * y * d.transpose ≠ y) ∧
    ∀ θ ∈ ({id, fun y : M => d * y * d.transpose} : Set (M → M)),
      ∃ b c : M × M, represents θ x b ∧ represents θ x c ∧ b ≠ c ∧
        b.1 * b.2 = b.2 * b.1 ∧ c.1 * c.2 = c.2 * c.1 := by sorry
end OMA.S_mo_418225
