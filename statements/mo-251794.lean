import Mathlib

/-!
# MathOverflow 251794: Question about norm of projective tensor product

Source: https://mathoverflow.net/questions/251794
Credit: @YevhenDiachenko0

`A`, `B` are Banach algebras and `m = ∑ xₙ ⊗ yₙ` is an element of the projective tensor product
`A ⊗̂ B`, with norm `‖m‖ = inf { ∑ ‖aₙ‖ ‖bₙ‖ : m = ∑ aₙ ⊗ bₙ }`. For `a ∈ A` put
`a m = ∑ (a xₙ) ⊗ yₙ`. The question: can one conclude that
`‖a m‖ = inf { ∑ ‖a aₙ‖ ‖bₙ‖ : m = ∑ aₙ ⊗ bₙ }`?

Conventions. Banach algebras are complex, complete, not necessarily unital. An element of
`A ⊗̂ B` is given by a representation: a pair of sequences `(xₙ)`, `(yₙ)` with
`∑ ‖xₙ‖ ‖yₙ‖ < ∞`. Two representations give the same element of `A ⊗̂ B` exactly when every
bounded bilinear form `β` on `A × B` satisfies `∑ β(xₙ, yₙ) = ∑ β(xₙ', yₙ')` (the dual of
`A ⊗̂ B` is the space of bounded bilinear forms, and it separates points). With this, both
infima are written exactly as in the post; they are infima of sets of nonnegative reals.
-/

namespace OMA.S_mo_251794

/-- `(x, y)` is a representation `∑ xₙ ⊗ yₙ` of an element of `A ⊗̂ B`. -/
def IsRep {A B : Type} [NonUnitalNormedRing A] [NonUnitalNormedRing B]
    (x : ℕ → A) (y : ℕ → B) : Prop :=
  Summable (fun n => ‖x n‖ * ‖y n‖)

/-- Two representations give the same element of `A ⊗̂ B`. -/
def SameTensor {A B : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A] [NonUnitalNormedRing B]
    [NormedSpace ℂ B] (x : ℕ → A) (y : ℕ → B) (x' : ℕ → A) (y' : ℕ → B) : Prop :=
  ∀ β : A →L[ℂ] B →L[ℂ] ℂ, ∑' n, β (x n) (y n) = ∑' n, β (x' n) (y' n)

/-- The projective norm of the element `∑ xₙ ⊗ yₙ`. -/
noncomputable def projNorm {A B : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NonUnitalNormedRing B] [NormedSpace ℂ B] (x : ℕ → A) (y : ℕ → B) : ℝ :=
  sInf {r : ℝ | ∃ (c : ℕ → A) (d : ℕ → B), IsRep c d ∧ SameTensor c d x y ∧
    r = ∑' n, ‖c n‖ * ‖d n‖}

/-- The right-hand side `inf { ∑ ‖a aₙ‖ ‖bₙ‖ : m = ∑ aₙ ⊗ bₙ }` for `m = ∑ xₙ ⊗ yₙ`. -/
noncomputable def twisted {A B : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NonUnitalNormedRing B] [NormedSpace ℂ B] (a : A) (x : ℕ → A) (y : ℕ → B) : ℝ :=
  sInf {r : ℝ | ∃ (c : ℕ → A) (d : ℕ → B), IsRep c d ∧ SameTensor c d x y ∧
    r = ∑' n, ‖a * c n‖ * ‖d n‖}

theorem main : ∀ (A B : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] [CompleteSpace A] [NonUnitalNormedRing B] [NormedSpace ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace B]
    (a : A) (x : ℕ → A) (y : ℕ → B), IsRep x y →
    projNorm (fun n => a * x n) y = twisted a x y := by
  sorry

end OMA.S_mo_251794
