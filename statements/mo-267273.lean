import Mathlib

/-!
# Simultaneous representations of elements of projective tensor products

Source: https://mathoverflow.net/questions/267273
Credit: @xor2k

The post: 'Let E,F be Banach spaces and consider the projective tensor product E ⊗^ F. If
tau in E ⊗^ F with ||tau|| < 1 then by definition we can find (x_n) in E and (y_n) in F with
tau = sum_n x_n ⊗ y_n, sum_n ||x_n|| ||y_n|| < 1. Now suppose T,S are (bounded) operators on
E, F respectively, so that T ⊗ S acts on E ⊗^ F. Suppose ||(T ⊗ S) tau|| < 1 as well as
||tau|| < 1. Can we find a representation tau = sum_n x_n ⊗ y_n with both
sum_n ||x_n|| ||y_n|| < 1, sum_n ||T(x_n)|| ||S(y_n)|| < 1?'

`main` is the positive claim, for all real Banach spaces and all bounded operators.

Reading choices.
* Scalars are the real numbers (the post does not name the field).
* Mathlib has no completed projective tensor product, so elements of `E ⊗^ F` are handled
  through their representations. A representation is a pair of sequences `x : ℕ → E`,
  `y : ℕ → F` with `∑ ‖x n‖ * ‖y n‖` convergent; it defines the element `∑ x n ⊗ y n`.
  Two representations define the same element of `E ⊗^ F` if and only if every bounded
  bilinear form takes the same value on them (`SameTensor`): the dual of `E ⊗^ F` is the
  space of bounded bilinear forms on `E × F`, and the dual separates points (Hahn-Banach).
* `‖tau‖ < 1` is, by the definition of the projective norm quoted in the post, the existence
  of a representation `(a, b)` of `tau` with cost `< 1`; so `tau` is given by `(a, b)`.
* `(T ⊗ S) tau` is represented by `(T ∘ a, S ∘ b)`; `‖(T ⊗ S) tau‖ < 1` says that some
  representation `(c, d)` of that element has cost `< 1`.
* The conclusion asks for one representation `(x, y)` of `tau` with cost `< 1` such that
  `∑ ‖T (x n)‖ * ‖S (y n)‖` (which converges automatically; this is recorded explicitly
  because Lean's `tsum` of a divergent series is `0`) is `< 1` as well.
* The 'Motivation' paragraph (Hilbert space, `T = S⁻¹` positive) is not part of the claim.

Live page (fetched 2026-11-29): no answers; one comment, which only asks whether the case
`E = F = ℓ_1(J)` is known. Nothing on the page settles the question.
-/

namespace OMA.S_mo_267273

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `(x, y)` is an absolutely convergent representation `∑ x n ⊗ y n`. -/
def IsRep (x : ℕ → E) (y : ℕ → F) : Prop :=
  Summable fun n => ‖x n‖ * ‖y n‖

/-- The cost `∑ ‖x n‖ * ‖y n‖` of a representation. -/
noncomputable def cost (x : ℕ → E) (y : ℕ → F) : ℝ :=
  ∑' n, ‖x n‖ * ‖y n‖

/-- The representations `(x, y)` and `(x', y')` define the same element of the projective
tensor product: all bounded bilinear forms agree on them. -/
def SameTensor (x : ℕ → E) (y : ℕ → F) (x' : ℕ → E) (y' : ℕ → F) : Prop :=
  ∀ φ : E →L[ℝ] F →L[ℝ] ℝ, ∑' n, φ (x n) (y n) = ∑' n, φ (x' n) (y' n)

/-- If `tau` and `(T ⊗ S) tau` both have projective norm `< 1`, then a single representation
of `tau` witnesses both. -/
theorem main :
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (T : E →L[ℝ] E) (S : F →L[ℝ] F)
      (a : ℕ → E) (b : ℕ → F) (c : ℕ → E) (d : ℕ → F),
      IsRep a b → cost a b < 1 →
      IsRep c d → cost c d < 1 →
      SameTensor (fun n => T (a n)) (fun n => S (b n)) c d →
      ∃ (x : ℕ → E) (y : ℕ → F),
        IsRep x y ∧ cost x y < 1 ∧ SameTensor x y a b ∧
        IsRep (fun n => T (x n)) (fun n => S (y n)) ∧
        cost (fun n => T (x n)) (fun n => S (y n)) < 1 := by
  sorry

end OMA.S_mo_267273
