import Mathlib

/-!
# Bi-invariant Riemannian metrics on So(n)

Source: https://mathoverflow.net/questions/126421
Credit: @thomasfredrickson

Known result: Robert Bryant stated the answer in a comment
(https://mathoverflow.net/questions/126421#comment325937_126421): for n = 4 there is a
2-parameter family of bi-invariant metrics on SO(4), since so(4) ≅ so(3) ⊕ so(3).

The post: the inner product `⟨X, Y⟩ = -1/2 tr(XY)` on the Lie algebra so(n) of skew-symmetric
matrices is Ad-invariant, so it defines a bi-invariant metric on SO(n). Are there any other
non-trivial bi-invariant metrics on SO(n)?

`main` is the claim that there are no others: for every `n`, every bi-invariant metric on SO(n)
is a constant multiple of the one above.

Formalization notes:
* A bi-invariant Riemannian metric on the connected Lie group SO(n) is the same thing as an inner
  product on its Lie algebra so(n) that is invariant under `Ad(g) X = g X gᵀ` for every
  `g ∈ SO(n)` (this is the description the post itself uses).
* so(n) is Mathlib's `LieAlgebra.Orthogonal.so (Fin n) ℝ` (real `n × n` matrices with
  `Xᵀ = -X`) and SO(n) is `Matrix.specialOrthogonalGroup (Fin n) ℝ`.
* An inner product is a symmetric, positive definite real bilinear form.
* "Non-trivial" is read as "not a constant multiple of `-1/2 tr(XY)`".
* The second question of the post (comparison with a metric built from a fibration) is not
  precise enough to formalize and is not included.
-/

namespace OMA.S_mo_126421

open Matrix

/-- The Lie algebra so(n) of real skew-symmetric `n × n` matrices. -/
abbrev so (n : ℕ) := LieAlgebra.Orthogonal.so (Fin n) ℝ

/-- `B` is an Ad(SO(n))-invariant inner product on so(n), i.e. a bi-invariant metric on SO(n). -/
def IsBiInvariantMetric (n : ℕ) (B : LinearMap.BilinForm ℝ (so n)) : Prop :=
  (∀ X Y : so n, B X Y = B Y X) ∧
  (∀ X : so n, X ≠ 0 → 0 < B X X) ∧
  (∀ g ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ X Y X' Y' : so n,
    (X' : Matrix (Fin n) (Fin n) ℝ) = g * X * gᵀ →
    (Y' : Matrix (Fin n) (Fin n) ℝ) = g * Y * gᵀ → B X' Y' = B X Y)

theorem main : ∀ n : ℕ, ∀ B : LinearMap.BilinForm ℝ (so n), IsBiInvariantMetric n B →
    ∃ c : ℝ, ∀ X Y : so n,
      B X Y = c * (-(1 / 2) * trace ((X : Matrix (Fin n) (Fin n) ℝ) * (Y : Matrix (Fin n) (Fin n) ℝ))) := by
  sorry

end OMA.S_mo_126421
