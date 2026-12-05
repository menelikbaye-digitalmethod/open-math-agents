import Mathlib

/-!
# Tensor product construction for mutually unbiased bases

Afonso S. Bandeira, Nikolaus Doppelbauer, and Dmitriy Kunisky,
*Dual bounds for the positive definite functions approach to mutually
unbiased bases*, Proposition 1.4.
https://arxiv.org/abs/2202.13259

A family of orthonormal bases is represented by matrices whose columns
are the basis vectors. Mutual unbiasedness means that the entries of each
cross Gram matrix have modulus equal to the inverse square root of the
dimension. Families of the same size in two spaces give a family of that
size in the product dimension, yielding the stated minimum bound.
-/

namespace OMA.S_arxiv_2202_13259

open scoped Matrix

def UnbiasedFamily (V : Type) [Fintype V] [DecidableEq V] (k : ℕ)
    (U : Fin k → Matrix V V ℂ) : Prop :=
  (∀ i, U i ∈ Matrix.unitaryGroup V ℂ) ∧
  ∀ i j, i ≠ j → ∀ a b, ‖((U i)ᴴ * U j) a b‖ = 1 / Real.sqrt (Fintype.card V : ℝ)

theorem main : ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nonempty V] [Nonempty W] (k : ℕ),
    (∃ U, UnbiasedFamily V k U) → (∃ U, UnbiasedFamily W k U) →
    ∃ U, UnbiasedFamily (V × W) k U := by
  sorry

end OMA.S_arxiv_2202_13259
