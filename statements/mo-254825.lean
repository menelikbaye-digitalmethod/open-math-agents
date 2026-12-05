import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Semisimple Lie algebras and the commutator algebra

Source: https://mathoverflow.net/questions/254825 (16 Nov 2016).

Let `A` be an associative unital `k`-algebra over a field `k` of characteristic zero, viewed as a
Lie algebra under the commutator bracket `[x, y] = x * y - y * x`. Let `P` be a finite-dimensional
simple Lie subalgebra of `A`, and let `Q` be a finite-dimensional `P`-submodule of `A` (under the
commutator action `p · q = [p, q]`) with `P ⊆ Q` and `dim_k (Q / P) ≥ 2`. Suppose there is a
`P`-module homomorphism `δ : Q → P ⊗_k P` with `ker δ = P`, where `P` acts on `P ⊗_k P` by
`p · (x ⊗ y) = [p, x] ⊗ y + x ⊗ [p, y]`.

The question asks whether one can always choose linearly independent elements `z, w ∈ Q \ P` such
that `(δ ⊗ id) ([δ z, 1 ⊗ w + w ⊗ 1] + [1 ⊗ z + z ⊗ 1, δ w]) ≠ 0` in `A ⊗_k A ⊗_k A`.

Note: For every `p₁, p₂ ∈ P` and `w ∈ Q`, the commutator
`[p₁ ⊗ p₂, 1 ⊗ w + w ⊗ 1] = [p₁, w] ⊗ p₂ + p₁ ⊗ [p₂, w]` lies in the image of the canonical
embedding `ιQA : Q ⊗_k A ↪ A ⊗_k A` (which is injective over any field `k`), so the preimage
`u : Q ⊗_k A` is unique and `δId u ≠ 0` expresses `(δ ⊗ id)(...) ≠ 0` faithfully.
-/

namespace OMA.S_mo_254825

open scoped TensorProduct

theorem main :
    ∀ (k : Type) [Field k] [CharZero k] (A : Type) [Ring A] [Algebra k A],
      letI : LieRing A := LieRing.ofAssociativeRing
      ∀ (P : LieSubalgebra k A) [FiniteDimensional k P] [LieAlgebra.IsSimple k P]
        (Q : LieSubmodule k P A) [FiniteDimensional k Q],
        P.toSubmodule ≤ Q.toSubmodule →
        2 ≤ Module.finrank k (Q.toSubmodule ⧸ P.toSubmodule.comap Q.toSubmodule.subtype) →
        ∀ (δ : Q →ₗ⁅k, P⁆ (P ⊗[k] P)),
          (∀ q : Q, δ q = 0 ↔ (q : A) ∈ P) →
          let ιPP : (P ⊗[k] P) →ₗ[k] (A ⊗[k] A) :=
            TensorProduct.map P.toSubmodule.subtype P.toSubmodule.subtype
          let ιQA : (Q ⊗[k] A) →ₗ[k] (A ⊗[k] A) :=
            TensorProduct.map Q.toSubmodule.subtype LinearMap.id
          let δId : (Q ⊗[k] A) →ₗ[k] ((A ⊗[k] A) ⊗[k] A) :=
            TensorProduct.map (ιPP.comp δ.toLinearMap) LinearMap.id
          ∃ z w : Q, (z : A) ∉ P ∧ (w : A) ∉ P ∧ LinearIndependent k ![z, w] ∧
            ∃ u : Q ⊗[k] A,
              ιQA u =
                (ιPP (δ z) * ((1 : A) ⊗ₜ[k] (w : A) + (w : A) ⊗ₜ[k] (1 : A)) -
                  ((1 : A) ⊗ₜ[k] (w : A) + (w : A) ⊗ₜ[k] (1 : A)) * ιPP (δ z)) +
                (((1 : A) ⊗ₜ[k] (z : A) + (z : A) ⊗ₜ[k] (1 : A)) * ιPP (δ w) -
                  ιPP (δ w) * ((1 : A) ⊗ₜ[k] (z : A) + (z : A) ⊗ₜ[k] (1 : A))) ∧
              δId u ≠ 0 := by
  sorry

end OMA.S_mo_254825
