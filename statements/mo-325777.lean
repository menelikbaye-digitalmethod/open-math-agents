import Mathlib

/-!
# Simple coalgebra under base change

Source: https://mathoverflow.net/questions/325777
Credit: @faddat

The question: *Let `C` be a simple coalgebra over a field `k` of characteristic `0`. Let `K` be a
field extension of `k`. Is the coalgebra `C ⊗_k K` over `K` simple?*

Definitions and interpretation choices.

* A coalgebra over `k` is a `k`-module `C` with a Mathlib `Coalgebra k C` structure
  (coassociative comultiplication `Δ : C → C ⊗ C` and counit `ε : C → k`).
* A subcoalgebra of `C` is a `k`-submodule `D` with `Δ(D) ⊆ D ⊗ D`, where `D ⊗ D` is regarded
  inside `C ⊗ C` as the image of the map `D ⊗ D → C ⊗ C` induced by the inclusion (over a field
  this map is injective): `IsSubcoalgebra`.
* `C` is simple if `C ≠ 0` and its only subcoalgebras are `0` and `C`: `IsSimpleCoalgebra`.
* The base change is written `K ⊗[k] C` (scalars on the left, canonically isomorphic to
  `C ⊗_k K`), with Mathlib's base-change coalgebra structure `TensorProduct.instCoalgebra` over
  `K`: `Δ(a ⊗ c) = (a ⊗ c₁) ⊗_K (1 ⊗ c₂)` and `ε(a ⊗ c) = ε(c) a`.
* `K` is a field extension of `k`: `[Field k] [Field K] [Algebra k K]`.

`main` is the asked claim: simplicity is preserved by every base field extension.

(The claim is false, as noted in a comment on the question: simple coalgebras are dual to simple
algebras, and the `ℝ`-coalgebra dual to the `ℝ`-algebra `ℂ` is simple but does not stay simple
after base change to `ℂ`.)
-/

namespace OMA.S_mo_325777

open scoped TensorProduct

/-- `D` is a subcoalgebra of `C`: the comultiplication maps `D` into (the image of) `D ⊗ D`. -/
def IsSubcoalgebra (R C : Type) [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
    (D : Submodule R C) : Prop :=
  ∀ x ∈ D, Coalgebra.comul (R := R) x ∈ LinearMap.range (TensorProduct.map D.subtype D.subtype)

/-- `C` is a simple coalgebra: it is nonzero and has no subcoalgebras other than `0` and `C`. -/
def IsSimpleCoalgebra (R C : Type) [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] : Prop :=
  Nontrivial C ∧ ∀ D : Submodule R C, IsSubcoalgebra R C D → D = ⊥ ∨ D = ⊤

/-- A simple coalgebra over a field of characteristic `0` stays simple after any base field
extension. -/
theorem main : ∀ (k K : Type) [Field k] [Field K] [CharZero k] [Algebra k K]
    (C : Type) [AddCommGroup C] [Module k C] [Coalgebra k C],
    IsSimpleCoalgebra k C → IsSimpleCoalgebra K (K ⊗[k] C) := by
  sorry

end OMA.S_mo_325777
