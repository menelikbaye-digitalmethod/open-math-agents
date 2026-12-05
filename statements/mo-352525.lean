import Mathlib

/-!
# Tensor product of fields 2

Source: https://mathoverflow.net/questions/352525 (Mare, 12 February 2020)

Let `K₁` and `K₂` be finite field extensions of a field `k`. Must the tensor product
`K₁ ⊗[k] K₂` be isomorphic as a ring to a product of group algebras over fields?

Conventions:
* Group algebras over fields are formalized as `MonoidAlgebra (E i) (G i)` for fields `E i`
  and groups `G i`.
* Allowing arbitrary index types `ι`, arbitrary fields `E i`, arbitrary groups `G i`, and
  ring isomorphisms `≃+*` (without requiring `k`-linearity or finiteness of `ι` or `G i`)
  gives the weakest plausible positive statement.
-/

namespace OMA.S_mo_352525

open scoped TensorProduct

theorem main :
    ∀ (k K₁ K₂ : Type) [Field k] [Field K₁] [Field K₂]
      [Algebra k K₁] [Algebra k K₂] [FiniteDimensional k K₁] [FiniteDimensional k K₂],
      ∃ (ι : Type) (E : ι → Type) (G : ι → Type)
        (_ : ∀ i, Field (E i)) (_ : ∀ i, Group (G i)),
        Nonempty ((K₁ ⊗[k] K₂) ≃+* ∀ i : ι, MonoidAlgebra (E i) (G i)) := by
  sorry

end OMA.S_mo_352525
