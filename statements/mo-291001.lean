import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# tensor products of noetherian domains

Source: https://mathoverflow.net/questions/291001.
Credit: @yhay81

The question asks when the tensor product of two non-commutative Noetherian domains is again a
Noetherian domain. A comment on the question says that over an algebraically closed field the
commutative case is fine, and that the problem arises over a field `K` that is not algebraically
closed: "if `L` is a finite extension of `K` then `L ⊗_K L` is not a domain".

Stated here: that remark, for a proper finite extension (for `L = K` the tensor product is `K`,
a domain, so the extension must be proper): if `L / K` is a field extension with
`1 < [L : K] < ∞`, then the `K`-algebra `L ⊗_K L` is not a domain.

Not stated here: the actual question about non-commutative Noetherian domains and rings of
fractions, and the other claims in the comments.
-/

namespace OMA.S_mo_291001

open TensorProduct

/-- For a proper finite field extension `L / K`, `L ⊗_K L` is not a domain. -/
theorem main :
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L], FiniteDimensional K L →
      1 < Module.finrank K L → ¬ IsDomain (L ⊗[K] L) := by
  sorry

end OMA.S_mo_291001
