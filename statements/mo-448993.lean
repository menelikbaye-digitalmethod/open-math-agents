import Mathlib

/-!
# A symplectic quadratic module that is not a restriction of scalars

Source: wlad, https://mathoverflow.net/questions/448993 (June 16, 2023).
The question uses quadratic modules over a form ring, with no regularity
assumption. In Bak's convention (A. Bak, *On modules with quadratic forms*,
1969), a sesquilinear form `f` gives `h(x,y) = f(x,y) - f(y,x)` for the
identity involution and sign -1. The quadratic component takes values in
`R / Λ` and hence is zero when `Λ = R`.

Here `R = M = 𝔽₂`. We exhibit such a defining bilinear form `f` (even with
`h = 0`) for which the underlying additive group has no unital right action
of `M₂(R)` whatsoever. In particular the module with these quadratic data
cannot be obtained, even up to isomorphism, by restriction along the scalar
inclusion, regardless of the choice of quadratic data on the matrix side.
Right modules are expressed as left modules over the opposite ring.
-/

namespace OMA.S_mo_448993

abbrev K := ZMod 2
abbrev A := Matrix (Fin 2) (Fin 2) K

theorem main : ∃ f : K →ₗ[K] K →ₗ[K] K,
    (∀ x y, f x y - f y x = 0) ∧ IsEmpty (Module Aᵐᵒᵖ K) := by
  sorry

end OMA.S_mo_448993
