import Mathlib

/-!
# No embedding of sp(2n-2) into so(2n)

Source: https://mathoverflow.net/questions/452983
Credit: Sudharsan Rajendiran

The question asks whether the complex symplectic Lie algebra `sp(2n-2, ℂ)` (type `C_{n-1}`)
embeds into the complex orthogonal Lie algebra `so(2n, ℂ)` (type `D_n`); the asker suspects
not. For `n = 2` and `n = 3` such embeddings exist (`sp(2) = sl(2)` embeds in
`so(4) = sl(2) × sl(2)`, and `sp(4) ≅ so(5)` embeds in `so(6)`), so we add the hypothesis
`4 ≤ n` and state the asker's expected negative answer for all `n ≥ 4`.

Conventions: `sp(2m, ℂ)` is Mathlib's `LieAlgebra.Symplectic.sp (Fin m) ℂ` (matrices indexed
by `Fin m ⊕ Fin m`, skew-adjoint for the standard symplectic form), `so(2n, ℂ)` is
`LieAlgebra.Orthogonal.so (Fin (2 * n)) ℂ` (skew-symmetric matrices; over `ℂ` every
nondegenerate symmetric form gives an isomorphic Lie algebra). An embedding is an injective
Lie algebra homomorphism over `ℂ`.
-/

namespace OMA.S_mo_452983

theorem main :
    ∀ n : ℕ, 4 ≤ n →
      ¬ ∃ f : LieAlgebra.Symplectic.sp (Fin (n - 1)) ℂ →ₗ⁅ℂ⁆
          LieAlgebra.Orthogonal.so (Fin (2 * n)) ℂ,
        Function.Injective f := by
  sorry

end OMA.S_mo_452983
