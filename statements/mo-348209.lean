import Mathlib

/-!
# MathOverflow 348209

Source: https://mathoverflow.net/questions/348209

Let `A` be an algebra of finite global dimension. The Euler form of an
indecomposable `A`-module `M` is `ψ(M) = ∑_{k ≥ 0} (-1)^k dim Ext^k_A(M, M)`.
`M` is Euler trivial if `ψ(M) = dim End_A(M)`. The question is whether the
vanishing of `Ext^i_A(M, M)` for all `i > 0` and all indecomposable modules
`M` is equivalent to every indecomposable module being Euler trivial.

The source writes `dim` for a numerical dimension, so the statement is
phrased for modules (over a field `k`) for which the relevant `Ext` groups
and endomorphism rings are finite-dimensional `k`-vector spaces. Finite
global dimension is expressed by a uniform bound `n` on projective
dimension, and the Euler sum then runs up to that bound.
-/

open CategoryTheory CategoryTheory.Abelian

namespace OMA.S_mo_348209

theorem main :
    ∀ (k A : Type) [Field k] [Ring A] [Algebra k A] (n : ℕ),
      (∀ M : ModuleCat A, projectiveDimension M ≤ n) →
        ((∀ (M : Type) [AddCommGroup M] [Module A M] [Module k M]
            [IsScalarTower k A M] [FiniteDimensional k M],
            (∀ i : ℕ, FiniteDimensional k
              (Ext (ModuleCat.of A M) (ModuleCat.of A M) i)) →
            FiniteDimensional k (Module.End A M) →
            Indecomposable (ModuleCat.of A M) →
              ∀ i : ℕ, 0 < i →
                Subsingleton (Ext (ModuleCat.of A M) (ModuleCat.of A M) i)) ↔
          (∀ (M : Type) [AddCommGroup M] [Module A M] [Module k M]
            [IsScalarTower k A M] [FiniteDimensional k M],
            (∀ i : ℕ, FiniteDimensional k
              (Ext (ModuleCat.of A M) (ModuleCat.of A M) i)) →
            FiniteDimensional k (Module.End A M) →
            Indecomposable (ModuleCat.of A M) →
              (∑ i ∈ Finset.range (n + 1),
                  (-1 : ℤ) ^ i *
                    (Module.finrank k
                      (Ext (ModuleCat.of A M) (ModuleCat.of A M) i) : ℤ)) =
                Module.finrank k (Module.End A M))) := by
  sorry

end OMA.S_mo_348209
