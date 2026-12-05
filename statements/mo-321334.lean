import Mathlib

/-!
# Dimension of a tangent space of the normalization of a domain

Source: https://mathoverflow.net/questions/321334 (John Z., 20 January 2019).
Credit: @Andyi955

Let `A` be a finitely generated commutative domain over an algebraically closed field `k`, and let
`B` be the normalization of `A` (the integral closure of `A` in its field of fractions). Let `m`
be a maximal ideal in `A`, and let `m'` be a maximal ideal in `B` lying over `m`. The question asks
whether `dim_k (m / m^2) ≥ dim_k (m' / (m')^2)` always holds.

## Encoding

* `k` is an algebraically closed field (`[Field k] [IsAlgClosed k]`).
* `A` is a finitely generated commutative `k`-domain
  (`[CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]`).
* The normalization `B` of `A` is `integralClosure A (FractionRing A)`, equipped with its
  canonical `k`-algebra and `A`-algebra structures.
* `m : Ideal A` and `m' : Ideal (integralClosure A (FractionRing A))` are maximal ideals
  (`[m.IsMaximal]`, `[m'.IsMaximal]`) with `m'` lying over `m` (`[m'.LiesOver m]`).
* The cotangent spaces `m / m^2` and `m' / (m')^2` are encoded via Mathlib's `Ideal.Cotangent`,
  and their `k`-dimensions via `Module.finrank k`. Since `A` is finitely generated over `k`, both
  `A` and its normalization `B` are Noetherian with residue fields isomorphic to `k`, so both
  cotangent spaces are finite-dimensional over `k`.
-/

namespace OMA.S_mo_321334

/-- **MathOverflow #321334**: For every algebraically closed field `k`, every finitely generated
commutative `k`-domain `A`, every maximal ideal `m` of `A`, and every maximal ideal `m'` of the
normalization `integralClosure A (FractionRing A)` lying over `m`, we have
`Module.finrank k m'.Cotangent ≤ Module.finrank k m.Cotangent`. -/
theorem main :
    ∀ (k A : Type) [Field k] [IsAlgClosed k]
      [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
      (m : Ideal A) [m.IsMaximal]
      (m' : Ideal (integralClosure A (FractionRing A))) [m'.IsMaximal] [m'.LiesOver m],
      Module.finrank k m'.Cotangent ≤ Module.finrank k m.Cotangent := by
  sorry

end OMA.S_mo_321334
