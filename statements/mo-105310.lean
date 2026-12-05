import Mathlib

open scoped LaurentSeries RatFunc

/-!
# Finite extensions of ℚ_p and k((t))

Source: https://mathoverflow.net/questions/105310 (Cyrille Corpet, 23 August 2012).

The question asks whether there is any finite extension of `ℚ_p` which is not the completion of
a finite extension of `ℚ` at some place over `p`, and analogously in equicharacteristic, for
`k = AlgebraicClosure (ZMod p)`, whether there is any finite extension of `k((t))` which does not
arise from a finite extension of `k(t)`.

The answer to both questions is negative: every such finite extension `L` contains a dense subfield
`K` that is finite-dimensional over `ℚ` (respectively `k(t)`), so `L` is the completion of `K` at
the restricted valuation.
-/

namespace OMA.S_mo_105310

/-- Every finite extension `L` of `ℚ_[p]` contains a finite extension `K` of `ℚ` that is dense in
`L` (for the canonical `ℚ_[p]`-vector-space topology on `L`), and for `k = AlgebraicClosure (ZMod p)`,
every finite extension `L` of `k⸨X⸩` contains a finite extension `K` of `RatFunc k` that is dense in
`L` (for the canonical `k⸨X⸩`-vector-space topology on `L`). -/
theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L],
      let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
      let : TopologicalSpace L := moduleTopology ℚ_[p] L
      ∃ K : IntermediateField ℚ L, FiniteDimensional ℚ K ∧ Dense (K : Set L)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (L : Type) [Field L]
      [Algebra (AlgebraicClosure (ZMod p))⸨X⸩ L]
      [FiniteDimensional (AlgebraicClosure (ZMod p))⸨X⸩ L],
      let : Algebra (RatFunc (AlgebraicClosure (ZMod p))) L :=
        Algebra.compHom L (algebraMap (RatFunc (AlgebraicClosure (ZMod p)))
          (AlgebraicClosure (ZMod p))⸨X⸩)
      let : TopologicalSpace L := moduleTopology (AlgebraicClosure (ZMod p))⸨X⸩ L
      ∃ K : IntermediateField (RatFunc (AlgebraicClosure (ZMod p))) L,
        FiniteDimensional (RatFunc (AlgebraicClosure (ZMod p))) K ∧ Dense (K : Set L)) := by
  sorry

end OMA.S_mo_105310
