import Mathlib

/-!
# Is `G(D)` a lattice in `G(R)` for a discrete cocompact subring `D ⊂ R`?

Source: https://mathoverflow.net/questions/362776 (user130903, 11 June 2020).
Credit: @Andyi955

Let `R` be a locally compact ring (commutative with unit) and let `D ⊂ R` be a discrete cocompact
subring (cocompact means the additive group `R / D` is compact). Let `G` be a semisimple linear
algebraic group defined over `D`. The question asks whether `G(D)` is always a lattice in `G(R)`,
that is, whether `vol(G(D) \ G(R)) < ∞` for any Haar measure on `G(R)`.

## Encoding

* `R : Type` is a locally compact Hausdorff second-countable commutative unital topological ring
  (`[CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [LocallyCompactSpace R] [T2Space R]
  [SecondCountableTopology R]`).
* `D : Subring R` is a discrete cocompact subring: `DiscreteTopology D` (the subspace topology on
  `D` is discrete) and `CompactSpace (R ⧸ D.toAddSubgroup)` (the additive quotient `R / D` is
  compact).
* We take the split simply connected semisimple linear algebraic group `G = SL_n`
  (`Matrix.SpecialLinearGroup (Fin n)`) for any `n ≥ 2` (in particular `SL_2`). The subgroup
  `SL_n(D) ⊆ SL_n(R)` is `(Matrix.SpecialLinearGroup.map (n := Fin n) D.subtype).range`.
* For any Borel Haar measure `μ` on `SL_n(R)`, `SL_n(D)` having finite covolume in `SL_n(R)` is
  expressed by the existence of a measurable fundamental domain `F`
  (`MeasureTheory.IsFundamentalDomain`) for the left action of `SL_n(D)` on `SL_n(R)` with
  `μ F < ⊤`.
-/

namespace OMA.S_mo_362776

open MeasureTheory

/-- **MathOverflow #362776**: For every locally compact Hausdorff second-countable commutative
unital topological ring `R`, every discrete cocompact subring `D ⊂ R`, every `n ≥ 2`, and every
Borel Haar measure `μ` on `SL_n(R)`, does `SL_n(D)` have a fundamental domain of finite `μ`-measure
in `SL_n(R)`? -/
theorem main :
    ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
      [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
      (D : Subring R),
      DiscreteTopology D →
      CompactSpace (R ⧸ D.toAddSubgroup) →
      ∀ (n : ℕ), 2 ≤ n →
      ∀ [MeasurableSpace (Matrix.SpecialLinearGroup (Fin n) R)]
        [BorelSpace (Matrix.SpecialLinearGroup (Fin n) R)]
        (μ : Measure (Matrix.SpecialLinearGroup (Fin n) R)),
        μ.IsHaarMeasure →
        ∃ F : Set (Matrix.SpecialLinearGroup (Fin n) R),
          IsFundamentalDomain
            (Matrix.SpecialLinearGroup.map (n := Fin n) D.subtype).range F μ ∧
          μ F < ⊤ := by
  sorry

end OMA.S_mo_362776
