import Mathlib

/-!
# Haar measurable sets and quotient maps

Source: https://mathoverflow.net/questions/164345 (B. Krull, 25 April 2014).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> Let `G` be a locally compact Hausdorff group with a Haar measure `μ`, let `H` be a closed
> normal subgroup of `G`, and let `q: G → G/H` be the quotient homomorphism. Let `ν` be a Haar
> measure on the locally compact Hausdorff group `G/H`.
>
> My question is this: if `E` is a union of cosets of `H` in `G` that is `μ`-measurable (if
> necessary, `E` can be assumed to be a Borel set); must then `q(E)` be `ν`-measurable?
> [...]
> If the answer is negative in general, does it hold at least if `G` is abelian or compact?

Model and reading choices (for the reviewer):

* Only the compact case of the last sentence is formalized: `G` is a compact Hausdorff
  topological group. The general locally compact (not second countable) case and the abelian
  case are not formalized (they have no answer on the source page).
* `G` carries its Borel σ-algebra (`BorelSpace G`) and `μ` is any Haar measure on `G`.
* The quotient `G/H` is modelled as an abstract Hausdorff topological group `Q` with its
  Borel σ-algebra (`BorelSpace Q`) and a continuous, surjective, open homomorphism
  `q : G →* Q`; such a `q` identifies `Q` with `G/H` as topological groups, where
  `H = ker q` is a closed normal subgroup, and every `G/H` arises this way. This is done to
  use the Borel σ-algebra on `G/H`: Mathlib's instance on `G ⧸ H` is the σ-algebra coinduced
  by the quotient map, for which the claim would hold trivially.
* `ν` is any Haar measure on `Q`.
* `E` is a union of cosets of `H`: read as `q ⁻¹' (q '' E) = E`.
* `μ`-measurable and `ν`-measurable are read as measurable for the completed measures,
  i.e. `NullMeasurableSet`.
-/

namespace OMA.S_mo_164345

open MeasureTheory

/-- The compact case: if `G` is a compact Hausdorff group, `q : G → Q ≅ G/H` the quotient map,
and `E ⊆ G` is a `μ`-measurable union of cosets of `H = ker q`, then `q(E)` is
`ν`-measurable. -/
theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
      [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q) [ν.IsHaarMeasure]
      (q : G →* Q), Continuous q → Function.Surjective q → IsOpenMap q →
      ∀ E : Set G, NullMeasurableSet E μ → q ⁻¹' (q '' E) = E →
        NullMeasurableSet (q '' E) ν := by
  sorry

end OMA.S_mo_164345
