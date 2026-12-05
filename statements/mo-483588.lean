import Mathlib

/-!
# MathOverflow 483588: Automorphism-invariant probability measure on the space of minimal colorings of a graph

Source: https://mathoverflow.net/questions/483588
Credit: @YevhenDiachenko0

The post: let `Γ` be a connected graph of chromatic number `d`, of bounded valence, admitting a
cocompact action of `Aut(Γ)` (a Cayley graph of a finitely generated group is given only as an
example), and let `C_d(Γ) ⊆ [d]^{V(Γ)}` be the compact space of proper `d`-colourings. Is there an
`Aut(Γ)`-invariant Borel probability measure on `C_d(Γ)`?

Conventions. Graphs are simple graphs on an arbitrary type. Bounded valence: the neighbour sets
have cardinality at most a fixed natural number `D` (`Set.encard`, so they are finite). Cocompact:
finitely many vertex orbits, i.e. a finite set of vertices meets every `Aut(Γ)`-orbit. A measure on
`C_d(Γ)` is given as a measure `μ` on the product space `V → Fin d` (product of discrete spaces,
Borel sigma-algebra `borel _`) of total mass `1` that gives mass `0` to the open set of improper
colourings; this is the same as a Borel probability measure on the closed subspace `C_d(Γ)`.
Invariance: the pushforward of `μ` under `c ↦ c ∘ φ` is `μ` for every automorphism `φ`.
The statement is the universal claim; it is false (refuted in the proof file by a graph built on
the Cayley tree of the free group of rank two, with `d = 5`).
-/

namespace OMA.S_mo_483588

theorem main : ∀ (V : Type) (Γ : SimpleGraph V) (d : ℕ), Γ.Connected → Γ.chromaticNumber = d →
    (∃ D : ℕ, ∀ v, (Γ.neighborSet v).encard ≤ D) →
    (∃ S : Finset V, ∀ v, ∃ φ : Γ ≃g Γ, ∃ s ∈ S, φ s = v) →
    ∃ μ : @MeasureTheory.Measure (V → Fin d) (borel (V → Fin d)),
      μ Set.univ = 1 ∧ μ {c | ∃ u v, Γ.Adj u v ∧ c u = c v} = 0 ∧
      ∀ φ : Γ ≃g Γ,
        @MeasureTheory.Measure.map _ _ (borel _) (borel _) (fun c => c ∘ φ) μ = μ := by
  sorry

end OMA.S_mo_483588
