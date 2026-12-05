import Mathlib

/-!
# Dense collapse embeddings into projection posets of non-type-I factors

Source: https://mathoverflow.net/questions/254858 (Doug McLellan, 2016-11-16; CC BY-SA).
Credit: @Toolbloxindex

For every non-type-I factor $R$ acting on a separable Hilbert space, the question is: Must there exist an order-embedding $\phi : C \rightarrow P^+(R)$ whose range is order-dense in the sense relevant to forcing (namely for all $x \in P^+(R)$ there exists $c \in C$ such that $\phi(c) \leq x$)?

Conventions: The Hilbert space is a nonzero, complete, separable complex inner product space. Mathlib's `VonNeumannAlgebra` uses unital star subalgebras of bounded operators equal to their bicommutants. A factor has scalar center, and a factor is non-type-I when its poset of nonzero projections has no minimal element. Projections are Mathlib `IsStarProjection` operators. Each nonzero projection is represented by its range submodule, ordered by inclusion. The continuum is the initial ordinal of `Cardinal.continuum` in universe zero. The conditions of $C$ are graphs of finite lists of ordinals strictly below that ordinal, indexed from zero by natural numbers. `OrderDual` gives reverse graph inclusion. The embedding uses Mathlib `OrderEmbedding`, with density expressed by the stated pointwise inequality.

Not stated here: The completeness of the full projection lattice, the forcing equivalence consequence, the existence of embeddings preserving unbounded descending chains, the speculation about other forcing posets, and the answer's conditional cases.
-/

namespace OMA.S_mo_254858

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The center consists of complex scalar multiples of the identity operator. -/
def HasScalarCenter (R : VonNeumannAlgebra H) : Prop :=
  ∀ a : H →L[ℂ] H, ((a ∈ R ∧ a ∈ R.commutant) →
    ∃ z : ℂ, a = algebraMap ℂ (H →L[ℂ] H) z)

/-- The ranges of the nonzero orthogonal projections in `R`, ordered by inclusion. -/
abbrev NonzeroProjectionRanges (R : VonNeumannAlgebra H) :=
  {U : Submodule ℂ H // ∃ p : H →L[ℂ] H,
    p ∈ R ∧ IsStarProjection p ∧ p ≠ 0 ∧ p.toLinearMap.range = U}

/-- An ordinal strictly below the initial ordinal of the continuum. -/
abbrev ContinuumOrdinal := {a : Ordinal.{0} // a < Cardinal.continuum.{0}.ord}

/-- The graph of a finite sequence with its natural-number indices starting at zero. -/
def sequenceGraph {α : Type*} (s : List α) : Set (ℕ × α) :=
  {p | s[p.1]? = some p.2}

/-- Finite sequences of ordinals below the continuum, ordered by reverse graph inclusion. -/
abbrev CollapsePoset := OrderDual (↥(Set.range (sequenceGraph (α := ContinuumOrdinal))))

theorem main :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Nontrivial H] [TopologicalSpace.SeparableSpace H] (R : VonNeumannAlgebra H),
      (HasScalarCenter R →
        ((∀ p : NonzeroProjectionRanges R, ¬ IsMin p) →
          ∃ φ : CollapsePoset ↪o NonzeroProjectionRanges R,
            ∀ x : NonzeroProjectionRanges R, ∃ c : CollapsePoset, φ c ≤ x)) := by
  sorry

end OMA.S_mo_254858
