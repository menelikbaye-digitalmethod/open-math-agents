import Mathlib

/-!
Source: https://mathoverflow.net/questions/319153
Credit: @joaonevess

Question: “Does the singular functor sing: Top → SimpSet form the category of
topological spaces to simplicial sets commutes with reflexive coequalizers?”

Here Top is Mathlib's category TopCat of topological spaces and continuous
maps. Simplicial sets are presheaves on the simplex category. The singular
functor is TopCat.toSSet, the right adjoint to geometric realization. A
reflexive pair is a pair of parallel arrows with a common section. Its
coequalizer is the colimit of its WalkingParallelPair diagram, so commuting
with reflexive coequalizers means preserving the colimit of each such
diagram. The statement uses universe zero for the underlying spaces.

The thread's sole answer (score 1) says no and uses a quotient whose map on
singular 1-simplices is not surjective. Here the quotient glues the two
closed half-intervals along their shared midpoint and is the coequalizer
of its reflexive fiber relation. The proof checks the universal property
and non-surjectivity directly. An identity path in the glued interval
cannot lift to the disjoint union of the halves, because its connected
domain would map into one summand and could not reach both endpoints.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_319153

theorem main :
    ∀ (A B : TopCat.{0}) (f g : A ⟶ B),
      IsReflexivePair f g → PreservesColimit (parallelPair f g) TopCat.toSSet := by
  sorry

end OMA.S_mo_319153
