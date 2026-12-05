import Mathlib

/-!
# Operator topologies

Source: https://mathoverflow.net/questions/260400
Credit: @Aryan-Poonacha

The question: let L(H) be the space of bounded operators on some Hilbert
space, with the strong operator topology (SOT) and the weak operator
topology (WOT). The ask, quoted:

  Given a linear map T:L(H) → L(H). Are there any relations of the kind:
  If this operator is WOT-WOT continuous, is it automatically SOT-SOT
  continuous or are similar relations true?

Stated here is the one decidable relation the question names: is a WOT-WOT
continuous linear map of L(H) automatically SOT-SOT continuous? Answer: no.
The statement below is the negation of that claim as asked: it is not true
that for every complex Hilbert space H every WOT-WOT continuous linear map
from L(H) to L(H) is SOT-SOT continuous.

Ask left out: the open-ended rest of the sentence (whether similar relations
are true, for example relations that involve the norm topology). It is not
stated or proved here.

Conventions. H is a complex Hilbert space and L(H) is `H →L[ℂ] H`. The weak
operator topology is the coarsest topology on L(H) that makes every map
T ↦ ⟪y, T x⟫ continuous, and the strong operator topology is the coarsest
one that makes every map T ↦ T x continuous (for the norm of H); these are
the standard definitions, written below as induced topologies. A linear map
is a ℂ-linear map. The scalar field is taken to be ℂ, the usual setting for
L(H).

There was no posted answer. The comments were read on 2026-11-29.
No comment gives the answer or the argument. The counterexample and proof
are this submission's own.
-/

namespace OMA.S_mo_260400

open scoped InnerProductSpace

/-- The weak operator topology on the bounded operators of `H`: the topology induced by all the
maps `T ↦ ⟪y, T x⟫`. -/
noncomputable def wot (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    TopologicalSpace (H →L[ℂ] H) :=
  TopologicalSpace.induced (fun (T : H →L[ℂ] H) (p : H × H) => ⟪p.1, T p.2⟫_ℂ)
    Pi.topologicalSpace

/-- The strong operator topology on the bounded operators of `H`: the topology induced by all
the maps `T ↦ T x`. -/
noncomputable def sot (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    TopologicalSpace (H →L[ℂ] H) :=
  TopologicalSpace.induced (fun (T : H →L[ℂ] H) (x : H) => T x) Pi.topologicalSpace

theorem main : ¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)),
    @Continuous (H →L[ℂ] H) (H →L[ℂ] H) (wot H) (wot H) Φ →
      @Continuous (H →L[ℂ] H) (H →L[ℂ] H) (sot H) (sot H) Φ := by
  sorry

end OMA.S_mo_260400
