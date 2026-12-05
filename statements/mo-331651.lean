import Mathlib

/-!
# Is unitary group paracompact?

Source: https://mathoverflow.net/questions/331651

The question recalls that the unitary group `U(H)` of a separable Hilbert space `H` is metrizable,
hence paracompact, in the strong operator topology. The ask, in the words of the question: I wonder
if `U(H)` is paracompact for an arbitrary (not necessarily separable) Hilbert space `H` in the strong
operator topology.

Answer stated here: no. There is a complex Hilbert space whose unitary group is not paracompact in
the strong operator topology. The statement is the negation of the ask as written: it is not true
that `U(H)` is paracompact for every complex Hilbert space `H`.

How the statement reads the question. A Hilbert space is a complete complex inner product space.
A unitary operator is a surjective linear isometry `H ≃ₗᵢ[ℂ] H`. The strong operator topology is the
topology of pointwise convergence in the norm of `H`, that is, the topology induced on `U(H)` by the
map `U ↦ (x ↦ U x)` into the product of copies of `H`. Paracompact is Mathlib's `ParacompactSpace`
(every open cover has a locally finite open refinement); `U(H)` is Hausdorff in this topology, so
this is the usual notion.

Left out: the postscript, where the asker says they do not understand why `U(H)` is not locally
compact in the infinite dimensional case.

The question had no accepted answer (and no answer or comment at all) when read on 2026-11-29 UTC.
The answer and the proof given for this statement are this submission's own, not taken from the
source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_331651

theorem main : ¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    @ParacompactSpace (H ≃ₗᵢ[ℂ] H)
      (TopologicalSpace.induced (fun U : H ≃ₗᵢ[ℂ] H => fun x : H => U x) inferInstance) := by
  sorry

end OMA.S_mo_331651
