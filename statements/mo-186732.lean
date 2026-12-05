import Mathlib

namespace OMA.S_mo_186732

/--
MathOverflow 186732, "Counterexample for closed graph theorem in unmetrizable case"
(https://mathoverflow.net/questions/186732).

For locally convex spaces `X, Y` and a linear operator `A : X → Y` with closed graph, the closed
graph theorem gives continuity of `A` when `Y` is Fréchet (and `X` is good, e.g. barrelled).
"What is a counterexample to this in the case when `Y` is not Fréchet?" (with `X` "good", e.g.
barrelled).

Formalised answer: the closed graph theorem fails for general locally convex `Y`, even when `X`
is a real Hilbert space (in particular barrelled): there are a real Hilbert space `X`, a
Hausdorff locally convex space `Y` and a linear map `A : X → Y` with closed graph that is not
continuous (necessarily `Y` is then not Fréchet).
-/
theorem main :
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
        (Y : Type) [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
        [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] [T2Space Y] (A : X →ₗ[ℝ] Y),
        IsClosed {p : X × Y | p.2 = A p.1} → Continuous A := by
  sorry

end OMA.S_mo_186732
