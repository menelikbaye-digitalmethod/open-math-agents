import Mathlib

/-!
# Variant of Sion's minimax theorem

Source: https://mathoverflow.net/questions/326838
Credit: @Aryan-Poonacha

The question recalls Sion's minimax theorem for f : X x Y -> R, minimized in x and maximized in y,
where at least one of X, Y is compact. The ask stated here, quoted: `under the assumption that $f$
is linear and continuous in each argument and $X,Y$ are both convex, closed and bounded (but not
compact), does the conclusion of Sion's theorem still hold?`
Answer given by this submission: no. `main` is the claim as asked (for all such X, Y and f); the
submitted proof is a disproof of `main`.
Asks left out: none.

The question had no accepted answer (and no answer at all) when read on 2026-11-29 UTC. The answer
and the proof in this submission are its own; they are not taken from the source.

Reading choices:
* X and Y are subsets of real topological vector spaces E and F, as in Sion's theorem. Bounded is
  von Neumann bounded, which for a normed space is the usual norm boundedness.
* f is a real function on X x Y. `Linear and continuous in each argument` is read as: for each x
  in X the map y -> f(x, y) is continuous on Y and is the restriction to Y of a linear functional
  on F, and the same with the roles of x and y exchanged. No continuity of these linear functionals
  on the whole spaces is assumed.
* The conclusion of Sion's theorem is inf over X of sup over Y of f = sup over Y of inf over X of
  f. The extrema are taken in the extended reals so that they always exist.
* The counterexample in the proof file lives in Banach spaces (the sequence space c_0 and its
  dual, with their norms), with f(L, y) = L(y).
-/

namespace OMA.S_mo_326838

theorem main : ∀ (E F : Type)
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F]
    (X : Set E) (Y : Set F),
    Convex ℝ X → Convex ℝ Y → IsClosed X → IsClosed Y →
    Bornology.IsVonNBounded ℝ X → Bornology.IsVonNBounded ℝ Y →
    ¬ IsCompact X → ¬ IsCompact Y →
    ∀ f : X → Y → ℝ,
      (∀ x : X, Continuous (f x) ∧ ∃ L : F →ₗ[ℝ] ℝ, ∀ y : Y, f x y = L (y : F)) →
      (∀ y : Y, Continuous (fun x : X => f x y) ∧ ∃ L : E →ₗ[ℝ] ℝ, ∀ x : X, f x y = L (x : E)) →
      (⨅ x : X, ⨆ y : Y, ((f x y : ℝ) : EReal)) = ⨆ y : Y, ⨅ x : X, ((f x y : ℝ) : EReal) := by
  sorry

end OMA.S_mo_326838
