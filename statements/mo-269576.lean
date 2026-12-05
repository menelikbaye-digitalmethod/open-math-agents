import Mathlib

namespace OMA.S_mo_269576

/-!
MathOverflow 269576, "Characterization of nets with no convergent subnets in Banach spaces"
(https://mathoverflow.net/questions/269576).

"Let $X$ be a finite-dimensional Banach space and $(x_i)_{i\in I}$ a net in $X$. Since every
limited net in $X$ has a convergent subnet, it follows that $(x_i)_{i\in I}$ does not admit a
convergent subnet if and only if $\liminf_{i\in I} \|x_i\|=+\infty.$ I wonder if there is such a
characterization (by means of the norms or differences of the $x_i$'s) for some class of infinite
dimensional Banach spaces."

`main` asks for the asker's characterization in some infinite-dimensional (real) Banach space:
for every net `x : ι → X` (on a nonempty directed set `ι`), `x` admits no convergent subnet,
i.e. has no cluster point, if and only if `liminf ‖x i‖ = +∞`.
(The answer: no; in every infinite-dimensional Banach space a bounded sequence without
convergent subsequences exists, e.g. the unit vectors of `ℓ²`.)
-/

theorem main :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
      ¬ FiniteDimensional ℝ X ∧
        ∀ (ι : Type) [Nonempty ι] [SemilatticeSup ι] (x : ι → X),
          (¬ ∃ y : X, MapClusterPt y Filter.atTop x) ↔
            Filter.liminf (fun i => (‖x i‖₊ : ENNReal)) Filter.atTop = ⊤ := by
  sorry

end OMA.S_mo_269576
