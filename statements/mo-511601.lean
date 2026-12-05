import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Order.WellFounded

/-!
# Is this graph-coloring principle provable without choice?

Source: https://mathoverflow.net/questions/511601
Credit: @yhay81

The question considers nonempty DAGs `G` that are leafless (every vertex has a successor) and
well-founded (every nonempty set of vertices has a `→`-minimal element), with the rank
`rank(v) = sup {rank(u) + 1 | u → v}`. A coloring by red and blue is valid when some vertex is
red and every red vertex has a blue successor that has a red successor. A comment asks why one
cannot simply color by the parity of the rank (even rank red, odd rank blue). The asker replies
with the graph `(r₀ → b₁ → r₂ → b₃ → r₄) ∪ (r₀ → b₁' → r₂' → r₄)`: then `r₄` has rank 4 and
`r₂'` has rank 2, so the red vertex `r₂'` has no blue successor.

That reply is formalized here: there are a nonempty, leafless, well-founded graph and its rank
function for which the parity coloring is not valid. Ranks in the example are natural numbers,
and the rank recursion is written as "`rank v` is the least upper bound of the numbers
`rank u + 1` over the predecessors `u` of `v`" (which is `0` when there is none); by
well-founded induction this recursion determines the rank. (The graph in the proof is the
asker's graph with a ray `r₄ → v₅ → v₆ → ⋯` attached, so that it is leafless.)

Not stated here: the question itself, whether the principle is provable in ZF without choice
(Lean's logic includes choice).
-/

namespace OMA.S_mo_511601

/-- The coloring with red set `red` is valid for the graph `E` (`E u v` means `u → v`). -/
def Valid {V : Type} (E : V → V → Prop) (red : V → Prop) : Prop :=
  (∃ v, red v) ∧ ∀ v, red v → ∃ w, E v w ∧ ¬ red w ∧ ∃ x, E w x ∧ red x

/-- Some nonempty, leafless, well-founded graph with rank function `ρ` is not validly colored
by the parity of `ρ`. -/
theorem main :
    ∃ (V : Type) (E : V → V → Prop) (ρ : V → ℕ), Nonempty V ∧ (∀ v, ∃ w, E v w) ∧
      WellFounded E ∧ (∀ v, IsLUB {n | ∃ u, E u v ∧ n = ρ u + 1} (ρ v)) ∧
        ¬ Valid E (fun v => Even (ρ v)) := by
  sorry

end OMA.S_mo_511601
