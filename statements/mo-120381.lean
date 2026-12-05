import Mathlib

/-!
# Number of wirings of N two-input NOR gates with M circuit inputs

A wiring of `N` labelled 2-input NOR gates and `M` labelled circuit inputs assigns to each of the
two input slots of each gate a source: either one of the `M` circuit inputs or the output of one
of the `N` gates (feedback and self-loops allowed). Such a wiring is a function
`Fin N -> Fin 2 -> (Fin M ⊕ Fin N)`.

The question asks how many wirings there are (an upper bound on the number of circuits). This
formalizes the exact count of all such wirings (ordered input slots, labelled gates and inputs,
no identification of equivalent circuits): it is `(M + N)^(2 N)`. The restriction to circuits
that use "some or all" of the inputs and gates is not separately formalized.

Source: https://mathoverflow.net/questions/120381

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_120381

theorem main : ∀ N M : ℕ,
    Fintype.card (Fin N → Fin 2 → (Fin M ⊕ Fin N)) = (M + N) ^ (2 * N) := by sorry

end OMA.S_mo_120381
