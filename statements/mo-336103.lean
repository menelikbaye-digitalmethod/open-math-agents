import Mathlib

/-!
# The invariant `t(G)` for the symmetric group `S_3`

The question: for a finite group `G`, `t(G)` is the minimal number such that for every
`X ⊆ G` with `|X| > t(G)` and `⟨X⟩ = G` one has `XXX = G`, where `XXX = {abc | a, b, c ∈ X}`.
Is there a formula for `t(S_n)`?

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes:
* This formalizes only the special case `n = 3` (not a formula for all `n`): `t(S_3) = 3`,
  stated as `IsLeast` of the set of all `t` with the defining property.
* `X * X * X` is the pointwise product of finsets, i.e. `{a*b*c | a, b, c ∈ X}`.
* Control: the three transpositions generate `S_3` but their triple products are all odd, so
  the property fails for `t = 2` (this is the lower-bound half of the statement).

Source: https://mathoverflow.net/questions/336103
-/

open Pointwise

namespace OMA.S_mo_336103

theorem main :
    IsLeast {t : ℕ | ∀ X : Finset (Equiv.Perm (Fin 3)), t < X.card →
        Subgroup.closure (X : Set (Equiv.Perm (Fin 3))) = ⊤ → X * X * X = Finset.univ} 3 := by
  sorry

end OMA.S_mo_336103
