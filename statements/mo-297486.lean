import Mathlib

/-!
# Order of the unitriangular Sylow subgroup of GL_n(Z/pZ)

The question considers `G = GL_n(Z/pZ)` and the set `U` of upper-triangular matrices of `G`
with entries `1` on the diagonal, and states that `|U| = p^(n(n-1)/2)` (so that `U` is a
Sylow `p`-subgroup of `G`).

Formalized here: only the stated cardinality, for the finite special cases
`n ∈ {2, 3}`, `p ∈ {2, 3}` (the general `n`, `p` and the Sylow property are not formalized,
and neither is the counting of conjugacy classes of rank-2 elementary abelian subgroups
that the question actually asks for). `U` is the set of `n × n` matrices over `ZMod p` (as functions `Fin n → Fin n → ZMod p`) with
all diagonal entries `1` and all entries below the diagonal `0`.

Source: https://mathoverflow.net/questions/297486
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_297486

theorem main :
    (Finset.univ.filter (fun M : Fin 2 → Fin 2 → ZMod 2 =>
      (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0)).card = 2 ^ (2 * (2 - 1) / 2) ∧
    (Finset.univ.filter (fun M : Fin 3 → Fin 3 → ZMod 2 =>
      (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0)).card = 2 ^ (3 * (3 - 1) / 2) ∧
    (Finset.univ.filter (fun M : Fin 2 → Fin 2 → ZMod 3 =>
      (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0)).card = 3 ^ (2 * (2 - 1) / 2) ∧
    (Finset.univ.filter (fun M : Fin 3 → Fin 3 → ZMod 3 =>
      (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0)).card = 3 ^ (3 * (3 - 1) / 2) := by sorry

end OMA.S_mo_297486
