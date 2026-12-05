import Mathlib

/-!
# Number of 0-1 matrices with determinant 1: n = 1, 2, 3

Let `f(n)` be the number of `n × n` matrices with entries in `{0, 1}` whose determinant
is `+1`. The question states `f(2) = 3` (listing the three matrices) and `f(3) = 84`, and
quotes OEIS A086264 beginning `1, 3, 84, 10020, ...`. This file formalizes the three values
`f(1) = 1`, `f(2) = 3` and `f(3) = 84` (matrices over `Fin 2`, cast to `ℤ` entrywise,
determinant taken in `ℤ`). The values `f(4), f(5), ...` and the general enumeration question
are not formalized.

Source: https://mathoverflow.net/questions/200678

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_200678

theorem main :
    (Finset.univ.filter (fun M : Matrix (Fin 1) (Fin 1) (Fin 2) =>
        (M.map (fun x : Fin 2 => ((x : ℕ) : ℤ))).det = 1)).card = 1 ∧
    (Finset.univ.filter (fun M : Matrix (Fin 2) (Fin 2) (Fin 2) =>
        (M.map (fun x : Fin 2 => ((x : ℕ) : ℤ))).det = 1)).card = 3 ∧
    (Finset.univ.filter (fun M : Matrix (Fin 3) (Fin 3) (Fin 2) =>
        (M.map (fun x : Fin 2 => ((x : ℕ) : ℤ))).det = 1)).card = 84 := by
  sorry

end OMA.S_mo_200678
