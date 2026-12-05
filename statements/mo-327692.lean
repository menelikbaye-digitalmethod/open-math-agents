import Mathlib

/-!
# Words that reduce to the identity in a rank-two Coxeter group

The question asks how many words of length `N` in the generators `g_1, ..., g_k`
of the Coxeter group `<g_i | g_i^2 = e, (g_i g_j)^3 = e>` reduce to the identity,
and mentions that for `k = 2` the group is finite and the generating function is
`E(x) = (1/3) (2/(1-x^2) + 1/(1-4x^2))`.

This file formalizes only that explicit special case `k = 2`. The group
`<g_1, g_2 | g_1^2, g_2^2, (g_1 g_2)^3>` is the dihedral group of order 6; it is
modelled by `DihedralGroup 3` with the two reflections `g_1 = sr 0`, `g_2 = sr 1`
(they are involutions and their product is a rotation of order 3). The words of
length `N` are the functions `Fin N → Fin 2`, read left to right as a product
in the group. The claim is the equality of formal power series over `ℚ`
between `∑ N, (number of words of length N with product 1) X^N` and `E(X)`.

Source: https://mathoverflow.net/questions/327692
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_327692

open PowerSeries

/-- The two generators of the rank-two Coxeter group, realized in the dihedral group of
order 6 as two reflections. -/
def gen (i : Fin 2) : DihedralGroup 3 := DihedralGroup.sr ((i : ℕ) : ZMod 3)

theorem main :
    (PowerSeries.mk fun N : ℕ =>
        (((Finset.univ.filter fun w : Fin N → Fin 2 =>
          (List.ofFn fun i => gen (w i)).prod = 1).card : ℕ) : ℚ)) =
      PowerSeries.C (1 / 3 : ℚ) *
        (2 * (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ +
          (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹) := by sorry

end OMA.S_mo_327692
