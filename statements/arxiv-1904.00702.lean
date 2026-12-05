import Mathlib

/-!
# Hajós' lemma: a nonzero root of a `t`-term polynomial has multiplicity at most `t - 1`

Source: https://arxiv.org/abs/1904.00702, the Lemma labelled `le:hajos`, "Hajós' lemma"
(Pascal Koiran and Mateusz Skomra, "Intersection multiplicity of a sparse curve and a
low-degree curve").

Suppose that `F(y) ∈ ℂ[y]` is a univariate polynomial with `t ≥ 1` monomials and let `z ∈ ℂ`,
`z ≠ 0`, be a nonzero root of `F(y)`. Then the multiplicity of `z` as a root of `F(y)` is not
greater than `t - 1`.

Conventions: the number of monomials `t` is `F.support.card` (so `t ≥ 1` is `F ≠ 0`), and the
multiplicity is `Polynomial.rootMultiplicity`.

Credit: @yhay81

Not stated: the paper's bounds on the intersection multiplicity of a sparse curve and a
low-degree curve, and the questions it leaves open.
-/

namespace OMA.S_arxiv_1904_00702

open Polynomial

theorem main : ∀ (F : ℂ[X]) (z : ℂ), F ≠ 0 → z ≠ 0 → F.IsRoot z →
    F.rootMultiplicity z ≤ F.support.card - 1 := by
  sorry

end OMA.S_arxiv_1904_00702
