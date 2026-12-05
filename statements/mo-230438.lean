import Mathlib

/-!
# Inverses of probability generating functions: positivity of derivatives

Source: https://mathoverflow.net/questions/230438
Credit: @artnoage

The source asks: if `G(x) = sum_{k>=1} p_k x^k` is the probability generating function of a
random variable with values in the positive integers (viewed on `[0,1]`), and
`H(x) = 1 - G^{-1}(1 - x)`, is `H` necessarily again such a probability generating function?

Modelling choices: a function `G : ℝ → ℝ` is a probability generating function (`IsPGF`) if
there are weights `q k >= 0` with `q 0 = 0` (positive integer values) and total mass `1`, such that
`G x = sum_k q k * x^k` for all `x` in `[0,1]`. Since `G` is a strictly increasing bijection of
`[0,1]` (when it is a PGF), the function `H` is pinned down on `[0,1]` by the relation
`G (1 - H x) = 1 - x` with `H x ∈ [0,1]`; we therefore quantify over every `H` satisfying that
relation on `[0,1]`. The theorem asserts the positive claim of the source (necessarily).
-/

namespace OMA.S_mo_230438

def IsPGF (G : ℝ → ℝ) : Prop :=
  ∃ q : ℕ → ℝ, (∀ k, 0 ≤ q k) ∧ q 0 = 0 ∧ HasSum q 1 ∧
    ∀ x ∈ Set.Icc (0:ℝ) 1, HasSum (fun k => q k * x ^ k) (G x)

theorem main : ∀ G H : ℝ → ℝ, IsPGF G →
    (∀ x ∈ Set.Icc (0:ℝ) 1, H x ∈ Set.Icc (0:ℝ) 1 ∧ G (1 - H x) = 1 - x) → IsPGF H := by
  sorry

end OMA.S_mo_230438
