import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Approximation by binary fractions

Source: https://mathoverflow.net/questions/135887 (timur, 5 July 2013)
Credit: @yhay81

The question asks two things. The second one is precise: does there exist a real number `x`
and a constant `c > 0` such that `|x - p / 2^k| > c / 2^k` for all `p` and `k`? That claim is
stated here, with `p` ranging over the integers and `k` over the natural numbers `0, 1, 2, ...`
(the dyadic fractions `p / 2^k`; for negative `k` the bound `c / 2^k` would be unbounded and no
real number could satisfy it).

Not stated here: the first question, whether a larger lower bound than the Thue–Siegel–Roth
bound `c / q^(2+ε)` is possible for a carefully chosen `x`; it does not fix which bound counts
as larger.
-/

namespace OMA.S_mo_135887

theorem main :
    ∃ x : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (k : ℕ), c / 2 ^ k < |x - p / 2 ^ k| := by
  sorry

end OMA.S_mo_135887
