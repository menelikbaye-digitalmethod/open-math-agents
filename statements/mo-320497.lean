import Mathlib.InformationTheory.Hamming
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Metrics on finite groups and generalizations of central limit theorems for balls volumes (à la Diaconis-Graham)

Source: https://mathoverflow.net/questions/320497 (2019).
Credit: @yhay81

The question asks for generalisations of the central limit theorems for volumes of balls in
finite groups with a metric. Its motivational example is `(ℤ/2ℤ)ⁿ` with the metric
`d(x, y) = ∑ |x_i - y_i|` (the number of coordinates where `x` and `y` differ), where the volume
of the ball of radius `k` is `2ⁿ` times the probability that a sum of `n` independent fair
`0/1` variables is at most `k`.

Stated here: the count behind that example. In `(ℤ/2ℤ)ⁿ` (`Fin n → ZMod 2` with Mathlib's
`hammingDist`, the number of differing coordinates), every closed ball of radius `k` has
exactly `∑_{i=0}^{k} C(n, i)` points; this is `2ⁿ · P(Bin(n, 1/2) ≤ k)`.

Not stated here: the probabilistic reformulation, the central limit theorem for these
volumes, and the question's request for generalisations to other groups and metrics.
-/

namespace OMA.S_mo_320497

/-- The Hamming ball of radius `k` in `(ℤ/2ℤ)ⁿ` has `∑_{i ≤ k} C(n, i)` points. -/
theorem main :
    ∀ (n k : ℕ) (x : Fin n → ZMod 2),
      (Finset.univ.filter fun y : Fin n → ZMod 2 => hammingDist x y ≤ k).card =
        ∑ i ∈ Finset.range (k + 1), n.choose i := by
  sorry

end OMA.S_mo_320497
