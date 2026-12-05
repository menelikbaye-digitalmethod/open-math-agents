import Mathlib

/-!
# 'Almost rational' irrational

Source: https://mathoverflow.net/questions/445902
Credit: @faddat

The question: Let `r ∈ ℝ \ ℚ`, let `ℕ` denote the set of non-negative integers and let
`ℕ₊ = ℕ \ {0}`. For `n ∈ ℕ₊` let `α_r(n) = min {|r - m/n| : m ∈ ℕ}` be the best approximation
of `r` that can be obtained using `n` as the denominator. We inductively define
`appr_r : ℕ → ℕ`, the approximation sequence of `r`: `appr_r(0) = 1`, and
`appr_r(n+1) = min {m ∈ ℕ : m ≥ appr_r(n) and α_r(m) < α_r(appr_r(n))}` for all `n ∈ ℕ`.
For `A ⊆ ℕ` we say that `A` is thin if
`limsup_{n → ∞} |A ∩ {1, …, n+1}| / (n+1) = 0`. We say that `r ∈ ℝ \ ℚ` is almost rational
if the image of `appr_r` is a thin subset of `ℕ`.
Question. Is there an almost rational `r ∈ ℝ \ ℚ`?

Formalisation choices.
* `alpha r n` is the infimum over `m : ℕ` of `|r - m / n|`; for `n ≥ 1` this infimum is
  attained, so it is the minimum of the question. (Only values `n ≥ 1` matter, because every
  value of `appr r` is at least `1` when `r` is irrational.)
* `appr r` is defined by the recursion of the question; the minimum of a set of natural
  numbers is `sInf` (for irrational `r` the set is always nonempty, so `sInf` is its least
  element).
* `IsThin A` says that the limsup, along `n → ∞`, of the real numbers
  `|A ∩ {1, …, n+1}| / (n+1)` equals `0`; the cardinality of the finite set
  `A ∩ {1, …, n+1}` is `Set.ncard`.
* `main` asserts that an almost rational irrational number exists (the answer is yes).
-/

namespace OMA.S_mo_445902

/-- `α_r(n)`: the best approximation of `r` by a fraction `m / n` with `m` a natural number. -/
noncomputable def alpha (r : ℝ) (n : ℕ) : ℝ := ⨅ m : ℕ, |r - (m : ℝ) / (n : ℝ)|

/-- The approximation sequence of `r`. -/
noncomputable def appr (r : ℝ) : ℕ → ℕ
  | 0 => 1
  | (n + 1) => sInf {m : ℕ | appr r n ≤ m ∧ alpha r m < alpha r (appr r n)}

/-- A set of natural numbers is thin if `|A ∩ {1, …, n+1}| / (n+1)` has limsup `0`. -/
def IsThin (A : Set ℕ) : Prop :=
  Filter.limsup (fun n : ℕ => ((A ∩ Set.Icc 1 (n + 1)).ncard : ℝ) / ((n : ℝ) + 1))
    Filter.atTop = 0

/-- There is an irrational real number whose approximation sequence has thin image. -/
theorem main : ∃ r : ℝ, Irrational r ∧ IsThin (Set.range (appr r)) := by
  sorry

end OMA.S_mo_445902
