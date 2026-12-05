import Mathlib

/-!
# A prime after a googolplex

The question asks for the best effective bound on the gap between `G = 10^(10^100)` and the next
prime, noting that Bertrand's postulate gives a gap of at most `G`. Formalized here: that bound: some
prime `p` satisfies `G < p ≤ 2G`.

Source: https://mathoverflow.net/questions/44466
-/

namespace OMA.S_mo_44466

theorem main : ∃ p : ℕ, p.Prime ∧ 10 ^ 10 ^ 100 < p ∧ p ≤ 2 * 10 ^ 10 ^ 100 := by
  sorry

end OMA.S_mo_44466
