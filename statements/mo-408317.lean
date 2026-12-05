import Mathlib

/-!
# A sub-logarithmic complexity of positive rationals

Source: https://mathoverflow.net/questions/408317
Credit: Sudharsan Rajendiran

For a positive rational r = a/b with r ≠ 1 put Q(r) = 1 / (log(a+b) - log|a-b|) (independent of
the representation a/b), and Q(1) = 0. The complexity C(r) is the infimum of
Q(r_1) + ... + Q(r_n) over all expressions r = r_1^(t_1) ⋯ r_n^(t_n) with positive rationals r_k
and natural exponents t_k (so C(1) = 0). The asker (who formulated this in 1972) states:
Conjecture 1: C(r) > 0 for every positive rational r; Conjecture 2: C(p) = C(2) for every prime p.
This file states both, as a conjunction.

Conventions. In Conjecture 1 we exclude r = 1, since C(1) = 0 by the asker's own definition.
Q is computed from the reduced form r = num/den. An expression is a finite list of pairs
(r_k, t_k) with r_k > 0 rational and t_k a natural number; the empty list represents r = 1.
-/

namespace OMA.S_mo_408317

/-- Q(r) = 1 / (log(a+b) - log|a-b|) for r = a/b ≠ 1 (reduced form), and Q(1) = 0. -/
noncomputable def Q (r : ℚ) : ℝ :=
  if r = 1 then 0
  else 1 / (Real.log ((r.num + r.den : ℤ) : ℝ) - Real.log |((r.num - r.den : ℤ) : ℝ)|)

/-- C(r): infimum of the sums of Q(r_k) over all expressions r = ∏ r_k^(t_k) with positive
rational r_k and natural exponents t_k. -/
noncomputable def C (r : ℚ) : ℝ :=
  sInf {s : ℝ | ∃ l : List (ℚ × ℕ), (∀ x ∈ l, 0 < x.1) ∧
    (l.map (fun x => x.1 ^ x.2)).prod = r ∧ s = (l.map (fun x => Q x.1)).sum}

/-- Conjecture 1 (for r ≠ 1) and Conjecture 2 of the asker. -/
theorem main :
    (∀ r : ℚ, 0 < r → r ≠ 1 → 0 < C r) ∧ (∀ p : ℕ, p.Prime → C (p : ℚ) = C 2) := by
  sorry

end OMA.S_mo_408317
