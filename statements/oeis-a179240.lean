import Mathlib

/-!
# OEIS A179240: a(n) > 0 for all n

Source: https://oeis.org/A179240
Credit: @max-otc

a(n) is the smallest prime q > a(n-1) such that, for the previous prime p and the next prime r, the fraction (q-p)/(r-q) has denominator A006843(n); a(n) = 0 if no such prime exists.
Conjecture: a(n) > 0 for all n ≥ 1.
Conventions: offset 1, a(0) = 0 (so q > 0; q = 2 is excluded since it has no previous prime). The value 0 for a nonexistent term is modelled by sInf of the empty set. A006843 is the flattened rows of Farey denominators (row m = denominators of the Farey series of order m, m ≥ 1), offset 1.
-/

namespace OMA.S_oeis_a179240

/-- Row m of A006843: denominators of the Farey series of order m, in increasing order of the fractions. -/
noncomputable def fareyRow (m : ℕ) : List ℕ :=
  ((((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
      (fun x : ℕ × ℕ => 1 ≤ x.2 ∧ x.1 ≤ x.2)).image
      (fun x : ℕ × ℕ => (x.1 : ℚ) / (x.2 : ℚ))).sort (· ≤ ·) |>.map Rat.den

/-- A006843(n), offset 1: the flattened rows of Farey denominators. -/
noncomputable def A006843 (n : ℕ) : ℕ :=
  (((List.range (n + 1)).flatMap (fun m => fareyRow (m + 1))).getD (n - 1) 0)

/-- The sequence A179240 with a(0) = 0 as a starting value. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => sInf {q : ℕ | q.Prime ∧ 3 ≤ q ∧ a n < q ∧
      (((q : ℚ) - (Nat.findGreatest Nat.Prime (q - 1) : ℕ)) /
        ((sInf {r : ℕ | r.Prime ∧ q < r} : ℕ) - (q : ℚ))).den = A006843 (n + 1)}

theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a179240
