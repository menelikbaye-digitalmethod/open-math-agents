import Mathlib

/-!
# Unhappycab numbers versus taxicab numbers (A268757 vs A011541)

Source: https://oeis.org/A268757

Credit: @max-otc

Claim: for every n ≥ 1, a(n) ≥ A011541(n), and it is conjectured that equality never holds. The statement is the strict inequality a(n) > A011541(n) for all n ≥ 1.
Conventions: offset 1; 'ways' means unordered pairs 0 < x ≤ y with x^3 + y^3 = m, counted exactly n. For a(n), x, y and m must all be unhappy. A number is happy if iterating the sum of squares of decimal digits reaches 1.
The sInf of an empty set is 0 in Lean, so the statement implicitly includes that both sets are nonempty.
-/

namespace OMA.S_oeis_a268757

/-- Sum of the squares of the decimal digits of `n`. -/
def sq (n : ℕ) : ℕ := ((Nat.digits 10 n).map (fun d => d ^ 2)).sum

/-- `n` is happy if iterating the digit-square-sum map eventually reaches 1. -/
def Happy (n : ℕ) : Prop := ∃ k : ℕ, sq^[k] n = 1

/-- `n` is unhappy if it is not happy. -/
def Unhappy (n : ℕ) : Prop := ¬ Happy n

open Classical in
/-- Number of unordered pairs of positive cubes summing to `m`. -/
noncomputable def cnt (m : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    (fun p : ℕ × ℕ => 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.1 ^ 3 + p.2 ^ 3 = m)).card

open Classical in
/-- Number of unordered pairs of cubes of unhappy numbers summing to `m`. -/
noncomputable def ucnt (m : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    (fun p : ℕ × ℕ => 0 < p.1 ∧ p.1 ≤ p.2 ∧ Unhappy p.1 ∧ Unhappy p.2 ∧
      p.1 ^ 3 + p.2 ^ 3 = m)).card

/-- A011541: smallest number that is a sum of two positive cubes in exactly n ways. -/
noncomputable def T (n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ cnt m = n}

/-- A268757: smallest unhappy number that is a sum of two cubes of unhappy numbers in n ways. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | Unhappy m ∧ ucnt m = n}

theorem main : ∀ n : ℕ, 1 ≤ n → T n < a n := by
  sorry

end OMA.S_oeis_a268757
