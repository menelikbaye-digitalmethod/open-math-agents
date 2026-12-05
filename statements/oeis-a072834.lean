import Mathlib

/-!
# A072834: Exponents occurring in expansion of F_8(q^2).

Source: https://oeis.org/A072834

Formalizes the conjecture: a(n) = 4*n + pa(n mod 4), where pa(k) = 0,3,4,3 for k=0,1,2,3;
lim a(n)/n = 4; a(n)/n >= 4; a(n+4) = a(n) + 16.

Conventions: offset 0. The exponents are modelled by the four residue classes
0, 7, 12, 15 mod 16 in increasing order. `a(n)/n >= 4` is stated for `n > 0`.
-/

namespace OMA.S_oeis_a072834

/-- The exponents in increasing order. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 7
  | 2 => 12
  | 3 => 15
  | n + 4 => a n + 16

/-- The correction term `pa`. -/
def pa (k : ℕ) : ℕ := if k = 0 then 0 else if k = 2 then 4 else 3

theorem main :
    (∀ n, a n = 4 * n + pa (n % 4)) ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds 4) ∧
    (∀ n : ℕ, 0 < n → (4 : ℝ) ≤ (a n : ℝ) / n) ∧
    (∀ n, a (n + 4) = a n + 16) := by
  sorry

end OMA.S_oeis_a072834
