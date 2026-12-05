import Mathlib

/-!
# OEIS A301304: representations n = x^2+y^2+z^2+w^2 with x^2+7y^2 = 2^k*m^2

Source: https://oeis.org/A301304
Credit: @max-otc

Claim: a(n) > 0 for all n > 0, where a(n) counts (x,y,z,w) in ℕ^4 with x ≥ y, z ≤ w,
x^2+y^2+z^2+w^2 = n and x^2+7y^2 = 2^k*m^2 for some k in {0,1,2}, m ≥ 1.
Conventions: offset 1. The site's title text omits the square on m; it is read as m^2 here,
since without the square the condition is vacuous and the listed data (e.g. a(7)=1) would not match.
-/

namespace OMA.S_oeis_a301304

/-- The side condition: x^2+7y^2 = 2^k*m^2 for some k in {0,1,2} and m ≥ 1. -/
def good (x y : ℕ) : Prop :=
  ∃ k ∈ Finset.range 3, ∃ m ∈ Finset.range (x^2 + 7*y^2 + 1),
    0 < m ∧ x^2 + 7*y^2 = 2^k * m^2

instance (x y : ℕ) : Decidable (good x y) := by
  unfold good; infer_instance

/-- a(n): number of (x,y,z,w) with x ≥ y, z ≤ w, sum of squares n, and the side condition. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1)).filter
    (fun t => t.2.1 ≤ t.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧
      t.1^2 + t.2.1^2 + t.2.2.1^2 + t.2.2.2^2 = n ∧ good t.1 t.2.1)).card

theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a301304
