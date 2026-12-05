import Mathlib

/-!
# OEIS A383877: smallest k with exactly n solutions of x^3+y^3+z^3+w^3 = k^3, 0<x<y<z<w

Source: https://oeis.org/A383877
Credit: @max-otc

Claim: a(n) is the smallest k such that x^3+y^3+z^3+w^3 = k^3 has exactly n solutions
with 0 < x < y < z < w, or 0 if no such k exists. Conjecture: a(n) != 0 for all n >= 1.
Conventions: offset 1; a(n) is defined via sInf, which gives 0 on the empty set, matching 'or 0'.
-/

namespace OMA.S_oeis_a383877

/-- The set of solutions (x,y,z,w) with 0 < x < y < z < w of x^3+y^3+z^3+w^3 = k^3. -/
def sols (k : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 k ×ˢ Finset.Icc 1 k ×ˢ Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter
    (fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 ∧
      p.1 ^ 3 + p.2.1 ^ 3 + p.2.2.1 ^ 3 + p.2.2.2 ^ 3 = k ^ 3)

/-- a(n): the smallest k with exactly n solutions, or 0 if there is none (sInf of empty set is 0). -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | (sols k).card = n}

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a383877
