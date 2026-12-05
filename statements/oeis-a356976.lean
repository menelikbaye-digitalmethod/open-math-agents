import Mathlib

/-!
# A356976: Least positive integer m such that the numbers k^3 + 3*k (k = 1..n) are pairwise distinct modulo m.

Source: https://oeis.org/A356976
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A356976 (Zhi-Wei Sun, Sep 07 2022), Conjecture 1:
Conjecture 1: If n is at least 15, then a(n) is the least power of 3 not smaller than 3*n.

Conventions:
* The sequence has offset 1 (data 1, 3, 3, 7, 15, 15, 19, 27, 27, 39, 39, 39, ...).
* a(n) is the least m > 0 such that k -> (k^3 + 3k) mod m is injective on 1 <= k <= n (`Set.InjOn`
  on `Set.Icc 1 n`); the least power of 3 not smaller than 3n is the least element of {3^j : 3^j
  >= 3n}. The conjecture is stated for every least m (`IsLeast`).
-/

namespace OMA.S_oeis_a356976

/-- The set whose least element is a(n). -/
def S (n : ℕ) : Set ℕ := {m : ℕ | 0 < m ∧
    Set.InjOn (fun k : ℕ => (k ^ 3 + 3 * k) % m) (Set.Icc 1 n)}

/-- The conjecture recorded in A356976. -/
theorem main : ∀ n m : ℕ, 15 ≤ n → IsLeast (S n) m → IsLeast {q : ℕ | (∃ j : ℕ, q = 3 ^ j) ∧
    3 * n ≤ q} m := by
  sorry

end OMA.S_oeis_a356976
