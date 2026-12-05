import Mathlib

/-!
# OEIS A218333: The first qualifying isolated prime is never first overall

Source: https://oeis.org/A218333

For n≥2 an n-isolated prime p is the only prime strictly between
n times the successive prime bounds on p/n. Qualifying intervals
exclude the gap (2,3) and gaps between twin primes. The conjecture
says the least qualifying isolated prime exists and is preceded by
another n-isolated prime.
-/

namespace OMA.S_oeis_a218333

def IsolatedIn (n p lo hi : ℕ) : Prop :=
  p.Prime ∧ lo.Prime ∧ hi.Prime ∧ n * lo < p ∧ p < n * hi ∧
    (∀ q : ℕ, lo < q → q < hi → ¬ q.Prime) ∧
    ∀ q : ℕ, q.Prime → n * lo < q → q < n * hi → q = p

def Isolated (n p : ℕ) : Prop :=
  ∃ lo hi, IsolatedIn n p lo hi

def Qualifies (n p : ℕ) : Prop :=
  ∃ lo hi, IsolatedIn n p lo hi ∧ (lo, hi) ≠ (2, 3) ∧ hi ≠ lo + 2

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ p : ℕ,
    IsLeast {r : ℕ | Qualifies n r} p ∧ ∃ q < p, Isolated n q := by
  sorry

end OMA.S_oeis_a218333
