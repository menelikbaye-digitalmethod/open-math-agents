import Mathlib

/-!
# A321651: even permutations f of {1,...,n} with every k^3 + f(k)^3 practical

Source: https://oeis.org/A321651
Credit: @PieLord757

Name: Number of even permutations f of {1,...,n} such that k^3 + f(k)^3 is a practical number for
every k = 1,...,n. Offset 0.

Zhi-Wei Sun (2018), in the comments:
  Conjecture 1: a(n) > 0 for all n > 0.
  Conjecture 2: For any positive integer n, there is a permutation f of {1,...,n} such that
  k*f(k) is practical for every k = 1,...,n.

Conventions:
* A practical number (A005153) is a positive integer m such that every integer j with
  0 ≤ j ≤ m is a sum of distinct divisors of m.
* {1,...,n} is modelled by `Fin n`, the element i standing for i + 1; f is an `Equiv.Perm (Fin n)`
  and "even" means `Equiv.Perm.sign f = 1`.
-/

namespace OMA.S_oeis_a321651

/-- `m` is a practical number: `m > 0` and every `j ≤ m` is a sum of distinct divisors of `m`. -/
def IsPractical (m : ℕ) : Prop :=
  0 < m ∧ ∀ j : ℕ, j ≤ m → ∃ s ⊆ m.divisors, ∑ d ∈ s, d = j

open Classical in
/-- A321651(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Equiv.Perm (Fin n) =>
    Equiv.Perm.sign f = 1 ∧
      ∀ k : Fin n, IsPractical (((k : ℕ) + 1) ^ 3 + ((f k : ℕ) + 1) ^ 3)).card

/-- Sun's conjectures 1 and 2. -/
theorem main :
    (∀ n : ℕ, 0 < n → 0 < a n) ∧
    ∀ n : ℕ, 0 < n → ∃ f : Equiv.Perm (Fin n),
      ∀ k : Fin n, IsPractical (((k : ℕ) + 1) * ((f k : ℕ) + 1)) := by
  sorry

end OMA.S_oeis_a321651
