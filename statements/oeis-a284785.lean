import Mathlib

/-!
# A284785: odd squarefree numbers appear infinitely often among rad(A280864(n))

Source: https://oeis.org/A284785

Credit: @max-otc

Claim: if f is the lexicographically earliest sequence of distinct positive integers in which, for every prime p, every maximal run of consecutive multiples of p has length exactly 2 (A280864), then every odd squarefree m > 1 equals rad(f n) for infinitely many n.
Conventions: f is indexed from 0, so f n = A280864(n+1). The radical is the product of the prime factors.
Not stated here: the consequence that A280864 is a permutation of the naturals.
-/

namespace OMA.S_oeis_a284785

/-- Validity: positive, injective, and every maximal run of multiples of a prime has length exactly 2. -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ n, 0 < f n) ∧ Function.Injective f ∧
  ∀ p : ℕ, p.Prime → ∀ i : ℕ, p ∣ f i → (i = 0 ∨ ¬ p ∣ f (i - 1)) →
    p ∣ f (i + 1) ∧ ¬ p ∣ f (i + 2)

/-- f is valid and lexicographically least among valid sequences. -/
def IsLexLeast (f : ℕ → ℕ) : Prop :=
  Valid f ∧ ∀ g : ℕ → ℕ, Valid g → f = g ∨ ∃ k, (∀ j < k, f j = g j) ∧ f k < g k

/-- Radical: product of the distinct prime factors. -/
def rad (n : ℕ) : ℕ := n.primeFactors.prod id

theorem main : ∀ f : ℕ → ℕ, IsLexLeast f → ∀ m : ℕ, Squarefree m → Odd m → 1 < m →
    Set.Infinite {n : ℕ | rad (f n) = m} := by
  sorry

end OMA.S_oeis_a284785
