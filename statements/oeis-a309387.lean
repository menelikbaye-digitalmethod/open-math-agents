import Mathlib

/-!
# The Navarrete–Orellana conjecture recorded in A309387

Source: https://oeis.org/A309387
Enrique Navarrete and Daniel Orellana, Finding Prime Numbers as Fixed Points
of Sequences (2019), Conjecture 6.1: https://arxiv.org/abs/1907.10023
Credit: @hulkholden

For each odd prime p, choose at index n the least positive unused divisor of
p * binomial(n, 2). This gives a(1) = 1 and a(2) = p. The OEIS sequence itself
is the instance p = 7, but its conjecture concerns the entire family.

The phrase for large p is read as for all sufficiently large odd primes p,
with one threshold independent of the odd prime q whose fixed-point property
is asserted. The conjecture permits composite fixed points: only the forward
implication from primality of q is claimed. The prime p itself is excluded
because it already appears at index 2.
-/

namespace OMA.S_oeis_a309387

noncomputable def leastUnusedDivisor (p n : ℕ) (used : Finset ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ d ∣ p * n.choose 2 ∧ d ∉ used}

-- usedPrefix p n contains precisely the first n greedy choices.
noncomputable def usedPrefix (p : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => insert (leastUnusedDivisor p (n + 1) (usedPrefix p n))
      (usedPrefix p n)

-- Index 0 is outside the source's domain and plays no role in the conjecture.
noncomputable def a (p n : ℕ) : ℕ :=
  leastUnusedDivisor p n (usedPrefix p (n - 1))

theorem main :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → Nat.Prime p → p ≠ 2 →
      ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q ≠ p → a p q = q := by
  sorry

end OMA.S_oeis_a309387
