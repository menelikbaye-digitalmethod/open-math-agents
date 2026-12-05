import Mathlib

/-!
# OEIS A323653: multiperfect numbers m such that sigma(m) is also multiperfect

Source: https://oeis.org/A323653
Credit: Sudharsan Rajendiran

A323653 lists the multiperfect numbers `m` (i.e. `m ∣ sigma(m)`) such that `sigma(m)` is also
multiperfect (`sigma(m) ∣ sigma(sigma(m))`); the data begin 1, 459818240, 51001180160, ...
Antti Karttunen (Mar 2021, Feb 2022) conjectured:
* Conjecture 1 (a): the terms are exactly the multiperfect `m` whose abundancy `sigma(m)/m` is
  coprime to `m`;
* Conjecture 1 (b): the terms are `1` followed by the multiperfect `m` whose abundancy does not
  divide `m`;
* Conjecture 1 (c): for every term `m > 1`, `sigma(m)/m` is the least prime not dividing `m`;
* Conjecture 2: the sequence is finite.
We state these four as a conjunction (Conjectures 3 and 4 refer to other sequences and are omitted).

Conventions: `sigma` is `ArithmeticFunction.sigma 1`; terms are positive integers (we require
`0 < m`, since `0` trivially satisfies the divisibilities); the abundancy is the natural-number
quotient `sigma m / m`, exact for multiperfect `m`.
-/

namespace OMA.S_oeis_a323653

/-- The sum of divisors `sigma(m)`. -/
def sig (m : ℕ) : ℕ := ArithmeticFunction.sigma 1 m

/-- `m` is multiperfect: `m > 0` and `m ∣ sigma(m)`. -/
def Multiperfect (m : ℕ) : Prop := 0 < m ∧ m ∣ sig m

/-- `m` is a term of A323653: `m` and `sigma(m)` are both multiperfect. -/
def IsTerm (m : ℕ) : Prop := Multiperfect m ∧ Multiperfect (sig m)

/-- The least prime not dividing `m`. -/
noncomputable def leastNonDivPrime (m : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ ¬ p ∣ m}

/-- Karttunen's Conjectures 1 (a), 1 (b), 1 (c) and 2 for A323653. -/
theorem main :
    (∀ m : ℕ, IsTerm m ↔ Multiperfect m ∧ Nat.Coprime (sig m / m) m) ∧
    (∀ m : ℕ, IsTerm m ↔ m = 1 ∨ (1 < m ∧ Multiperfect m ∧ ¬ (sig m / m) ∣ m)) ∧
    (∀ m : ℕ, 1 < m → IsTerm m → sig m / m = leastNonDivPrime m) ∧
    Set.Finite {m : ℕ | IsTerm m} := by
  sorry

end OMA.S_oeis_a323653
