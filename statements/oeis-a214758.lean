import Mathlib

/-!
# A214758: Carmichael numbers divisible by a smaller Carmichael number

Source: https://oeis.org/A214758
Author of the entry: Marius Coman, Aug 03 2012.

Conjecture (from the entry): "Conjecture: A Carmichael number C1 can be written as
C1 = (C2 + C3)/2, where C2 and C3 are also Carmichael numbers, only if both C1 and C3
are divisible by C2."

Formalization notes.
* A Carmichael number (A002997) is a composite number n > 1 such that
  b^(n-1) is congruent to 1 modulo n for every b coprime to n.
* C1 = (C2 + C3)/2 is written without division as 2 * C1 = C2 + C3.
* The entry's examples (63973 = (1729 + 126217)/2) have C2 < C1 < C3, and only the
  smaller summand can divide C1, so these orderings are taken as hypotheses.
-/

namespace OMA.S_oeis_a214758

/-- Carmichael number: composite, and a Fermat pseudoprime to every coprime base. -/
def IsCarmichael (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ b : ℕ, Nat.Coprime b n → b ^ (n - 1) % n = 1

theorem main : ∀ c1 c2 c3 : ℕ, IsCarmichael c1 → IsCarmichael c2 → IsCarmichael c3 →
    c2 < c1 → c1 < c3 → 2 * c1 = c2 + c3 → c2 ∣ c1 ∧ c2 ∣ c3 := by
  sorry

end OMA.S_oeis_a214758
