import OMAReductions.R_oeis_a067730_R1_H2_R1
import Mathlib.Data.Nat.ModEq

/-! The four-prime successor case of A067730 is proved here from its two
arithmetic branches separately. The parent step leaves the successor `n+1`
with exactly four distinct prime factors, and (from the same Euler-factor
bookkeeping) the neighbours of the center `n` must have one of two shapes:
either `n-1 = 5*t^2` with `11` and `13` dividing `n+1`, or both `3` and `5`
divide `n+1` and `7` divides one of the neighbours. Each shape is isolated
below as a hypothesis, so the two cases can be attacked independently. -/

namespace OMA.R_oeis_a067730_R1_H2_R1_H2_R1
open ArithmeticFunction

/-- Branch one: `n-1 = 5*t^2` with `11` and `13` dividing `n+1` is
incompatible with `sigma (n-1) + sigma (n+1) = sigma (2*n)`. -/
def H1 : Prop := ∀ n : ℕ, 470<n → Even n → (n-1).primeFactors.card≤3 →
  (n+1).primeFactors.card=4 → (¬4∣n) →
  (∀ q : ℕ, q.Prime → 2<q → q≤23 → ¬q∣n) →
  (∃ t : ℕ, n-1=5*t^2 ∧ 11∣n+1 ∧ 13∣n+1) →
  sigma 1 (n-1)+sigma 1 (n+1)≠sigma 1 (2*n)

/-- Branch two: `3` and `5` dividing `n+1` together with `7` dividing one of
the neighbours is incompatible with `sigma (n-1) + sigma (n+1) = sigma (2*n)`. -/
def H2 : Prop := ∀ n : ℕ, 470<n → Even n → (n-1).primeFactors.card≤3 →
  (n+1).primeFactors.card=4 → (¬4∣n) →
  (∀ q : ℕ, q.Prime → 2<q → q≤23 → ¬q∣n) →
  (3∣n+1 ∧ 5∣n+1 ∧ (7∣n-1 ∨ 7∣n+1)) →
  sigma 1 (n-1)+sigma 1 (n+1)≠sigma 1 (2*n)

theorem main : H1 → H2 → OMA.R_oeis_a067730_R1_H2_R1.H2 := by
  intro h1 h2 n hlarge heven hleft hcard hfour hsmall hshape
  rcases hshape with hshape | hshape
  · exact h1 n hlarge heven hleft hcard hfour hsmall hshape
  · exact h2 n hlarge heven hleft hcard hfour hsmall hshape

end OMA.R_oeis_a067730_R1_H2_R1_H2_R1
