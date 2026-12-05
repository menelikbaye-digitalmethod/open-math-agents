import OMAReductions.R_OeisA245211_conjecture_R3
import Mathlib

-- Reduction OeisA245211.conjecture.R3.H2.R1 of step OeisA245211.conjecture.R3.H2
-- Credit: @PetrouilFan

/-!
# Disjunctive open-core form of the gcd-cut step

The step asks for `a n ≠ n` under a gcd-cut hypothesis P on every coprime cut.
Its parent exports the upstream-proved bridge `cut_gcd`: from `a (x*y) = x*y`
on a coprime cut, P follows. H1 is the strictly weaker disjunctive core
"either `a n ≠ n`, or P fails", with P no longer assumed. In main, assuming
`a n = n`, H1 leaves two branches: the first contradicts the assumption, the
second is killed by `cut_gcd`, which reconstructs P from `a n = n`. Hence the
bridge is load-bearing and neither hypothesis restates the target.
-/

namespace OMA.R_OeisA245211_conjecture_R3_H2_R1

open Finset
open OeisA245211

/-- Open core: the step with the gcd-cut premise removed and disjoined into the conclusion. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → 433 < n.minFac →
  n.divisors.card ≤ 2 * (n.minFac - 1) → n ≤ n.minFac ^ (n.divisors.card - 1) →
  (¬ ∃ p q e b : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ≤ 439 ∧ 0 < e ∧ 0 < b ∧ n = p^e*q^b) →
  (¬ ∃ p q e : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 0 < e ∧ (n = p^e*q ∨ n = p^e*q^2)) →
  (a n ≠ n ∨ ¬ (∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y → x*y = n →
    x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)))

/-- Upstream-proved bridge (parent R3 `cut_gcd`). -/
def H2 : Prop := ∀ {x y : ℕ}, 1 < x → 1 < y → x.Coprime y →
  a (x*y) = x*y →
  x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R3.H2 := by
  intro h1 h2 n hn hmin hd hle _hP hno439 hno2
  by_cases han : a n = n
  · rcases h1 n hn hmin hd hle hno439 hno2 with hne | hnP
    · exact hne
    · exfalso
      apply hnP
      intro x y hx hy hc he
      exact h2 hx hy hc (by simpa [he] using han)
  · exact han

end OMA.R_OeisA245211_conjecture_R3_H2_R1
