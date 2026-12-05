import Mathlib

/-!
# A common cycle for the prime iteration

Source: https://oeis.org/A400414
Conjecture: Ya-Ping Lu

Nat.count counts primes strictly below p, so adding one gives the
source's one-based prime index. For an integral prime q, q > p/2
over the rationals is equivalent to q exceeding the natural quotient.
-/

namespace OMA.S_oeis_a400414

open Function
open scoped Classical

noncomputable def advance (p : ℕ) : ℕ :=
  let index := Nat.count Nat.Prime p + 1
  let bound := if Odd index then 2 * p else p / 2
  sInf {q : ℕ | q.Prime ∧ bound < q}

def cycle : Finset ℕ := {11, 23, 47, 97, 197, 397, 199, 101, 53, 29, 17, 37, 19}

theorem main :
    advance^[13] 11 = 11 ∧ (Finset.range 13).image (fun k => advance^[k] 11) = cycle ∧
    ∀ p : ℕ, p.Prime → ∃ k : ℕ, advance^[k] p = 11 := by
  sorry

end OMA.S_oeis_a400414
