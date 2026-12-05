import OMAStatements.S_oeis_a287217

-- Reduction oeis-a287217.R1 of A287217: Primes p where A196202 reaches a new local minimum, i.e., the value of A196202 is strictly smaller than the value for both the pre
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Separate the finite range `≤ 10^5` from the open tail.

* `H1` says that the only Wieferich primes up to `10^5` are 1093 and 3511. It is a finite
  check (`2^(p-1) mod p^2` for each `p ≤ 10^5`; no composite `n ≤ 10^6` other than 1 has
  `n^2 ∣ 2^(n-1) - 1` either, so no primality test is needed).
* `H2` is the open core: no two consecutive primes above `10^5` are both Wieferich.

1093 and 3511 are not consecutive primes (1097 lies between them), so `H1` settles every pair of
consecutive primes up to `10^5`.
-/

namespace OMA.R_oeis_a287217_R1

open OMA.S_oeis_a287217

/-- The Wieferich primes up to `10^5` are 1093 and 3511. -/
def H1 : Prop := ∀ p : ℕ, p ≤ 100000 → Wief p → p = 1093 ∨ p = 3511

/-- The open tail: no two consecutive primes above `10^5` are both Wieferich. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → 100000 < pr (k + 1) → ¬ (Wief (pr k) ∧ Wief (pr (k + 1)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a287217.main := by
  intro h1 h2 k hk hw
  by_cases hX : pr (k + 1) ≤ 100000
  · have sm := Nat.nth_strictMono Nat.infinite_setOf_prime
    have e0 : pr (k + 1) = Nat.nth Nat.Prime k := by simp [pr]
    have e1 : pr k = Nat.nth Nat.Prime (k - 1) := rfl
    have hlt : pr k < pr (k + 1) := by
      rw [e0, e1]; exact sm (by omega)
    have a := h1 (pr k) (by omega) hw.1
    have b := h1 (pr (k + 1)) hX hw.2
    have ha : Nat.nth Nat.Prime (k - 1) = 1093 := by rw [← e1]; omega
    have hb : Nat.nth Nat.Prime k = 3511 := by rw [← e0]; omega
    have hj : Nat.nth Nat.Prime (Nat.count Nat.Prime 1097) = 1097 := Nat.nth_count (by norm_num)
    have h3 : k - 1 < Nat.count Nat.Prime 1097 := sm.lt_iff_lt.mp (by rw [ha, hj]; norm_num)
    have h4 : Nat.count Nat.Prime 1097 < k := sm.lt_iff_lt.mp (by rw [hb, hj]; norm_num)
    omega
  · exact h2 k hk (by omega) hw

end OMA.R_oeis_a287217_R1
