import OMAStatements.S_oeis_a220181
import Mathlib

open Finset OMA.S_oeis_a220181

-- Terms with k > n vanish (iterated forward difference of a lower-degree power), so the sum
-- can be extended to the longer range; then x^(n+(p-1)) = x^n in ZMod p termwise.
theorem OMA.solution : type_of% @OMA.S_oeis_a220181.main := fun p hp n hn => by
  have := Fact.mk hp
  have h0 k (h : n < k) : (term n k : ZMod p) = 0 := by
    have := congr_fun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℤ) h) 0
    simp_all [fwdDiff_iter_eq_sum_shift, term]
  have hpow (x : ZMod p) : x ^ (n + (p - 1)) = x ^ n := by
    simp +contextual [pow_add, ZMod.pow_card_sub_one, Nat.ne_zero_of_lt hn]
  simp [a]
  rw [← eventually_constant_sum h0 (by omega : _ ≤ n + (p - 1) + 1)]
  simp [term, hpow]
