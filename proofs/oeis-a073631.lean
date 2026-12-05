import OMAStatements.S_oeis_a073631
import Mathlib

-- Problem: A073631. Counterexample k = 3842760169^2 (3842760169 is a Wieferich prime to base 3/2),
-- a square other than 1 and 529. The congruence 3^(k-1) = 2^(k-1) mod k is checked by reduce_mod_char.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073631.main) := by
  intro h
  have e : ((3 ^ (14766805716452908561 - 1) : ℕ) : ZMod 14766805716452908561) = ((2 ^ (14766805716452908561 - 1) : ℕ) : ZMod 14766805716452908561) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    reduce_mod_char
  have := h.1 14766805716452908561 ⟨by norm_num,
    fun hp => (Nat.not_prime_mul (a := 3842760169) (b := 3842760169) (by norm_num) (by norm_num)) (by simpa using hp),
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq ((ZMod.natCast_eq_natCast_iff' _ _ _).1 e))⟩
    ⟨3842760169, by norm_num⟩
  norm_num at this
