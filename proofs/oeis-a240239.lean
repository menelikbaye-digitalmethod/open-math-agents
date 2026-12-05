import OMAStatements.S_oeis_a240239
import Mathlib

-- Problem: A240239, k is never 5 mod 10 when q = 2kp +- 1 divides composite F(p).
-- Proof: p odd. Case q = 2kp+1: q = 3 mod 4 but q | F(a+1)^2 + F(a)^2 (p = 2a+1) contradiction.
-- Case q = 2kp-1: q = 4 mod 5 so 5 is a square s^2 in ZMod q, Binet + Fermat give q | F(q-1);
-- gcd(p, q-1) = 1 so q | F(1) = 1.

namespace FibDivProof

theorem binet (q : ℕ) (s : ZMod q) (hs : (5 : ZMod q) = s * s) (n : ℕ) :
    s * 2 ^ n * (Nat.fib n : ZMod q) = (1 + s) ^ n - (1 - s) ^ n ∧
      s * 2 ^ (n + 1) * (Nat.fib (n + 1) : ZMod q) = (1 + s) ^ (n + 1) - (1 - s) ^ (n + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨h1, ?_⟩
    rw [Nat.fib_add_two]
    have hA : (1 + s) ^ (n + 1 + 1) = 2 * (1 + s) ^ (n + 1) + 4 * (1 + s) ^ n := by
      linear_combination -(1 + s) ^ n * hs
    have hB : (1 - s) ^ (n + 1 + 1) = 2 * (1 - s) ^ (n + 1) + 4 * (1 - s) ^ n := by
      linear_combination -(1 - s) ^ n * hs
    rw [hA, hB]
    push_cast
    linear_combination 4 * h0 + 2 * h1

theorem dvd_fib_pred (q : ℕ) (hq : q.Prime) (h5 : q % 5 = 4) : q ∣ Nat.fib (q - 1) := by
  have hq2 : q ≠ 2 := by omega
  have hsq : IsSquare ((q : ℕ) : ZMod 5) := by
    rw [(ZMod.natCast_eq_natCast_iff' q 4 5).2 (by omega)]
    exact ⟨2, by decide⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨s, hs⟩ :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := q) (by norm_num) hq2).1 hsq
  have hs' : (5 : ZMod q) = s * s := by simpa using hs
  have hb := (binet q s hs' (q - 1)).1
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h))
    have := hq.two_le
    omega
  have h4 : (4 : ZMod q) ≠ 0 := by simpa [show (4 : ZMod q) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
  have hAB : (1 + s) * (1 - s) = -4 := by linear_combination hs'
  have hA : (1 + s) ≠ 0 := fun h => h4 (by rw [h, zero_mul] at hAB; linear_combination hAB)
  have hB : (1 - s) ≠ 0 := fun h => h4 (by rw [h, mul_zero] at hAB; linear_combination hAB)
  rw [ZMod.pow_card_sub_one_eq_one hA, ZMod.pow_card_sub_one_eq_one hB, sub_self] at hb
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, mul_zero] at hs'
    have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).1
      ((ZMod.natCast_eq_zero_iff _ _).1 (by simpa using hs'))
    omega
  refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
  rcases mul_eq_zero.1 hb with h | h
  · exact (mul_eq_zero.1 h).elim (absurd · hs0) (absurd · (pow_ne_zero _ h2))
  · exact h

end FibDivProof

theorem OMA.solution : type_of% @OMA.S_oeis_a240239.main := by
  rintro q p k ⟨hp, -, hq, hdvd⟩ hform hk
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := Nat.le_of_dvd one_pos hdvd
    have := hq.two_le
    omega
  obtain ⟨a, ha⟩ : ∃ a, p = 2 * a + 1 := ⟨p / 2, by have := hp.eq_two_or_odd; omega⟩
  have : Fact q.Prime := ⟨hq⟩
  have := hp.two_le
  rcases hform with hplus | hminus
  · have hq4 : q % 4 = 3 := by
      obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
      have e : 2 * (2 * j + 1) * (2 * a + 1) + 1 = 4 * (2 * j * a + j + a) + 3 := by ring
      rw [hplus, hj, ha, e]
      omega
    have hsum : (Nat.fib (a + 1) : ZMod q) ^ 2 = -(Nat.fib a : ZMod q) ^ 2 := by
      have h0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      rw [ha, Nat.fib_two_mul_add_one] at h0
      push_cast at h0
      linear_combination h0
    have hy : (Nat.fib a : ZMod q) ≠ 0 := by
      intro h
      rw [h] at hsum
      have hg := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).1 h)
        ((ZMod.natCast_eq_zero_iff _ _).1 (by simpa using hsum : (Nat.fib (a + 1) : ZMod q) = 0))
      rw [Nat.fib_coprime_fib_succ a] at hg
      have := Nat.le_of_dvd one_pos hg
      have := hq.two_le
      omega
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy hsum hq4
  · have hq5 : q % 5 = 4 := by
      obtain ⟨j, hj⟩ : ∃ j, k = 10 * j + 5 := ⟨k / 10, by omega⟩
      have h1 : 2 * (10 * j + 5) * p = 5 * (4 * j * p + 2 * p) := by ring
      rw [hminus, hj, h1]
      omega
    have hg : Nat.gcd p (q - 1) = 1 := by
      refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => ?_
      have h5 : p ∣ 2 := (Nat.dvd_add_right hd).1 (by
        rw [show q - 1 + 2 = 2 * k * p by omega]
        exact dvd_mul_left p _)
      have := Nat.le_of_dvd (by norm_num) h5
      omega
    have hfg : q ∣ Nat.fib (Nat.gcd p (q - 1)) := by
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd hdvd (FibDivProof.dvd_fib_pred q hq hq5)
    rw [hg] at hfg
    have := Nat.le_of_dvd one_pos hfg
    have := hq.two_le
    omega
