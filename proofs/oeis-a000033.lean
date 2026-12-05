import OMAStatements.S_oeis_a000033
import Mathlib

open Polynomial Finset OMA.S_oeis_a000033

theorem sd (p : ℕ) [Fact p.Prime] (m j : ℕ) (hj : j < 2 * p) :
    ((m + 2 * p).choose j : ZMod p) + m.choose j = 2 * (m + p).choose j := by
  have := congrArg (coeff · j) (show ((1 : (ZMod p)[X]) + X) ^ (m + 2 * p) + (1 + X) ^ m
    - 2 * (1 + X) ^ (m + p) = (1 + X) ^ m * X ^ (2 * p) by
      simp only [pow_add, two_mul, add_pow_char, one_pow]; ring)
  simpa [coeff_one_add_X_pow, coeff_mul_X_pow', not_le.2 hj, sub_eq_zero] using this

theorem A {R : Type*} [CommRing R] {e f0 f1 f2 g0 g1 g2 : R} (hg : g2 + g0 = 2 * g1)
    (h : 2 * f2 = 2 * f1) (h0 : f2 = f0 ∨ g0 = 0) :
    e * f2 * g2 + e * f0 * g0 = 2 * (e * f1 * g1) := by
  rcases h0 with rfl | rfl <;> linear_combination e * (f2 * hg + g1 * h)

theorem OMA.solution : type_of% @OMA.S_oeis_a000033.main := by
  intro n p hn hp
  have := Fact.mk hp
  have := hp.two_le
  have c2 (k : ℕ) : 2 * (k.choose 2 : ZMod p) = k * (k - 1) := by
    induction k <;> simp [Nat.choose_succ_succ, mul_add, *]; ring
  have h2 (k : ℕ) : 2 * ((k + p).choose 2 : ZMod p) = 2 * k.choose 2 := by simp [c2]
  have E : ∀ m ≤ n + 2 * p, signedValue m = ∑ r ∈ range (n + 2 * p + 1), signedTerm m r :=
    fun m hm => sum_subset (range_mono (by omega)) fun r _ h => by
      simp [signedTerm, show m - r = 0 by simp at h; omega]
  have he : (signedValue (n + 2 * p) : ZMod p) + signedValue n = 2 * signedValue (n + p) := by
    simp (disch := omega) only [E, Int.cast_sum, ← sum_add_distrib,
      mul_sum]
    refine sum_congr rfl fun r _ => ?_
    push_cast [signedTerm]
    rcases lt_or_ge r p with h | h
    · refine A (by
        simp only [rookCount, Nat.cast_add, add_right_comm n (2 * p), add_right_comm n p,
          Nat.sub_add_comm (by omega : 1 ≤ n + r)]
        linear_combination sd p (n + r) (2 * r) (by omega) + sd p (n + r - 1) (2 * r) (by omega))
        (by rw [show n + 2 * p - r = n + p - r + p by omega, h2])
        ?_
      rcases le_or_gt r n with h' | h'
      · left
        rw [show n + 2 * p - r = n - r + 2 * p by omega]
        linear_combination sd p (n - r) 2 (by omega) + h2 (n - r)
      · right
        simp (disch := omega) [rookCount, Nat.choose_eq_zero_of_lt]
    · simp [(ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_factorial hp.pos h)]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast [a, pow_add, pow_mul, ZMod.pow_card]
  linear_combination (-1 : ZMod p) ^ n * he
