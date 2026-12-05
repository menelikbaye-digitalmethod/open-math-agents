import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2_H2_R1
import Mathlib.Data.Nat.Log

-- Credit: @Oceanswave

/-!
# Proof of `CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R2.H2.R1.H1`

We prove that for any predicate `P : ℕ → Prop`, positive lower dyadic density is equivalent to
positive lower natural density:
* (`→`) Given `2 ^ k ≤ d * S.card` for `k ≥ k₀`, for any `N ≥ 2 ^ k₀` let `k = Nat.log 2 N`.
  Then `k₀ ≤ k` and `2 ^ k ≤ N < 2 ^ (k + 1) = 2 * 2 ^ k ≤ (2 * d) * S.card`, while every
  element `< 2 ^ k` is also `< N`.
* (`←`) Given `N ≤ d * S.card` for `N ≥ N₀`, for any `k ≥ N₀` we have `N₀ ≤ k < 2 ^ k`, so
  applying the natural-density bound at `N = 2 ^ k` yields the dyadic bound directly.
-/

private lemma lt_two_pow (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2_H2_R1.H1 := by
  intro P
  constructor
  · rintro ⟨d, k₀, hd, hk⟩
    refine ⟨2 * d, 2 ^ k₀, by omega, fun N hN => ?_⟩
    have hpow_pos : 0 < 2 ^ k₀ := Nat.pos_of_ne_zero (pow_ne_zero k₀ (by decide))
    have hN_ne : N ≠ 0 := by omega
    let k : ℕ := Nat.log 2 N
    have hk_ge : k₀ ≤ k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hN_ne).mpr hN
    have hle : 2 ^ k ≤ N := Nat.pow_log_le_self 2 hN_ne
    have hlt : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    obtain ⟨S, hS, hcard⟩ := hk k hk_ge
    refine ⟨S, fun n hn => ⟨lt_of_lt_of_le (hS n hn).1 hle, (hS n hn).2⟩, ?_⟩
    rw [pow_succ] at hlt
    have hmul : 2 ^ k * 2 ≤ (2 * d) * S.card := by
      calc 2 ^ k * 2 = 2 * 2 ^ k := by ring
        _ ≤ 2 * (d * S.card) := Nat.mul_le_mul_left 2 hcard
        _ = (2 * d) * S.card := by ring
    omega
  · rintro ⟨d, N₀, hd, hN⟩
    refine ⟨d, N₀, hd, fun k hk => ?_⟩
    exact hN (2 ^ k) (le_trans hk (lt_two_pow k).le)
