import OMAReductions.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1
import Mathlib

-- Reduction wp-are-all-mersenne-numbers-of-prime-index-square-free.R1.H2.R1
-- of step wp-are-all-mersenne-numbers-of-prime-index-square-free.R1.H2
-- Credit: @galkatz373

/-!
# Euler's mod-8 Mersenne divisor theorem and exact prime-order lifting for `wp-are-all-mersenne-numbers-of-prime-index-square-free.R1.H2`

We prove unconditionally for any primes `p, q` with `100000 < q` and `q ^ 2 ∣ 2 ^ p - 1`:
1. **Oddness of `p` (`p_ge_three`):** `p ≠ 2`, hence `3 ≤ p` and `Odd p`.
2. **Exact multiplicative order (`orderOf_two_mod_q_sq`):** `orderOf (2 : ZMod (q ^ 2)) = p` (and
   likewise `orderOf (2 : ZMod q) = p`), because `2 ^ p ≡ 1 (mod q ^ 2)` and `2 ≢ 1 (mod q ^ 2)`.
3. **Quadratic residuosity of `2` mod `q` (`q_mod_eight`):** `(2 : ZMod q) = ((2 : ZMod q) ^ ((p + 1) / 2)) ^ 2`,
   so by the second supplement to quadratic reciprocity (`ZMod.exists_sq_eq_two_iff`),
   `q % 8 = 1 ∨ q % 8 = 7`.
4. **Two-way mod-8 split:**
   - `H1`: Wieferich primes `q > 100000` with `q % 8 = 1`, `q % (2 * p) = 1`, and `orderOf (2 : ZMod (q ^ 2)) = p`;
   - `H2`: Wieferich primes `q > 100000` with `q % 8 = 7`, `q % (2 * p) = 1`, and `orderOf (2 : ZMod (q ^ 2)) = p`.
-/

namespace OMA.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1_H2_R1

private theorem p_ge_three {p q : ℕ} (hp : p.Prime) (hq_big : 100000 < q)
    (hdvd : q ^ 2 ∣ 2 ^ p - 1) : 3 ≤ p := by
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hdvd
    have hle : q ^ 2 ≤ 3 := Nat.le_of_dvd (by decide : 0 < 3) (by simpa using hdvd)
    nlinarith
  have := hp.two_le
  omega

private theorem orderOf_two_mod_q_sq {p q : ℕ} (hp : p.Prime) (hq_big : 100000 < q)
    (hdvd : q ^ 2 ∣ 2 ^ p - 1) : orderOf (2 : ZMod (q ^ 2)) = p := by
  have h1 : (2 : ZMod (q ^ 2)) ^ p = 1 := by
    have h0 : ((2 ^ p - 1 : ℕ) : ZMod (q ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have h2p : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
    rw [Nat.cast_sub h2p, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hdvd_p : orderOf (2 : ZMod (q ^ 2)) ∣ p := orderOf_dvd_of_pow_eq_one h1
  have hne1 : orderOf (2 : ZMod (q ^ 2)) ≠ 1 := by
    intro hord1
    have h21 : (2 : ZMod (q ^ 2)) = 1 := by simpa [pow_one] using (orderOf_eq_one_iff.mp hord1)
    have h0 : ((1 : ℕ) : ZMod (q ^ 2)) = 0 := by
      have : (1 : ZMod (q ^ 2)) = 0 := by linear_combination h21
      simpa using this
    have hd1 : q ^ 2 ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (q ^ 2)).mp h0
    have := Nat.le_of_dvd (by decide) hd1
    nlinarith
  exact (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left hne1

private theorem q_mod_eight {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq_big : 100000 < q)
    (hdvd : q ^ 2 ∣ 2 ^ p - 1) : q % 8 = 1 ∨ q % 8 = 7 := by
  have : Fact q.Prime := ⟨hq⟩
  have hp3 : 3 ≤ p := p_ge_three hp hq_big hdvd
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_dvd : q ∣ 2 ^ p - 1 := dvd_trans (dvd_pow_self q (by decide)) hdvd
  have h2p : (2 : ZMod q) ^ p = 1 := by
    have h0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd
    rw [Nat.cast_sub (Nat.one_le_pow p 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hsq : IsSquare (2 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ ((p + 1) / 2), ?_⟩
    rw [← pow_add]
    have hexp : (p + 1) / 2 + (p + 1) / 2 = p + 1 := by
      obtain ⟨k, hk⟩ := hp_odd
      omega
    rw [hexp, pow_succ, h2p, one_mul]
  exact (ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)).mp hsq

/-- No prime `q ≡ 1 (mod 8)` above `100000` satisfies `q ^ 2 ∣ 2 ^ p - 1` for an odd prime `p`. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → 3 ≤ p → q.Prime → 100000 < q → q % 8 = 1 →
    2 ^ (q - 1) % q ^ 2 = 1 → q % (2 * p) = 1 → orderOf (2 : ZMod (q ^ 2)) = p →
    ¬ q ^ 2 ∣ 2 ^ p - 1

/-- No prime `q ≡ 7 (mod 8)` above `100000` satisfies `q ^ 2 ∣ 2 ^ p - 1` for an odd prime `p`. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → 3 ≤ p → q.Prime → 100000 < q → q % 8 = 7 →
    2 ^ (q - 1) % q ^ 2 = 1 → q % (2 * p) = 1 → orderOf (2 : ZMod (q ^ 2)) = p →
    ¬ q ^ 2 ∣ 2 ^ p - 1

theorem main : H1 → H2 → OMA.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1.H2 := by
  intro h1 h2 p q hp hq hwief hcong hbig hdvd
  have hp3 := p_ge_three hp hbig hdvd
  have hord := orderOf_two_mod_q_sq hp hbig hdvd
  rcases q_mod_eight hp hq hbig hdvd with h8 | h8
  · exact h1 p q hp hp3 hq hbig h8 hwief hcong hord hdvd
  · exact h2 p q hp hp3 hq hbig h8 hwief hcong hord hdvd

end OMA.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1_H2_R1
