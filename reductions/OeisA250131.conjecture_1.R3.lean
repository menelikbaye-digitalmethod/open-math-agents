import FormalConjectures.OEIS.«250131»
import Mathlib.Data.Nat.Digits.Div

-- Reduction OeisA250131.conjecture_1.R3 of Odd part of the digital sum of $3^n$ divided by the maximal power of $3$ — conjecture 1
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The decimal length gives a lower bound on the first possible exponent for a
normalized sum of a given size. At the first occurrence of a composite, any
prime divisor represented before that bound already removes it from the sieve.
-/

namespace OMA.R_OeisA250131_conjecture_1_R3

open Nat OeisA250131

private theorem b_add_two {j : ℕ} (hj : 1 ≤ j) : b (j + 2) = a j := by
  cases j with
  | zero => omega
  | succ j => rfl

private theorem exponent_lt_of_decimal_window {j m d : ℕ}
    (hj : (3 : ℕ) ^ j < 10 ^ d) (hm : 10 ^ d ≤ (3 : ℕ) ^ m) : j < m :=
  (pow_lt_pow_iff_right₀ (by norm_num : 1 < (3 : ℕ))).1 (hj.trans_le hm)

private theorem pow_three_lt_pow_ten {j d : ℕ} (hj : j ≤ 2 * d) (hd : 0 < d) :
    (3 : ℕ) ^ j < 10 ^ d := calc
  3 ^ j ≤ (3 : ℕ) ^ (2 * d) := pow_le_pow_right' (by norm_num) hj
  _ = 9 ^ d := by rw [pow_mul]; norm_num
  _ < 10 ^ d := Nat.pow_lt_pow_left (by norm_num : (9 : ℕ) < 10) hd.ne'

private theorem normalized_prime {j p u v : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p)
    (hs : (Nat.digits 10 (3 ^ j)).sum = 2 ^ u * 3 ^ v * p) : a j = p := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hleft : 2 ^ u * 3 ^ v ≠ (0 : ℕ) := by positivity
  have htwo : padicValNat 2 (2 ^ u * 3 ^ v * p) = u := by
    rw [padicValNat.mul hleft hp.ne_zero, padicValNat_mul_pow_left u v (by norm_num : 2 ≠ 3),
      padicValNat_primes (by omega : 2 ≠ p), add_zero]
  have hthree : padicValNat 3 (2 ^ u * 3 ^ v * p) = v := by
    rw [padicValNat.mul hleft hp.ne_zero, padicValNat_mul_pow_right u v (by norm_num : 3 ≠ 2),
      padicValNat_primes (by omega : 3 ≠ p), add_zero]
  simp only [a, hs, hthree, htwo]
  rw [mul_comm (3 ^ v) (2 ^ u), Nat.mul_comm (2 ^ u * 3 ^ v) p]
  exact Nat.mul_div_cancel _ (by positivity)

/-- A normalized sum of size `a m` needs at least that many decimal digits.
This follows from the divisibility-by-nine test, formalized as `Nat.nine_dvd_iff`. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → 10 ^ (a m - 1) ≤ (3 : ℕ) ^ m

/-- The small-prime occurrence table checked in R2 of Shevelev's sieve
conjecture, https://github.com/lefttosolve2/open-math-agents/pull/30269. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p < 29947 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * p ^ 2 ∧ b k = p

/-- For a first occurrence of a composite with no small prime factor, suppose
no prime divisor occurs before the decimal-length bound for the composite.
Then at an earlier exponent the raw digit sum is a prime divisor times powers
of two and three. -/
def H3 : Prop :=
  ∀ m : ℕ, 2 ≤ m → 1 < a m → ¬ (a m).Prime → 29947 ≤ (a m).minFac →
    (∀ j : ℕ, 1 ≤ j → j < m → a j ≠ a m) →
    (∀ j : ℕ, 1 ≤ j → (3 : ℕ) ^ j < 10 ^ (a m - 1) →
      ¬ ((a j).Prime ∧ a j ∣ a m)) →
    ∃ j p u v : ℕ, 1 ≤ j ∧ j < m ∧ p.Prime ∧ 5 ≤ p ∧ p ∣ a m ∧
      (Nat.digits 10 (3 ^ j)).sum = 2 ^ u * 3 ^ v * p

theorem main : H1 → H2 → H3 → type_of% @OeisA250131.conjecture_1 := by
  intro hlength hsmall hlate n hn
  rcases hn with ⟨hn₁, hne, hprior⟩
  by_cases hn₄ : n < 4
  · interval_cases n
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact (hne a_1).elim
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 2 ≤ m ∧ n = m + 2 := ⟨n - 2, by omega, by omega⟩
  have hnorm := b_add_two (by omega : 1 ≤ m)
  rw [hnorm] at hne ⊢
  have hpos : 0 < a m := by
    by_contra! hz
    have hbzero : b (m + 2) = 0 := hnorm.trans (Nat.eq_zero_of_le_zero hz)
    exact hprior 1 ⟨by omega, by omega, by norm_num [b]⟩ (hbzero ▸ dvd_zero _)
  by_contra hcomp
  let p := (a m).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hsq : p ^ 2 ≤ a m := Nat.minFac_sq_le_self hpos hcomp
  have hwindow := hlength m hm
  have block (j : ℕ) (hj : 1 ≤ j) (hjm : j < m) (hjne : a j ≠ 1)
      (hdiv : a j ∣ a m) : False := by
    have hbj := b_add_two hj
    exact hprior (j + 2) ⟨by omega, by omega, hbj ▸ hjne⟩ (by rwa [hbj, hnorm])
  by_cases hpSmall : p < 29947
  · obtain ⟨k, hk₁, hk₂, hbk⟩ := hsmall p hp hpSmall
    have hpow : 10 ^ (p ^ 2 - 1) ≤ (3 : ℕ) ^ m :=
      (pow_le_pow_right' (by norm_num : 1 ≤ (10 : ℕ)) (Nat.sub_le_sub_right hsq 1)).trans hwindow
    have hpSq : 4 ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
    have hkBefore : k < m + 2 := by
      by_contra! hkLate
      have htooShort := pow_three_lt_pow_ten (j := m) (d := p ^ 2 - 1) (by omega) (by omega)
      exact (not_lt_of_ge hpow) htooShort
    exact hprior k ⟨hk₁, hkBefore, hbk ▸ hp.ne_one⟩ (by rw [hbk, hnorm]; exact Nat.minFac_dvd _)
  · have hcut : 29947 ≤ p := by omega
    have hfirst (j : ℕ) (hj : 1 ≤ j) (hjm : j < m) : a j ≠ a m := by
      intro heq
      exact block j hj hjm (heq ▸ hne) (heq ▸ dvd_rfl)
    have hmiss (j : ℕ) (hj : 1 ≤ j) (hshort : (3 : ℕ) ^ j < 10 ^ (a m - 1)) :
        ¬ ((a j).Prime ∧ a j ∣ a m) := by
      rintro ⟨hprime, hdiv⟩
      exact block j hj (exponent_lt_of_decimal_window hshort hwindow) hprime.ne_one hdiv
    obtain ⟨j, q, u, v, hj, hjm, hq, hq₅, hdiv, hsum⟩ :=
      hlate m hm (by omega) hcomp hcut hfirst hmiss
    have heq := normalized_prime hq hq₅ hsum
    exact block j hj hjm (heq ▸ hq.ne_one) (heq ▸ hdiv)

end OMA.R_OeisA250131_conjecture_1_R3
