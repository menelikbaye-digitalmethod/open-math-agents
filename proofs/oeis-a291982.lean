import OMAStatements.S_oeis_a291982
import Mathlib

/-!
# OEIS A291982: n*(n+1) divides a(n) = Euler(n, n+1) * 2^valuation(n+1, 2) for even n >= 2

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. (1) E_n(x+1) + E_n(x) = 2x^n, and E_n(0) = 0 for even n >= 2 (from E_n(1-x) = (-1)^n E_n(x), or from
the generating function 2/(e^t+1) of the values E_n(0), whose non-constant part is odd). (2)
Telescoping (1) over x = 0..n gives, for even n, E_n(n+1) = 2S with S = sum_{j=1..n} (-1)^j j^n; n+1
is odd, so a(n) = 2S. (3) n+1 divides S: pair j with n+1-j; the signs are opposite and the n-th
powers are congruent mod n+1 because n is even. (4) n divides 2S. For an odd prime power q dividing
n, split 1..n into blocks of length 2q and pair j with j+q: opposite signs, equal powers mod q, so q
divides S. For 2^e exactly dividing n (e >= 1): even j give j^n = 0 mod 2^e since n >= e, odd j give
j^n = 1 mod 2^e since 2^e divides n and odd^(2^e) = 1 mod 2^e; the n/2 odd indices all carry sign
-1, so S = -n/2 and 2S = -n = 0 mod 2^e. (5) gcd(n, n+1) = 1, so n(n+1) divides 2S = a(n).
-/

open OMA.S_oeis_a291982

namespace OMA.A291982Proof

open Finset

lemma euler_rec (n : ℕ) (x : ℚ) :
    euler n x = x ^ n - (1 / 2) * ∑ k ∈ range n, (n.choose k : ℚ) * euler k x := by
  rw [euler, ← Fin.sum_univ_eq_sum_range]

lemma binomial (n : ℕ) (x : ℚ) :
    ∑ k ∈ range n, (n.choose k : ℚ) * x ^ k = (x + 1) ^ n - x ^ n := by
  have h := add_pow x 1 n
  simp only [one_pow, mul_one] at h
  rw [sum_range_succ] at h
  simp only [Nat.choose_self, Nat.cast_one, mul_one] at h
  simp_rw [mul_comm (x ^ _) (_ : ℚ)] at h
  linarith

lemma euler_step (n : ℕ) (x : ℚ) : euler n (x + 1) + euler n x = 2 * x ^ n := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rw [euler_rec n (x + 1), euler_rec n x]
    have hs : (∑ k ∈ range n, (n.choose k : ℚ) * euler k (x + 1)) +
        (∑ k ∈ range n, (n.choose k : ℚ) * euler k x) =
        2 * ∑ k ∈ range n, (n.choose k : ℚ) * x ^ k := by
      rw [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro k hk
      have h := ih k (mem_range.mp hk) x
      nlinarith
    rw [binomial] at hs
    linarith

lemma euler_poly (n : ℕ) : ∃ p : Polynomial ℚ, ∀ x, p.eval x = euler n x := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let p (k : Fin n) := Classical.choose (ih k k.isLt)
    have hp (k : Fin n) (x : ℚ) : (p k).eval x = euler k x :=
      Classical.choose_spec (ih k k.isLt) x
    refine ⟨Polynomial.X ^ n - Polynomial.C (1 / 2) *
      ∑ k : Fin n, Polynomial.C (n.choose k : ℚ) * p k, ?_⟩
    intro x
    rw [euler]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, hp]

-- Translation preserves the leading coefficient, whereas negation reverses it.
lemma anti_shift_zero (p : Polynomial ℚ)
    (h : ∀ x : ℚ, p.eval (x + 1) = -p.eval x) : p = 0 := by
  have hp : p.comp (Polynomial.X + Polynomial.C 1) = -p := by
    apply Polynomial.funext
    intro x
    simpa using h x
  have hc := congrArg Polynomial.leadingCoeff hp
  rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; decide),
    Polynomial.leadingCoeff_neg] at hc
  simp only [Polynomial.leadingCoeff_X_add_C, one_pow, mul_one] at hc
  exact Polynomial.leadingCoeff_eq_zero.mp (by linarith)

lemma euler_reflect (n : ℕ) (x : ℚ) : euler n (1 - x) = (-1 : ℚ) ^ n * euler n x := by
  obtain ⟨q, hq⟩ := euler_poly n
  let p : Polynomial ℚ := q.comp (1 - Polynomial.X) -
    Polynomial.C ((-1 : ℚ) ^ n) * q
  have hp : p = 0 := by
    apply anti_shift_zero
    intro t
    have h₁ := euler_step n t
    have h₂ := euler_step n (-t)
    have hn : (-t) ^ n = (-1 : ℚ) ^ n * t ^ n := by rw [← mul_pow]; congr 1; ring
    simp only [p, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, hq]
    rw [show 1 - (t + 1) = -t by ring, show 1 - t = -t + 1 by ring]
    rw [hn] at h₂
    linear_combination h₂ - (-1 : ℚ) ^ n * h₁
  have hx := congrArg (Polynomial.eval x) hp
  simpa [p, hq, sub_eq_zero] using hx

lemma euler_zero (n : ℕ) (hn : 0 < n) (he : Even n) : euler n 0 = 0 := by
  have h := euler_step n 0
  have hr := euler_reflect n 0
  rw [he.neg_one_pow] at hr
  simp [hn.ne'] at h hr
  linarith

def S (n m : ℕ) : ℤ := ∑ j ∈ range m, (-1 : ℤ) ^ j * (j : ℤ) ^ n

lemma telescoping (n m : ℕ) :
    (-1 : ℚ) ^ m * euler n (m : ℚ) = euler n 0 - 2 * (S n m : ℚ) := by
  induction m with
  | zero => simp [S]
  | succ m ih =>
    have hs : S n (m + 1) = S n m + (-1 : ℤ) ^ m * (m : ℤ) ^ n :=
      sum_range_succ _ _
    rw [hs]
    push_cast
    rw [pow_succ]
    have h := euler_step n (m : ℚ)
    linear_combination -(-1 : ℚ) ^ m * h + ih

lemma a_eq (n : ℕ) (hn : 0 < n) (he : Even n) : a n = (2 * S n (n + 1) : ℤ) := by
  have ho : Odd (n + 1) := he.add_odd odd_one
  have hv : padicValNat 2 (n + 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by
      simpa [even_iff_two_dvd] using (Nat.not_even_iff_odd.mpr ho))
  have ht := telescoping n (n + 1)
  rw [ho.neg_one_pow, euler_zero n hn he] at ht
  simp only [a, hv, pow_zero, mul_one, Nat.cast_add, Nat.cast_one] at *
  push_cast
  linarith

-- A full period has the same sum after any shift of its starting point.
lemma sum_shift {R : Type*} [CommRing R] (f : ℕ → R) (n q : ℕ)
    (h : ∀ j, f (n + j) = f j) :
    ∑ j ∈ range n, f (q + j) = ∑ j ∈ range n, f j := by
  have h₁ := sum_range_add f n q
  have h₂ := sum_range_add f q n
  rw [Nat.add_comm q n] at h₂
  simp_rw [h] at h₁
  linear_combination h₁ - h₂

-- Modulo an odd divisor, shifting by that divisor reverses every sign.
lemma odd_dvd_sum (n q : ℕ) (hn : 0 < n) (he : Even n) (hq : Odd q) (hqn : q ∣ n) :
    (q : ℤ) ∣ 2 * S n (n + 1) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
  let f (j : ℕ) : ZMod q := (-1 : ZMod q) ^ j * (j : ZMod q) ^ n
  have hn0 : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqn
  have hp (j : ℕ) : f (n + j) = f j := by
    simp [f, pow_add, he.neg_one_pow, hn0]
  have ha (j : ℕ) : f (q + j) = -f j := by
    simp [f, pow_add, hq.neg_one_pow]
  have hs := sum_shift f n q hp
  simp_rw [ha, sum_neg_distrib] at hs
  have hz : (2 : ZMod q) * ∑ j ∈ range n, f j = 0 := by
    linear_combination -hs
  simpa [S, sum_range_succ, f, hn0, hn.ne'] using hz

-- Reflection sends the sum to its negative. Divisibility of twice the sum suffices.
lemma successor_dvd_sum (n : ℕ) (hn : 0 < n) (he : Even n) :
    (n + 1 : ℤ) ∣ 2 * S n (n + 1) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (n + 1)).mp
  let f (j : ℕ) : ZMod (n + 1) := (-1 : ZMod (n + 1)) ^ j * (j : ZMod (n + 1)) ^ n
  have hz : (n : ZMod (n + 1)) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_self (n + 1))
  have hp (j : ℕ) (hj : j < n) : f (n - j) = -f (j + 1) := by
    have hb : ((n - j : ℕ) : ZMod (n + 1)) = -((j : ZMod (n + 1)) + 1) := by
      rw [Nat.cast_sub (by omega)]
      linear_combination hz
    have hs : (-1 : ZMod (n + 1)) ^ (n - j) = (-1 : ZMod (n + 1)) ^ j := by
      rw [neg_one_pow_eq_pow_mod_two (n - j), neg_one_pow_eq_pow_mod_two j]
      congr 1
      have := Nat.even_iff.mp he
      omega
    simp only [f, hb, hs, he.neg_pow, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have hr := sum_range_reflect (fun j => f (j + 1)) n
  have hr' : (∑ j ∈ range n, f (j + 1)) = -(∑ j ∈ range n, f (j + 1)) := by
    calc
      _ = ∑ j ∈ range n, f (n - 1 - j + 1) := hr.symm
      _ = _ := ?_
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    rw [show n - 1 - j + 1 = n - j by have := mem_range.mp hj; omega]
    exact hp j (mem_range.mp hj)
  have hs : (2 : ZMod (n + 1)) * ∑ j ∈ range n, f (j + 1) = 0 := by
    linear_combination hr'
  simpa [S, sum_range_succ', f, hn.ne'] using hs

-- Euler's theorem gives the odd-base congruence modulo the power of two.
lemma odd_power (e n j : ℕ) (hd : 2 ^ e ∣ n) (hj : Odd j) :
    (j : ZMod (2 ^ e)) ^ n = 1 := by
  by_cases he : e = 0
  · subst e
    change (j : ZMod 1) ^ n = 1
    exact Subsingleton.elim _ _
  have hc : j.Coprime (2 ^ e) := hj.coprime_two_right.pow_right e
  have ht := Nat.ModEq.pow_totient hc
  have ht' : (j : ZMod (2 ^ e)) ^ (2 ^ e).totient = 1 := by
    have := (ZMod.natCast_eq_natCast_iff (j ^ (2 ^ e).totient) 1 (2 ^ e)).mpr ht
    simpa using this
  have hd' : (2 ^ e).totient ∣ n := by
    rw [Nat.totient_prime_pow Nat.prime_two (Nat.pos_of_ne_zero he)]
    simp only [Nat.reduceSub, mul_one]
    exact (pow_dvd_pow 2 (Nat.sub_le e 1)).trans hd
  obtain ⟨r, hr⟩ := hd'
  rw [hr, pow_mul, ht', one_pow]

lemma even_power (e n j : ℕ) (hen : e ≤ n) (hj : Even j) :
    (j : ZMod (2 ^ e)) ^ n = 0 := by
  have h : 2 ^ e ∣ j ^ n :=
    (pow_dvd_pow_of_dvd hj.two_dvd e).trans (pow_dvd_pow j hen)
  simpa using (ZMod.natCast_eq_zero_iff (j ^ n) (2 ^ e)).mpr h

lemma two_power_dvd_sum (n e : ℕ) (hn : 0 < n) (he : Even n) (hd : 2 ^ e ∣ n) :
    ((2 ^ e : ℕ) : ℤ) ∣ 2 * S n (n + 1) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ e)).mp
  have hen : e ≤ n := (Nat.lt_two_pow_self (n := e)).le.trans (Nat.le_of_dvd hn hd)
  let f (j : ℕ) : ZMod (2 ^ e) := (-1 : ZMod (2 ^ e)) ^ j * (j : ZMod (2 ^ e)) ^ n
  have hf (k : ℕ) : f (2 * k) = 0 := by
    simp only [f, even_power e n (2 * k) hen (even_two_mul k), mul_zero]
  have hg (k : ℕ) : f (2 * k + 1) = -1 := by
    have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
    simp only [f, odd_power e n (2 * k + 1) hd ho, mul_one, ho.neg_one_pow]
  have hs (k : ℕ) : (∑ j ∈ range (2 * k), f j) = -(k : ZMod (2 ^ e)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        sum_range_succ, sum_range_succ, ih, hf, hg]
      push_cast
      ring
  obtain ⟨k, hk⟩ := he
  have hk' : n = 2 * k := by omega
  have hn0 : (n : ZMod (2 ^ e)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hsum : (S n (n + 1) : ZMod (2 ^ e)) = -(k : ZMod (2 ^ e)) := by
    simp only [S, sum_range_succ]
    push_cast
    change (∑ j ∈ range n, f j) + (-1 : ZMod (2 ^ e)) ^ n * (n : ZMod (2 ^ e)) ^ n = _
    rw [hn0, zero_pow hn.ne', mul_zero, add_zero, hk', hs]
  push_cast
  rw [hsum]
  have hcast : (2 : ZMod (2 ^ e)) * k = 0 := by
    simpa [hk'] using hn0
  linear_combination -hcast

-- Combine the entire odd part with the power of two, using their coprimality.
lemma n_dvd_sum (n : ℕ) (hn : 0 < n) (he : Even n) :
    (n : ℤ) ∣ 2 * S n (n + 1) := by
  obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hc : (2 ^ e).Coprime m := hm.coprime_two_left.pow_left e
  have h₂ := two_power_dvd_sum n e hn he (by rw [hnm]; exact dvd_mul_right _ _)
  have hm' := odd_dvd_sum n m hn he hm (by rw [hnm]; exact dvd_mul_left _ _)
  have hprod := hc.isCoprime.mul_dvd h₂ hm'
  simpa only [← Nat.cast_mul, ← hnm] using hprod

end OMA.A291982Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a291982.main := by
  intro n hn he
  have hn' : 0 < n := by omega
  have h₁ := OMA.A291982Proof.n_dvd_sum n hn' he
  have h₂ := OMA.A291982Proof.successor_dvd_sum n hn' he
  have hc : n.Coprime (n + 1) := by simp
  have hd : (n : ℤ) * ((n : ℤ) + 1) ∣ 2 * OMA.A291982Proof.S n (n + 1) := by
    exact hc.isCoprime.mul_dvd h₁ (by simpa using h₂)
  obtain ⟨z, hz⟩ := hd
  refine ⟨z, ?_⟩
  rw [OMA.A291982Proof.a_eq n hn' he, hz]
  push_cast
  ring
