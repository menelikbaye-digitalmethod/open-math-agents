import OMAStatements.S_mo_335422
import Mathlib

/-! Proof outline: k = 4mn - m - n exactly when 4k + 1 = (4m - 1)(4n - 1), which happens exactly
when 4k + 1 has a prime divisor congruent to 3 mod 4 (the characterisation in the MathOverflow
answer). Every prime divisor of 4k + 1 is congruent to 1 mod 4 exactly when -1 is a square modulo
4k + 1 (Hensel lifting at each prime power and the Chinese remainder theorem), i.e. when
x^2 + 1 = t (4k + 1) for some natural numbers x, t. The polynomial
k (1 - (x^2 + 1 - t (4k + 1))^2) then takes exactly the elements of B as its positive values. -/

namespace OMA.Helpers_mo_335422
open OMA.S_mo_335422

lemma odd_of_dvd {p k : ℕ} (h : p ∣ 4 * k + 1) : p % 2 = 1 := by
  rcases Nat.even_or_odd p with he | hp
  · exfalso
    have h2 : 2 ∣ 4 * k + 1 := (even_iff_two_dvd.mp he).trans h
    omega
  · exact Nat.odd_iff.mp hp

lemma mod4_of_primes : ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1) → n % 4 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn h
    rcases Nat.lt_or_ge n 2 with h1 | h1
    · obtain rfl : n = 1 := by omega
      rfl
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · simp [h0] at hm; omega
        · exact h0
      have hlt : m < n := by
        rw [hm]
        have := hp.two_le
        nlinarith
      have hmm := ih m hlt hm0 (fun p hp' hpd => h p hp' (by rw [hm]; exact Dvd.dvd.mul_left hpd _))
      have hmf := h _ hp (Nat.minFac_dvd n)
      rw [hm, Nat.mul_mod, hmf, hmm]

lemma A_iff (k : ℕ) : k ∈ A ↔ ∃ p : ℕ, p.Prime ∧ p ∣ 4 * k + 1 ∧ p % 4 = 3 := by
  constructor
  · rintro ⟨m, n, hm, hn, h⟩
    have e : 4 * k + 1 = (4 * m - 1) * (4 * n - 1) := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [show 4 * (m' + 1) - 1 = 4 * m' + 3 by omega, show 4 * (n' + 1) - 1 = 4 * n' + 3 by omega]
      zify at h ⊢
      linear_combination 4 * h
    have hm3 : (4 * m - 1) % 4 = 3 := by omega
    by_contra hno
    push Not at hno
    have := mod4_of_primes (4 * m - 1) (by omega) (fun p hp hpd => by
      have hd : p ∣ 4 * k + 1 := by rw [e]; exact Dvd.dvd.mul_right hpd _
      have h2 := odd_of_dvd hd
      have h3 := hno p hp hd
      omega)
    omega
  · rintro ⟨p, hp, ⟨q, hq⟩, h3⟩
    have hq3 : q % 4 = 3 := by
      have h1 : (p * q) % 4 = 1 := by rw [← hq]; omega
      rw [Nat.mul_mod, h3] at h1
      have := Nat.mod_lt q (show 0 < 4 by norm_num)
      interval_cases hr : q % 4 <;> simp_all
    obtain ⟨m', hm'⟩ : ∃ m', p = 4 * m' + 3 := ⟨p / 4, by omega⟩
    obtain ⟨n', hn'⟩ : ∃ n', q = 4 * n' + 3 := ⟨q / 4, by omega⟩
    refine ⟨m' + 1, n' + 1, by omega, by omega, ?_⟩
    rw [hm', hn'] at hq
    qify at hq ⊢
    linear_combination (1 / 4 : ℚ) * hq

theorem B_iff (k : ℕ) : k ∈ B ↔ 0 < k ∧ ∀ p : ℕ, p.Prime → p ∣ 4 * k + 1 → p % 4 = 1 := by
  unfold B
  simp only [Set.mem_ofPred_eq, A_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h p hp hd
    have h2 := odd_of_dvd hd
    by_contra h1
    exact h ⟨p, hp, hd, by omega⟩
  · rintro h ⟨p, hp, hd, h3⟩
    have := h p hp hd
    omega

/-- Hensel lifting of square roots of -1 modulo prime powers. -/
lemma hensel (p : ℕ) (hp : p.Prime) (h1 : p % 4 = 1) :
    ∀ e : ℕ, ∃ x : ℤ, (p : ℤ) ^ (e + 1) ∣ x ^ 2 + 1 := by
  have hpf : Fact p.Prime := ⟨hp⟩
  intro e
  induction e with
  | zero =>
    obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (show p % 4 ≠ 3 by omega)
    refine ⟨(y.val : ℤ), ?_⟩
    rw [zero_add, pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hy]
    ring
  | succ e ih =>
    obtain ⟨x, s, hs⟩ := ih
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hnd : ¬ (p : ℤ) ∣ 2 * x := by
      intro hd
      rcases hpz.dvd_or_dvd hd with h2 | hx
      · have : (p : ℤ) ∣ 2 := h2
        have h2' : p ∣ 2 := by exact_mod_cast this
        have := Nat.le_of_dvd (by norm_num) h2'
        have := hp.two_le
        interval_cases p
        simp_all
      · have h1' : (p : ℤ) ∣ x ^ 2 + 1 := Dvd.dvd.trans (dvd_pow_self _ (by omega)) ⟨s, hs⟩
        have hx2 : (p : ℤ) ∣ x ^ 2 := Dvd.dvd.mul_left hx x |>.trans (by rw [sq])
        have : (p : ℤ) ∣ 1 := by
          have := dvd_sub h1' hx2
          simpa using this
        exact hpz.not_dvd_one this
    have hc : IsCoprime (p : ℤ) (2 * x) := (Irreducible.coprime_iff_not_dvd hpz.irreducible).mpr hnd
    obtain ⟨u, w, huw⟩ := hc
    refine ⟨x + (-s * w) * (p : ℤ) ^ (e + 1), s * u + s ^ 2 * w ^ 2 * (p : ℤ) ^ e, ?_⟩
    have : (x + (-s * w) * (p : ℤ) ^ (e + 1)) ^ 2 + 1 =
        (x ^ 2 + 1) + (-s) * (w * (2 * x)) * (p : ℤ) ^ (e + 1) + s ^ 2 * w ^ 2 * (p : ℤ) ^ (2 * (e + 1)) := by
      ring
    rw [this, hs]
    have hw : w * (2 * x) = 1 - u * p := by linarith
    rw [hw]
    ring

lemma isSquare_of_primes : ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1) →
    IsSquare (-1 : ZMod n) := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro _ h
    have h1 := h p hp (dvd_pow_self p (by omega))
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    obtain ⟨x, hx⟩ := hensel p hp h1 e'
    refine ⟨(x : ZMod (p ^ (e' + 1))), ?_⟩
    have h0 : ((x ^ 2 + 1 : ℤ) : ZMod (p ^ (e' + 1))) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hx
    push_cast at h0
    linear_combination -h0
  | zero => intro h; omega
  | one => intro _ _; exact ⟨0, Subsingleton.elim _ _⟩
  | coprime a b ha hb hab iha ihb =>
    intro _ h
    exact ZMod.isSquare_neg_one_mul hab (iha (by omega) fun p hp hd => h p hp (Dvd.dvd.mul_right hd b))
      (ihb (by omega) fun p hp hd => h p hp (Dvd.dvd.mul_left hd a))

lemma exists_dvd_of_primes (n : ℕ) (hn : 0 < n) (h : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1) :
    ∃ x : ℕ, n ∣ x ^ 2 + 1 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨y, hy⟩ := isSquare_of_primes n hn h
  refine ⟨y.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hy]
  ring

lemma primes_of_dvd (n x : ℕ) (h : n ∣ x ^ 2 + 1) (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : p % 4 ≠ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((x ^ 2 + 1 : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact hd.trans h
  push_cast at h0
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (by linear_combination h0)

open MvPolynomial in
/-- the polynomial k (1 - (x^2 + 1 - t (4k + 1))^2) -/
noncomputable def Q : MvPolynomial (Fin 3) ℤ :=
  X 0 * (1 - (X 1 ^ 2 + 1 - X 2 * (4 * X 0 + 1)) ^ 2)

lemma eval_Q (v : Fin 3 → ℕ) : MvPolynomial.eval (fun i => (v i : ℤ)) Q =
    (v 0 : ℤ) * (1 - ((v 1 : ℤ) ^ 2 + 1 - (v 2 : ℤ) * (4 * (v 0 : ℤ) + 1)) ^ 2) := by
  simp [Q]

theorem poly (k : ℕ) : k ∈ B ↔ 0 < k ∧ ∃ v : Fin 3 → ℕ, MvPolynomial.eval (fun i => (v i : ℤ)) Q = (k : ℤ) := by
  rw [B_iff]
  refine and_congr_right fun hk => ?_
  constructor
  · intro h
    obtain ⟨x, t, ht⟩ := exists_dvd_of_primes (4 * k + 1) (by omega) h
    refine ⟨![k, x, t], ?_⟩
    rw [eval_Q]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have : ((x : ℤ) ^ 2 + 1 - (t : ℤ) * (4 * (k : ℤ) + 1)) = 0 := by
      have : ((x ^ 2 + 1 : ℕ) : ℤ) = ((4 * k + 1) * t : ℕ) := by rw [ht]
      push_cast at this
      linarith
    rw [this]
    ring
  · rintro ⟨v, hv⟩ p hp hd
    rw [eval_Q] at hv
    set z : ℤ := (v 1 : ℤ) ^ 2 + 1 - (v 2 : ℤ) * (4 * (v 0 : ℤ) + 1) with hz
    have hz0 : z = 0 := by
      by_contra hne
      have h1 : 1 ≤ z ^ 2 := by
        have : 0 < z ^ 2 := by positivity
        omega
      have h2 : (v 0 : ℤ) * (1 - z ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have : (0 : ℤ) < k := by exact_mod_cast hk
      linarith
    rw [hz0] at hv
    have hv0 : v 0 = k := by
      have : (v 0 : ℤ) = k := by linarith
      exact_mod_cast this
    have hdiv : 4 * k + 1 ∣ v 1 ^ 2 + 1 := by
      refine ⟨v 2, ?_⟩
      have : ((v 1 ^ 2 + 1 : ℕ) : ℤ) = ((4 * k + 1) * v 2 : ℕ) := by
        push_cast
        rw [← hv0]
        linarith
      exact_mod_cast this
    have h3 := primes_of_dvd (4 * k + 1) (v 1) hdiv p hp hd
    have h2 := odd_of_dvd hd
    omega

theorem result : type_of% @OMA.S_mo_335422.main := ⟨⟨3, Q, poly⟩, B_iff⟩

end OMA.Helpers_mo_335422

theorem OMA.solution : type_of% @OMA.S_mo_335422.main := OMA.Helpers_mo_335422.result
