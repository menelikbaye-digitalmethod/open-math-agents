import OMAStatements.S_oeis_a217499

-- Reduction oeis-a217499.R1 of A217499: Primes of the form 2*n^2 + 70*n + 33.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A217499 via cubic Mersenne divisors and the 2/3 Lucas-Lehmer test

Every prime p = f(n) = 2*n^2 + 70*n + 33 satisfies n = 3*m + 2, giving
p = 18*m^2 + 234*m + 181 = 1 (mod 36). Consequently, 2*p + 1 is always divisible by 3
(and 3 mod 8), and 4*p + 1 = 5 (mod 8) has Legendre symbol (2/q) = -1, so neither can
divide 2^p - 1.

The first viable linear prime divisor family is q = 6*p + 1 = 7 (mod 8). We prove
directly that whenever q = 6*p + 1 is prime and 2 is a cube modulo q, q properly divides
2^p - 1 (eliminating over 15% of the primes in A217499, e.g. m = 11 with p = 4933 and
q = 29599, m = 67 with p = 96661 and q = 579967). We also eliminate the initial prime
m = 0 (p = 181) directly via the proper divisor 43441 of 2^181 - 1.

For all remaining primes p = f(3*m + 2) (m >= 1), we reduce the conjecture using the
alternative-seed Lucas-Lehmer recurrence x -> x^2 - 2 starting at
u_0 = (2^p + 1) / 3 (= 2/3 mod 2^p - 1):
* H1 (known theorem, W. Bosma 1993, Math. Comp. 61, pp. 97-109): universality of
  starting value 2/3 in the Lucas-Lehmer test (u_{p-2} = 0 whenever 2^p - 1 is prime).
* H2 (known theorem, S. Y. Gebre-Egziabher 2000, UC Berkeley Ph.D. thesis; see also
  B. J. H. Jansen 2012, Mersenne primes and class field theory, Leiden Ph.D. thesis):
  for every prime p >= 7 with p = 1 (mod 4), the Lehmer symbol for starting value 2/3
  is (-1)^((p-1)/2) = +1, ruling out the negative square root -2^((p+1)/2) at the
  penultimate step u_{p-3}.
* H3 (open): ruling out the positive square root +2^(9*m^2 + 117*m + 91) at step
  u_{p-3} for primes p = f(3*m + 2) (m >= 1) not eliminated by q = 6*p + 1.
-/

namespace OMA.R_oeis_a217499_R1

open OMA.S_oeis_a217499

/-- Universality of the starting value 2/3 in the Lucas-Lehmer test (Bosma 1993):
    for every prime p >= 7 with 2^p - 1 prime, the (p - 2)-th iterate of x -> x^2 - 2
    in ZMod (2^p - 1) starting from (2^p + 1) / 3 (= 2/3 mod 2^p - 1) is 0. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → (2 ^ p - 1).Prime →
    Nat.iterate (fun x : ZMod (2 ^ p - 1) => x ^ 2 - 2) (p - 2)
      (((2 ^ p + 1) / 3 : ℕ) : ZMod (2 ^ p - 1)) = 0

/-- Gebre-Egziabher's sign theorem (2000; Jansen 2012, Leiden Ph.D. thesis):
    for every prime p >= 7 with p = 1 (mod 4) and 2^p - 1 prime, the Lehmer symbol for
    starting value 2/3 is (-1)^((p - 1)/2) = +1, so the penultimate (p - 3)-th iterate
    does not equal -2^((p + 1)/2) modulo 2^p - 1. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 1 → (2 ^ p - 1).Prime →
    Nat.iterate (fun x : ZMod (2 ^ p - 1) => x ^ 2 - 2) (p - 3)
      (((2 ^ p + 1) / 3 : ℕ) : ZMod (2 ^ p - 1)) ≠
    -((2 : ZMod (2 ^ p - 1)) ^ ((p + 1) / 2))

/-- Open step: for every m >= 1 with p = f (3 * m + 2) prime and not eliminated by the
    cubic Mersenne divisor 6 * p + 1, the penultimate (p - 3)-th iterate from 2/3 does
    not equal +2^(9 * m^2 + 117 * m + 91) modulo 2^p - 1. -/
def H3 : Prop :=
  ∀ m p : ℕ, 1 ≤ m → p = f (3 * m + 2) → p.Prime →
    ¬ ((6 * p + 1).Prime ∧ ∃ x : ZMod (6 * p + 1), x ^ 3 = 2) →
    Nat.iterate (fun x : ZMod (2 ^ p - 1) => x ^ 2 - 2) (p - 3)
      (((2 ^ p + 1) / 3 : ℕ) : ZMod (2 ^ p - 1)) ≠
    (2 : ZMod (2 ^ p - 1)) ^ (9 * m ^ 2 + 117 * m + 91)

lemma f_param (m : ℕ) : f (3 * m + 2) = 18 * m ^ 2 + 234 * m + 181 := by
  unfold f
  ring

lemma index_mod_three {n : ℕ} (hp : (f n).Prime) : ∃ m : ℕ, n = 3 * m + 2 := by
  have hmod : n % 3 = 2 := by
    by_contra hne
    have hcases : n % 3 = 0 ∨ n % 3 = 1 := by omega
    have hd : 3 ∣ f n := by
      unfold f
      rcases hcases with h | h
      · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
        rw [hk]
        ring_nf
        omega
      · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
        rw [hk]
        ring_nf
        omega
    have he := hp.eq_one_or_self_of_dvd 3 hd
    unfold f at he
    omega
  exact ⟨n / 3, by omega⟩

lemma f_mod_36 (m : ℕ) : f (3 * m + 2) % 36 = 1 := by
  rw [f_param]
  obtain ⟨t, ht⟩ : ∃ t, m * (m + 13) = 2 * t := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 13), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 7), by ring⟩
  have hrew : 18 * m ^ 2 + 234 * m + 181 = 18 * (m * (m + 13)) + 181 := by ring
  rw [hrew, ht]
  omega

lemma not_prime_mersenne_181 : ¬ (2 ^ 181 - 1).Prime := by
  intro hM
  have h15 : 2 ^ 15 ≡ 32768 [MOD 43441] := by norm_num [Nat.ModEq]
  have h30 : 2 ^ 30 ≡ 10627 [MOD 43441] := by
    calc 2 ^ 30 = (2 ^ 15) ^ 2 := by ring
      _ ≡ 32768 ^ 2 [MOD 43441] := h15.pow 2
      _ ≡ 10627 [MOD 43441] := by norm_num [Nat.ModEq]
  have h60 : 2 ^ 60 ≡ 29970 [MOD 43441] := by
    calc 2 ^ 60 = (2 ^ 30) ^ 2 := by ring
      _ ≡ 10627 ^ 2 [MOD 43441] := h30.pow 2
      _ ≡ 29970 [MOD 43441] := by norm_num [Nat.ModEq]
  have h120 : 2 ^ 120 ≡ 14784 [MOD 43441] := by
    calc 2 ^ 120 = (2 ^ 60) ^ 2 := by ring
      _ ≡ 29970 ^ 2 [MOD 43441] := h60.pow 2
      _ ≡ 14784 [MOD 43441] := by norm_num [Nat.ModEq]
  have h180 : 2 ^ 180 ≡ 21721 [MOD 43441] := by
    calc 2 ^ 180 = 2 ^ 120 * 2 ^ 60 := by ring
      _ ≡ 14784 * 29970 [MOD 43441] := h120.mul h60
      _ ≡ 21721 [MOD 43441] := by norm_num [Nat.ModEq]
  have h181 : 2 ^ 181 ≡ 1 [MOD 43441] := by
    calc 2 ^ 181 = 2 * 2 ^ 180 := by ring
      _ ≡ 2 * 21721 [MOD 43441] := h180.mul_left 2
      _ ≡ 1 [MOD 43441] := by norm_num [Nat.ModEq]
  have hdvd : 43441 ∣ 2 ^ 181 - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one, sub_eq_zero]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h181
  have hlt : 43441 < 2 ^ 181 - 1 := by
    have h16 : 2 ^ 16 ≤ 2 ^ 181 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have h16v : 2 ^ 16 = 65536 := by norm_num
    omega
  rcases hM.eq_one_or_self_of_dvd 43441 hdvd with h | h <;> omega

lemma two_pow_gt_six_mul {p : ℕ} (h7 : 7 ≤ p) : 6 * p + 2 < 2 ^ p := by
  induction p, h7 using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    rw [pow_succ]
    omega

lemma cubic_mersenne {p : ℕ} (h4 : p % 4 = 1) (h7 : 7 ≤ p)
    (hq : (6 * p + 1).Prime) (hx : ∃ x : ZMod (6 * p + 1), x ^ 3 = 2) :
    ¬ (2 ^ p - 1).Prime := by
  intro hM
  let q := 6 * p + 1
  change q.Prime at hq
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := hx
  change x ^ 3 = (2 : ZMod q) at hx
  have hq2 : 2 < q := by dsimp [q]; omega
  have h20 : (2 : ZMod q) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide) hq2) ((ZMod.natCast_eq_zero_iff 2 q).mp h)
  have hq8 : q % 8 = 7 := by dsimp [q]; omega
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_two_iff (show q ≠ 2 by omega)).2 (Or.inr hq8)
  have hy2 : y ^ 2 = 2 := by rw [pow_two]; exact hy.symm
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx; exact h20 hx.symm
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy2; exact h20 hy2.symm
  have h3p : (2 : ZMod q) ^ (3 * p) = 1 := by
    rw [← hy2, ← pow_mul, show 2 * (3 * p) = q - 1 by dsimp [q]; omega]
    exact ZMod.pow_card_sub_one_eq_one hy0
  have h2p : (2 : ZMod q) ^ (2 * p) = 1 := by
    rw [← hx, ← pow_mul, show 3 * (2 * p) = q - 1 by dsimp [q]; omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hp1 : (2 : ZMod q) ^ p = 1 := by
    rwa [show 3 * p = 2 * p + p by omega, pow_add, h2p, one_mul] at h3p
  have hdvd : q ∣ 2 ^ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, hp1, Nat.cast_one, sub_self]
  rcases hM.eq_one_or_self_of_dvd q hdvd with h | h
  · dsimp [q] at h; omega
  · have hlt := two_pow_gt_six_mul h7
    dsimp [q] at h
    omega

lemma sqrt_two_sq {p : ℕ} (hodd : p % 2 = 1) :
    ((2 : ZMod (2 ^ p - 1)) ^ ((p + 1) / 2)) ^ 2 = 2 := by
  have h2p : (2 : ZMod (2 ^ p - 1)) ^ p = 1 := by
    have h0 : ((2 ^ p - 1 : ℕ) : ZMod (2 ^ p - 1)) = 0 := ZMod.natCast_self (2 ^ p - 1)
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      sub_eq_zero] at h0
    exact h0
  rw [← pow_mul, show (p + 1) / 2 * 2 = p + 1 by omega, pow_succ, h2p, one_mul]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a217499.main := by
  intro h1 h2 h3 n hp
  obtain ⟨m, rfl⟩ := index_mod_three hp
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [show f (3 * 0 + 2) = 181 by rw [f_param]; norm_num]
    exact not_prime_mersenne_181
  · have h36 := f_mod_36 m
    have hhalf_f : (f (3 * m + 2) + 1) / 2 = 9 * m ^ 2 + 117 * m + 91 := by
      rw [f_param]
      omega
    have h7_f : 7 ≤ f (3 * m + 2) := by rw [f_param]; omega
    generalize hmp : f (3 * m + 2) = p at hp h36 hhalf_f h7_f ⊢
    have h4 : p % 4 = 1 := by omega
    by_cases hq : (6 * p + 1).Prime ∧ ∃ x : ZMod (6 * p + 1), x ^ 3 = 2
    · exact cubic_mersenne h4 h7_f hq.1 hq.2
    · intro hM
      have : Fact (2 ^ p - 1).Prime := ⟨hM⟩
      have hiter0 := h1 p hp h7_f hM
      have hstep : p - 2 = (p - 3) + 1 := by omega
      rw [hstep, Function.iterate_succ_apply', sub_eq_zero] at hiter0
      have hsq :
          (Nat.iterate (fun x : ZMod (2 ^ p - 1) => x ^ 2 - 2) (p - 3)
            (((2 ^ p + 1) / 3 : ℕ) : ZMod (2 ^ p - 1))) ^ 2 =
          ((2 : ZMod (2 ^ p - 1)) ^ ((p + 1) / 2)) ^ 2 :=
        hiter0.trans (sqrt_two_sq (by omega)).symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · rw [hhalf_f] at hpos
        exact h3 m p hm1 hmp.symm hp hq hpos
      · exact h2 p hp h7_f h4 hM hneg

end OMA.R_oeis_a217499_R1
