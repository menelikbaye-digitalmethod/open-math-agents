import OMAStatements.S_oeis_a217494

-- Reduction oeis-a217494.R2 of A217494: Primes of the form 2*n^2 + 34*n + 15.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A217494 via quintic Mersenne divisors and the 2/3 Lucas-Lehmer test

Every prime p = f(n) = 2*n^2 + 34*n + 15 satisfies n = 3*m + 2 with m >= 3, giving
p = 18*m^2 + 126*m + 91 = 19 (mod 36). Consequently, 2*p + 1 and 8*p + 1 are always
divisible by 3 (so the classical Euler 2*p + 1 argument used in R1 is vacuous here),
while 4*p + 1 = 5 (mod 8) and 6*p + 1 = 3 (mod 8) have Legendre symbol (2/q) = -1
and can never divide 2^p - 1.

The first viable linear prime divisor family is q = 10*p + 1 = 7 (mod 8). We prove
directly that whenever q = 10*p + 1 is prime and 2 is a fifth power modulo q, q
properly divides 2^p - 1 (eliminating e.g. m = 4 with p = 883, q = 8831, and m = 34
with p = 25183, q = 251831).

For all remaining primes p = f(3*m + 2), we reduce the conjecture using the
alternative-seed Lucas-Lehmer recurrence x -> x^2 - 2 starting at
u_0 = (2^p + 1) / 3 (= 2/3 mod 2^p - 1):
* H1 (known theorem, Bosma 1993, Math. Comp. 61, pp. 97-109): universality of
  starting value 2/3 in the Lucas-Lehmer test (u_{p-2} = 0 whenever 2^p - 1 is prime).
* H2 (known theorem, S. Y. Gebre-Egziabher 2000, UC Berkeley Ph.D. thesis; see also
  B. Jansen 2012, Mersenne primes and class field theory, Leiden Ph.D. thesis):
  for p = 3 (mod 4), the Lehmer symbol for starting value 2/3 is (-1)^((p-1)/2) = -1,
  ruling out the positive square root +2^((p+1)/2) at the penultimate step u_{p-3}.
* H3 (open): ruling out the negative square root -2^(9*m^2 + 63*m + 46) at step
  u_{p-3} for primes p = f(3*m + 2) (m >= 3) not eliminated by q = 10*p + 1.
-/

namespace OMA.R_oeis_a217494_R2

open OMA.S_oeis_a217494

/-- Universality of the starting value 2/3 in the Lucas-Lehmer test (Bosma 1993):
    for every prime p >= 7 with 2^p - 1 prime, the (p - 2)-th iterate of x -> x^2 - 2
    in ZMod (2^p - 1) starting from (2^p + 1) / 3 (= 2/3 mod 2^p - 1) is 0. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → (2 ^ p - 1).Prime →
    Nat.iterate (fun x : ZMod (2 ^ p - 1) => x ^ 2 - 2) (p - 2)
      (((2 ^ p + 1) / 3 : ℕ) : ZMod (2 ^ p - 1)) = 0

/-- Gebre-Egziabher's sign theorem (2000; Jansen 2012, Leiden Ph.D. thesis):
    for every prime p >= 7 with p = 3 (mod 4) and 2^p - 1 prime, the Lehmer symbol for
    starting value 2/3 is (-1)^((p - 1)/2) = -1, so the penultimate (p - 3)-th iterate
    does not equal +2^((p + 1)/2) modulo 2^p - 1. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 3 → (2 ^ p - 1).Prime →
    Nat.iterate (fun x : ZMod (2 ^ p - 1) => x ^ 2 - 2) (p - 3)
      (((2 ^ p + 1) / 3 : ℕ) : ZMod (2 ^ p - 1)) ≠
    (2 : ZMod (2 ^ p - 1)) ^ ((p + 1) / 2)

/-- Open step: for every m >= 3 with p = f (3 * m + 2) prime and not eliminated by the
    quintic Mersenne divisor 10 * p + 1, the penultimate (p - 3)-th iterate from 2/3 does
    not equal -2^(9 * m^2 + 63 * m + 46) modulo 2^p - 1. -/
def H3 : Prop :=
  ∀ m p : ℕ, 3 ≤ m → p = f (3 * m + 2) → p.Prime →
    ¬ ((10 * p + 1).Prime ∧ ∃ x : ZMod (10 * p + 1), x ^ 5 = 2) →
    Nat.iterate (fun x : ZMod (2 ^ p - 1) => x ^ 2 - 2) (p - 3)
      (((2 ^ p + 1) / 3 : ℕ) : ZMod (2 ^ p - 1)) ≠
    -((2 : ZMod (2 ^ p - 1)) ^ (9 * m ^ 2 + 63 * m + 46))

lemma f_param (m : ℕ) : f (3 * m + 2) = 18 * m ^ 2 + 126 * m + 91 := by
  unfold f
  ring

lemma index_mod_three {n : ℕ} (hp : (f n).Prime) : ∃ m : ℕ, n = 3 * m + 2 ∧ 3 ≤ m := by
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
  refine ⟨n / 3, by omega, ?_⟩
  by_contra hm
  have hm' : n / 3 < 3 := by omega
  have hn : n = 3 * (n / 3) + 2 := by omega
  rw [hn, f_param] at hp
  generalize n / 3 = m at hm' hp
  interval_cases m <;> norm_num at hp

lemma f_mod_36 (m : ℕ) : f (3 * m + 2) % 36 = 19 := by
  rw [f_param]
  obtain ⟨t, ht⟩ : ∃ t, m * (m + 7) = 2 * t := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 7), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 4), by ring⟩
  have hrew : 18 * m ^ 2 + 126 * m + 91 = 18 * (m * (m + 7)) + 91 := by ring
  rw [hrew, ht]
  omega

lemma two_pow_gt_ten_mul {p : ℕ} (h7 : 7 ≤ p) : 10 * p + 2 < 2 ^ p := by
  induction p, h7 using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    rw [pow_succ]
    omega

lemma quintic_mersenne {p : ℕ} (h4 : p % 4 = 3) (h7 : 7 ≤ p)
    (hq : (10 * p + 1).Prime) (hx : ∃ x : ZMod (10 * p + 1), x ^ 5 = 2) :
    ¬ (2 ^ p - 1).Prime := by
  intro hM
  let q := 10 * p + 1
  change q.Prime at hq
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := hx
  change x ^ 5 = (2 : ZMod q) at hx
  have hq2 : 2 < q := by dsimp [q]; omega
  have h20 : (2 : ZMod q) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide) hq2) ((ZMod.natCast_eq_zero_iff 2 q).mp h)
  have hq8 : q % 8 = 7 := by dsimp [q]; omega
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_two_iff (show q ≠ 2 by omega)).2 (Or.inr hq8)
  have hy2 : y ^ 2 = 2 := by rw [pow_two]; exact hy.symm
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx; exact h20 hx.symm
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy2; exact h20 hy2.symm
  have h5p : (2 : ZMod q) ^ (5 * p) = 1 := by
    rw [← hy2, ← pow_mul, show 2 * (5 * p) = q - 1 by dsimp [q]; omega]
    exact ZMod.pow_card_sub_one_eq_one hy0
  have h2p : (2 : ZMod q) ^ (2 * p) = 1 := by
    rw [← hx, ← pow_mul, show 5 * (2 * p) = q - 1 by dsimp [q]; omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hp1 : (2 : ZMod q) ^ p = 1 := by
    rwa [show 5 * p = 2 * p + 2 * p + p by omega, pow_add, pow_add, h2p, one_mul, one_mul] at h5p
  have hdvd : q ∣ 2 ^ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, hp1, Nat.cast_one, sub_self]
  rcases hM.eq_one_or_self_of_dvd q hdvd with h | h
  · dsimp [q] at h; omega
  · have hlt := two_pow_gt_ten_mul h7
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

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a217494.main := by
  intro h1 h2 h3 n hp
  obtain ⟨m, rfl, hm3⟩ := index_mod_three hp
  have h36 := f_mod_36 m
  have hhalf_f : (f (3 * m + 2) + 1) / 2 = 9 * m ^ 2 + 63 * m + 46 := by
    rw [f_param]
    omega
  have h7_f : 7 ≤ f (3 * m + 2) := by rw [f_param]; omega
  generalize hmp : f (3 * m + 2) = p at hp h36 hhalf_f h7_f ⊢
  have h4 : p % 4 = 3 := by omega
  by_cases hq : (10 * p + 1).Prime ∧ ∃ x : ZMod (10 * p + 1), x ^ 5 = 2
  · exact quintic_mersenne h4 h7_f hq.1 hq.2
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
    · exact h2 p hp h7_f h4 hM hpos
    · rw [hhalf_f] at hneg
      exact h3 m p hm3 hmp.symm hp hq hneg

end OMA.R_oeis_a217494_R2
