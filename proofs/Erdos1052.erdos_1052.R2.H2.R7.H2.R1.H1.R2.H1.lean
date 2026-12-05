import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R7.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R7.H2.R1.H1.R2
-- Erdos1052.erdos_1052.R2.H2.R7.H2.R1.H1.R2. Credit: @palvimaki.
-- H1 := ∀ (a h : ℕ) (S : Finset ℕ), 18 ≤ a → a % 4 = 2 → 4 ≤ h →
--        let b := 2 ^ a * (19 ^ 2 * 181 ^ h)
--        let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
--        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
--        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
--        5 ∈ S ∧ 3 ∈ S ∧ ∀ p ∈ S, p ≠ 5 → p ≠ 3 → Nat.Coprime (1 + p) 15
--
-- Idea. Write a = 4 * k + 2. Then 2 ^ a = 4 * 16 ^ k. So 2 ^ a is 4 modulo 5 and 1 modulo 3.
-- 1. The set b.primeFactors is {2, 19, 181}. Thus
--    u = (1 + 2 ^ a) * ((1 + 19 ^ 2) * (1 + 181 ^ h)).
--    So u is 0 modulo 5 and 2 modulo 3. And 2 * b is 3 modulo 5 and 2 modulo 3.
-- 2. From the equation, 5 and 3 divide the product of the elements of S. Each element of S is
--    prime, thus 5 and 3 are in S.
-- 3. The 5-adic valuations. The valuation of u is at least 1. The valuation of 2 * b is 0.
--    The valuation of the product of the elements of S is 1. So the product of (1 + p) has
--    valuation 0. Then 5 does not divide 1 + p for each p in S.
-- 4. The 3-adic valuations. The valuations of u and of 2 * b are 0. The valuation of the
--    product of the elements of S is 1. The term p = 5 gives the one, because 1 + 5 = 6. So
--    3 does not divide 1 + p for each other p in S.

namespace OMA.Erdos1052ForcedPrimes

-- 2 ^ (4 * k + 2) = 4 * 16 ^ k.
private theorem powTwo (k : ℕ) : 2 ^ (4 * k + 2) = 4 * 16 ^ k := by
  rw [pow_add, pow_mul]
  norm_num
  ring

-- The remainder of a product, from the remainders of the two factors.
private theorem prodRem (x y m r s : ℕ) (hx : x % m = r) (hy : y % m = s) :
    x * y % m = r * s % m := by
  rw [Nat.mul_mod, hx, hy]

-- A power of a number with remainder 1 has remainder 1.
private theorem onePowRem (x n m : ℕ) (hm : 2 ≤ m) (hx : x % m = 1) : x ^ n % m = 1 := by
  rw [Nat.pow_mod, hx, one_pow, Nat.mod_eq_of_lt (by omega : 1 < m)]

-- 1 + n is not 0.
private theorem succNeZero (n : ℕ) : 1 + n ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left Nat.zero_lt_one n)

-- If 0 < x and x + y = 1, then y = 0.
private theorem addEqOne {x y : ℕ} (hx : 0 < x) (h : x + y = 1) : y = 0 := by omega

-- A prime that does not divide m does not divide a power of m.
private theorem notDvdPow {p m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (e : ℕ) : ¬ p ∣ m ^ e :=
  fun hd => hm (Nat.Prime.dvd_of_dvd_pow hp hd)

-- Two different primes: the first does not divide the second.
private theorem primeNeNotDvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : q ≠ p) : ¬ p ∣ q := by
  intro hd
  have hc : q.Coprime p := (Nat.coprime_primes hq hp).mpr h
  exact (Nat.Prime.dvd_iff_not_coprime hp).mp hd (Nat.Coprime.symm hc)

-- A prime that divides 15 is 3 or 5.
private theorem primeDvd15 {d : ℕ} (hd : d.Prime) (h : d ∣ 15) : d = 3 ∨ d = 5 := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h' : d ∣ 3 * 5 := h
  rcases (Nat.Prime.dvd_mul hd).mp h' with h3d | h5d
  · refine Or.inl ?_
    by_contra hne
    exact (Nat.Prime.dvd_iff_not_coprime hd).mp h3d ((Nat.coprime_primes hd h3).mpr hne)
  · refine Or.inr ?_
    by_contra hne
    exact (Nat.Prime.dvd_iff_not_coprime hd).mp h5d ((Nat.coprime_primes hd h5).mpr hne)

-- The valuation of a product x * y at a prime p that does not divide x.
private theorem facMulL {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) {p : ℕ} (h : ¬ p ∣ x) :
    (x * y).factorization p = y.factorization p := by
  rw [Nat.factorization_mul hx hy, Finsupp.add_apply,
    (Nat.factorization_eq_zero_iff x p).mpr (Or.inr (Or.inl h)), Nat.zero_add]

-- The valuation of a product x * y at a prime p that does not divide y.
private theorem facMulR {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) {p : ℕ} (h : ¬ p ∣ y) :
    (x * y).factorization p = x.factorization p := by
  rw [Nat.factorization_mul hx hy, Finsupp.add_apply,
    (Nat.factorization_eq_zero_iff y p).mpr (Or.inr (Or.inl h)), Nat.add_zero]

-- The valuation of a power of a prime.
private theorem facPow {p e : ℕ} (hp : p.Prime) : (p ^ e).factorization p = e := by
  rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]

end OMA.Erdos1052ForcedPrimes

open OMA.Erdos1052ForcedPrimes in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2.H1 := by
  intro a h S ha hamod hh b u hS heq
  obtain ⟨k, hk⟩ : ∃ k, a = 4 * k + 2 := ⟨a / 4, by rw [← hamod, Nat.div_add_mod]⟩
  have h2a : 2 ^ a = 4 * 16 ^ k := by rw [hk, powTwo]
  have hb : b = 2 ^ a * (19 ^ 2 * 181 ^ h) := rfl
  have hb0 : b ≠ 0 := by
    rw [hb, h2a]
    positivity
  have h19 : Nat.Prime 19 := by norm_num
  have h181 : Nat.Prime 181 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have hr5 : 2 ^ a % 5 = 4 := by
    rw [h2a, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hr3 : 2 ^ a % 3 = 1 := by
    rw [h2a, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hpS : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  -- The remainders of b and of 2 * b.
  have hm5 : (19 ^ 2 * 181 ^ h) % 5 = 1 :=
    prodRem (19 ^ 2) (181 ^ h) 5 1 1 (by norm_num) (onePowRem 181 h 5 (by decide) (by norm_num))
  have hm3 : (19 ^ 2 * 181 ^ h) % 3 = 1 :=
    prodRem (19 ^ 2) (181 ^ h) 3 1 1 (onePowRem 19 2 3 (by decide) (by norm_num))
      (onePowRem 181 h 3 (by decide) (by norm_num))
  have hb5 : b % 5 = 4 := by
    rw [hb, prodRem (2 ^ a) (19 ^ 2 * 181 ^ h) 5 4 1 hr5 hm5]
  have hb3 : b % 3 = 1 := by
    rw [hb, prodRem (2 ^ a) (19 ^ 2 * 181 ^ h) 3 1 1 hr3 hm3]
  have h2b5 : 2 * b % 5 = 3 := by
    rw [prodRem 2 b 5 2 4 (by norm_num) hb5]
  have h2b3 : 2 * b % 3 = 2 := by
    rw [prodRem 2 b 3 2 1 (by norm_num) hb3]
  have hnb5 : ¬ 5 ∣ 2 * b := by
    intro hd
    rw [Nat.mod_eq_zero_of_dvd hd] at h2b5
    norm_num at h2b5
  have hnb3 : ¬ 3 ∣ 2 * b := by
    intro hd
    rw [Nat.mod_eq_zero_of_dvd hd] at h2b3
    norm_num at h2b3
  -- The prime factors of b, and the valuations of b.
  have hm0 : 19 ^ 2 * 181 ^ h ≠ 0 := by positivity
  have hA0 : 2 ^ a ≠ 0 := by positivity
  have h19p : 19 ^ 2 ≠ 0 := by positivity
  have h181p : 181 ^ h ≠ 0 := by positivity
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0] at ha
    exact absurd ha (by decide)
  have hh0 : h ≠ 0 := by
    intro h0
    rw [h0] at hh
    exact absurd hh (by decide)
  have hpf : b.primeFactors = ({2, 19, 181} : Finset ℕ) := by
    rw [hb, Nat.primeFactors_mul hA0 hm0, Nat.primeFactors_prime_pow ha0 Nat.prime_two,
      Nat.primeFactors_mul h19p h181p, Nat.primeFactors_prime_pow (by positivity) h19,
      Nat.primeFactors_prime_pow hh0 h181]
    decide
  have hn2 : ¬ 2 ∣ 19 ^ 2 * 181 ^ h :=
    Nat.Prime.not_dvd_mul Nat.prime_two (notDvdPow Nat.prime_two (m := 19) (by decide) 2)
      (notDvdPow Nat.prime_two (m := 181) (by decide) h)
  have hn19a : ¬ 19 ∣ 2 ^ a := fun hd => absurd (Nat.Prime.dvd_of_dvd_pow h19 hd) (by decide)
  have hn181a : ¬ 181 ∣ 2 ^ a := fun hd =>
    absurd (Nat.Prime.dvd_of_dvd_pow h181 hd) (by decide)
  have hf2 : b.factorization 2 = a := by
    rw [hb, facMulR hA0 hm0 hn2, facPow Nat.prime_two]
  have hf19 : b.factorization 19 = 2 := by
    rw [hb, facMulL hA0 hm0 hn19a, facMulR h19p h181p (notDvdPow h19 (m := 181) (by decide) h),
      facPow h19]
  have hf181 : b.factorization 181 = h := by
    rw [hb, facMulL hA0 hm0 hn181a, facMulL h19p h181p (notDvdPow h181 (m := 19) (by decide) 2),
      facPow h181]
  -- The form of u, and its remainders.
  have hu : u = ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q) := rfl
  have hu' : u = (1 + 2 ^ b.factorization 2) *
      ((1 + 19 ^ b.factorization 19) * (1 + 181 ^ b.factorization 181)) := by
    rw [hu, hpf, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  have e1 : (1 + 2 ^ a) % 5 = 0 := by
    rw [Nat.add_mod, hr5]
  have e2 : (1 + 19 ^ 2) % 5 = 2 := by
    rw [Nat.add_mod, Nat.pow_mod]
  have e3 : (1 + 181 ^ h) % 5 = 2 := by
    rw [Nat.add_mod, onePowRem 181 h 5 (by decide) (by norm_num)]
  have e4 : (1 + 2 ^ a) % 3 = 2 := by
    rw [Nat.add_mod, hr3]
  have e5 : (1 + 19 ^ 2) % 3 = 2 := by
    rw [Nat.add_mod, Nat.pow_mod]
  have e6 : (1 + 181 ^ h) % 3 = 2 := by
    rw [Nat.add_mod, onePowRem 181 h 3 (by decide) (by norm_num)]
  have hu5 : u % 5 = 0 := by
    rw [hu', hf2, hf19, hf181, prodRem _ _ _ _ _ e1 (prodRem _ _ _ _ _ e2 e3)]
  have hu3 : u % 3 = 2 := by
    rw [hu', hf2, hf19, hf181, prodRem _ _ _ _ _ e4 (prodRem _ _ _ _ _ e5 e6)]
  have h5u : 5 ∣ u := Nat.dvd_of_mod_eq_zero hu5
  have hn3u : ¬ 3 ∣ u := by
    intro hd
    rw [Nat.mod_eq_zero_of_dvd hd] at hu3
    norm_num at hu3
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0] at hu3
    norm_num at hu3
  -- The two products on S are not 0.
  have hP0 : (∏ x ∈ S, (1 + x)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => succNeZero x
  have hQ0 : (∏ x ∈ S, x) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx => (hpS x hx).ne_zero
  -- Step 2: 5 is in S.
  have h5S : 5 ∈ S := by
    have hd : 5 ∣ u * ∏ x ∈ S, (1 + x) := dvd_mul_of_dvd_left h5u _
    rw [heq] at hd
    rcases (Nat.Prime.dvd_mul h5).mp hd with h5b | h5Q
    · exact absurd h5b hnb5
    · rw [← Nat.primeFactors_prod hpS]
      exact Nat.Prime.mem_primeFactors h5 h5Q hQ0
  -- Step 2: 3 is in S.
  have h3P : 3 ∣ ∏ x ∈ S, (1 + x) :=
    (show (3 : ℕ) ∣ 1 + 5 by norm_num).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) h5S)
  have h3S : 3 ∈ S := by
    have hd : 3 ∣ u * ∏ x ∈ S, (1 + x) := dvd_mul_of_dvd_right h3P _
    rw [heq] at hd
    rcases (Nat.Prime.dvd_mul h3).mp hd with h3b | h3Q
    · exact absurd h3b hnb3
    · rw [← Nat.primeFactors_prod hpS]
      exact Nat.Prime.mem_primeFactors h3 h3Q hQ0
  -- The equation of the valuations, for each prime.
  have hb2 : 2 * b ≠ 0 := by
    intro h0
    rcases Nat.mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 (by decide)
    · exact hb0 h1
  have e0 : ∀ r : ℕ, u.factorization r + (∏ x ∈ S, (1 + x)).factorization r
      = (2 * b).factorization r + (∏ x ∈ S, x).factorization r := by
    intro r
    have h1 := DFunLike.congr_fun (congrArg Nat.factorization heq) r
    rw [Nat.factorization_mul hu0 hP0, Nat.factorization_mul hb2 hQ0, Finsupp.add_apply,
      Finsupp.add_apply] at h1
    exact h1
  have he5 : 0 < u.factorization 5 := Nat.Prime.factorization_pos_of_dvd h5 hu0 h5u
  have he3 : u.factorization 3 = 0 := (Nat.factorization_eq_zero_iff u 3).mpr (Or.inr (Or.inl hn3u))
  have hg5 : (2 * b).factorization 5 = 0 :=
    (Nat.factorization_eq_zero_iff (2 * b) 5).mpr (Or.inr (Or.inl hnb5))
  have hg3 : (2 * b).factorization 3 = 0 :=
    (Nat.factorization_eq_zero_iff (2 * b) 3).mpr (Or.inr (Or.inl hnb3))
  -- The valuation of the product of the elements of S at a prime of S is 1.
  have hq : ∀ r ∈ S, (∏ x ∈ S, x).factorization r = 1 := by
    intro r hr
    have hrP : r.Prime := hpS r hr
    have hrest0 : (∏ x ∈ S.erase r, x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx => (hpS x (Finset.mem_of_mem_erase hx)).ne_zero
    have hz : (∏ x ∈ S.erase r, x).factorization r = 0 := by
      rw [Nat.factorization_prod_apply fun x hx => (hpS x (Finset.mem_of_mem_erase hx)).ne_zero]
      refine Finset.sum_eq_zero fun x hx => (Nat.factorization_eq_zero_iff x r).mpr
        (Or.inr (Or.inl (primeNeNotDvd hrP (hpS x (Finset.mem_of_mem_erase hx))
          (Finset.mem_erase.mp hx).1)))
    rw [← Finset.mul_prod_erase S (fun x => x) hr, Nat.factorization_mul hrP.ne_zero hrest0,
      Finsupp.add_apply, Nat.Prime.factorization_self hrP, hz, Nat.add_zero]
  have hq5 : (∏ x ∈ S, x).factorization 5 = 1 := hq 5 h5S
  have hq3 : (∏ x ∈ S, x).factorization 3 = 1 := hq 3 h3S
  -- Step 3: the 5-adic valuation of the product of (1 + p) is 0.
  have hf5 : (∏ x ∈ S, (1 + x)).factorization 5 = 0 := by
    have hval := e0 5
    rw [hg5, hq5] at hval
    exact addEqOne he5 hval
  have hs5 : ∑ x ∈ S, (1 + x).factorization 5 = 0 := by
    rw [← Nat.factorization_prod_apply (fun x _ => succNeZero x)]
    exact hf5
  -- Step 4: the 3-adic valuation of the product of (1 + p) is 1, and the term p = 5 gives it.
  have hf3 : (∏ x ∈ S, (1 + x)).factorization 3 = 1 := by
    have hval := e0 3
    rw [he3, hg3, hq3, Nat.zero_add, Nat.zero_add] at hval
    exact hval
  have h6 : (1 + 5).factorization 3 = 1 := by
    have h66 : (1 + 5 : ℕ) = 2 * 3 := by decide
    rw [h66, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      (Nat.factorization_eq_zero_iff 2 3).mpr (Or.inr (Or.inl (by decide))),
      Nat.Prime.factorization_self h3, Nat.zero_add]
  have h15 : (1 + 5 : ℕ) ≠ 0 := by decide
  have hPe0 : (∏ x ∈ S.erase 5, (1 + x)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ => succNeZero x
  have hre : (∏ x ∈ S.erase 5, (1 + x)).factorization 3 = 0 := by
    have hval : (∏ x ∈ S, (1 + x)).factorization 3
        = (1 + 5).factorization 3 + (∏ x ∈ S.erase 5, (1 + x)).factorization 3 := by
      rw [← Finset.mul_prod_erase S (fun x => 1 + x) h5S, Nat.factorization_mul h15 hPe0,
        Finsupp.add_apply]
    rw [h6, hf3] at hval
    have h1 : 1 + 0 = 1 + (∏ x ∈ S.erase 5, (1 + x)).factorization 3 := by
      rw [Nat.add_zero]
      exact hval
    exact (Nat.add_left_cancel h1).symm
  have hs3' : ∑ x ∈ S.erase 5, (1 + x).factorization 3 = 0 := by
    rw [← Nat.factorization_prod_apply (fun x _ => succNeZero x)]
    exact hre
  -- The conclusion.
  refine ⟨h5S, h3S, fun p hp h5p h3p => ?_⟩
  have hn5 : ¬ 5 ∣ 1 + p := by
    have hle : (1 + p).factorization 5 ≤ ∑ x ∈ S, (1 + x).factorization 5 :=
      Finset.single_le_sum (f := fun x => (1 + x).factorization 5) (fun _ _ => Nat.zero_le _) hp
    rw [hs5] at hle
    rcases (Nat.factorization_eq_zero_iff (1 + p) 5).mp (Nat.le_zero.mp hle) with h | h | h
    · exact absurd h5 h
    · exact h
    · exact absurd h (succNeZero p)
  have hn3 : ¬ 3 ∣ 1 + p := by
    have hle : (1 + p).factorization 3 ≤ ∑ x ∈ S.erase 5, (1 + x).factorization 3 :=
      Finset.single_le_sum (f := fun x => (1 + x).factorization 3) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨h5p, hp⟩)
    rw [hs3'] at hle
    rcases (Nat.factorization_eq_zero_iff (1 + p) 3).mp (Nat.le_zero.mp hle) with h | h | h
    · exact absurd h3 h
    · exact h
    · exact absurd h (succNeZero p)
  exact Nat.coprime_of_dvd fun d hd hdv h15 => by
    rcases primeDvd15 hd h15 with rfl | rfl
    · exact hn3 hdv
    · exact hn5 hdv
