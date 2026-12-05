import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R1.H1.R1.H1
-- Credit: @7fff-zip
/-!
A sieve on both exponents.  Write a for the exponent of 2 and e for the exponent of 17, so that
a = 4u with u odd and v2(e) is 9 or 10.  One of 5, 11, 23, 47 divides n and its successor is
divisible by 3, so it is the only simple prime p with 3 | p + 1.

If an odd prime d divides a, then 2^(4d) + 1 divides 2^a + 1, so every prime q other than 17 of
2^(4d) + 1 is a simple prime of n; so is every odd prime other than 17 of q + 1, and so on down
the chain.  The chain is impossible as soon as it reaches a prime that is 2 mod 3 and is not one
of 5, 11, 23, 47, or a prime p with c^2 | p + 1 for an odd prime c other than 17.  This excludes
the 47 primes d listed in both hypotheses.  In the same way, if an odd prime d divides e and
v2(e) = t, then 1 + 17^(2^t d) divides 1 + 17^e; this excludes 12 primes d for t = 9 and
13 primes d for t = 10.  Every prime used is certified: by norm_num below 3000000, by a
Lucas certificate above (prime_of_cert, the checker of the sibling reduction
...R1.H3.R2.H1.R1.H2.R1, restated here because it is private there).

H1 is the case v2(e) = 9 and H2 the case v2(e) = 10, each with its exclusions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    padicValNat 2 n % 8 = 4 →
    (∃ p ∈ ({5, 11, 23, 47} : Finset ℕ), p ∣ n) →
    n.factorization 17 % 1024 = 512 →
    ¬ 3 ∣ n.factorization 17 → ¬ 5 ∣ n.factorization 17 →
    (∀ d ∈ ({3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 47, 53, 59, 61, 67, 71, 79, 97, 103, 107, 109, 113, 137,
      139, 151, 157, 163, 167, 181, 197, 211, 223, 227, 233, 241, 269, 271, 277, 281, 293, 313,
      331, 337, 347, 349, 367, 373} : Finset ℕ),
      ¬ d ∣ padicValNat 2 n) →
    (∀ d ∈ ({11, 13, 29, 37, 43, 53, 59, 79, 83, 97, 103, 107} : Finset ℕ),
      ¬ d ∣ n.factorization 17) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    padicValNat 2 n % 8 = 4 →
    (∃ p ∈ ({5, 11, 23, 47} : Finset ℕ), p ∣ n) →
    n.factorization 17 % 2048 = 1024 →
    ¬ 3 ∣ n.factorization 17 → ¬ 5 ∣ n.factorization 17 →
    (∀ d ∈ ({3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 47, 53, 59, 61, 67, 71, 79, 97, 103, 107, 109, 113, 137,
      139, 151, 157, 163, 167, 181, 197, 211, 223, 227, 233, 241, 269, 271, 277, 281, 293, 313,
      331, 337, 347, 349, 367, 373} : Finset ℕ),
      ¬ d ∣ padicValNat 2 n) →
    (∀ d ∈ ({7, 13, 17, 23, 29, 37, 41, 43, 59, 73, 83, 101, 103} : Finset ℕ),
      ¬ d ∣ n.factorization 17) →
    padicValNat 2 n ≤ A

-- 2^k + 1 divides 2^m + 1 when m is an odd multiple of k.
theorem two_lift {m k : ℕ} (h : m % (2 * k) = k) : 2 ^ k + 1 ∣ 2 ^ m + 1 := by
  have hm : m = k * (2 * (m / (2 * k)) + 1) := by
    have := Nat.div_add_mod m (2 * k)
    rw [h] at this
    generalize m / (2 * k) = j at this ⊢
    rw [← this]; ring
  rw [hm, pow_mul]
  simpa using Odd.nat_add_dvd_pow_add_pow (2 ^ k) 1 (⟨m / (2 * k), rfl⟩ : Odd (2 * (m / (2 * k)) + 1))

-- 1 + 17^k divides 1 + 17^e when e is an odd multiple of k.
theorem seventeen_lift {e k : ℕ} (h : e % (2 * k) = k) : 1 + 17 ^ k ∣ 1 + 17 ^ e := by
  have he : e = k * (2 * (e / (2 * k)) + 1) := by
    have := Nat.div_add_mod e (2 * k)
    rw [h] at this
    generalize e / (2 * k) = j at this ⊢
    rw [← this]; ring
  rw [he, pow_mul, add_comm 1, add_comm 1]
  simpa using Odd.nat_add_dvd_pow_add_pow (17 ^ k) 1 (⟨e / (2 * k), rfl⟩ : Odd (2 * (e / (2 * k)) + 1))

-- The supplier of 3 is unique, so a simple prime p with 3 | p + 1 is one of 5, 11, 23, 47.
theorem three_supplier {P : Finset ℕ}
    (S3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({17} : Finset ℕ) → ∀ p ∈ P, ∀ p' ∈ P,
      c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) {p : ℕ} (hp : p ∈ P) (h3 : 3 ∣ p + 1)
    (hne : p ≠ 5 ∧ p ≠ 11 ∧ p ≠ 23 ∧ p ≠ 47) : False := by
  obtain ⟨s, hsP, hs⟩ := hs
  have h3s : 3 ∣ s + 1 := by rcases hs with rfl | rfl | rfl | rfl <;> norm_num
  have heq := S3 3 Nat.prime_three (by norm_num) (by simp) p hp s hsP h3 h3s
  subst heq
  obtain ⟨h5, h11, h23, h47⟩ := hne
  rcases hs with h | h | h | h
  · exact h5 h
  · exact h11 h
  · exact h23 h
  · exact h47 h

-- Lucas certificate checker, as in the reduction ...R1.H3.R2.H1.R1.H2.R1 (private there).
set_option maxRecDepth 12000 in
theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)


set_option maxRecDepth 20000 in
theorem prime_4037153 : Nat.Prime 4037153 := by
  refine prime_of_cert 4037153 3 [2, 2, 2, 2, 2, 7, 67, 269] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 67)
  · exact (by norm_num : Nat.Prime 269)
set_option maxRecDepth 20000 in
theorem prime_4205569 : Nat.Prime 4205569 := by
  refine prime_of_cert 4205569 29 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 37, 37] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 37)
  · exact (by norm_num : Nat.Prime 37)
set_option maxRecDepth 20000 in
theorem prime_4209809 : Nat.Prime 4209809 := by
  refine prime_of_cert 4209809 3 [2, 2, 2, 2, 107, 2459] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 107)
  · exact (by norm_num : Nat.Prime 2459)
set_option maxRecDepth 20000 in
theorem prime_4663297 : Nat.Prime 4663297 := by
  refine prime_of_cert 4663297 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 23] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 23)
set_option maxRecDepth 20000 in
theorem prime_5019649 : Nat.Prime 5019649 := by
  refine prime_of_cert 5019649 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 19, 43] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 43)
set_option maxRecDepth 20000 in
theorem prime_6035647 : Nat.Prime 6035647 := by
  refine prime_of_cert 6035647 3 [2, 3, 17, 47, 1259] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 47)
  · exact (by norm_num : Nat.Prime 1259)
set_option maxRecDepth 20000 in
theorem prime_7760897 : Nat.Prime 7760897 := by
  refine prime_of_cert 7760897 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 13, 53] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 53)
set_option maxRecDepth 20000 in
theorem prime_10039297 : Nat.Prime 10039297 := by
  refine prime_of_cert 10039297 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 19, 43] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 43)
set_option maxRecDepth 20000 in
theorem prime_15790321 : Nat.Prime 15790321 := by
  refine prime_of_cert 15790321 19 [2, 2, 2, 2, 3, 3, 5, 7, 13, 241] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 241)
set_option maxRecDepth 20000 in
theorem prime_24142589 : Nat.Prime 24142589 := by
  refine prime_of_cert 24142589 2 [2, 2, 6035647] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact prime_6035647
set_option maxRecDepth 20000 in
theorem prime_25507121 : Nat.Prime 25507121 := by
  refine prime_of_cert 25507121 3 [2, 2, 2, 2, 5, 19, 97, 173] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 97)
  · exact (by norm_num : Nat.Prime 173)
set_option maxRecDepth 20000 in
theorem prime_26269697 : Nat.Prime 26269697 := by
  refine prime_of_cert 26269697 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 101, 127] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 101)
  · exact (by norm_num : Nat.Prime 127)
set_option maxRecDepth 20000 in
theorem prime_38226289 : Nat.Prime 38226289 := by
  refine prime_of_cert 38226289 7 [2, 2, 2, 2, 3, 137, 5813] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 137)
  · exact (by norm_num : Nat.Prime 5813)
set_option maxRecDepth 20000 in
theorem prime_46196737 : Nat.Prime 46196737 := by
  refine prime_of_cert 46196737 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 73, 103] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 73)
  · exact (by norm_num : Nat.Prime 103)
set_option maxRecDepth 20000 in
theorem prime_71393281 : Nat.Prime 71393281 := by
  refine prime_of_cert 71393281 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 83] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 83)
set_option maxRecDepth 20000 in
theorem prime_91185761 : Nat.Prime 91185761 := by
  refine prime_of_cert 91185761 17 [2, 2, 2, 2, 2, 5, 37, 73, 211] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 37)
  · exact (by norm_num : Nat.Prime 73)
  · exact (by norm_num : Nat.Prime 211)
set_option maxRecDepth 20000 in
theorem prime_168864769 : Nat.Prime 168864769 := by
  refine prime_of_cert 168864769 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 73, 251] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 73)
  · exact (by norm_num : Nat.Prime 251)
set_option maxRecDepth 20000 in
theorem prime_205107521 : Nat.Prime 205107521 := by
  refine prime_of_cert 205107521 3 [2, 2, 2, 2, 2, 2, 5, 281, 2281] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 281)
  · exact (by norm_num : Nat.Prime 2281)
set_option maxRecDepth 20000 in
theorem prime_241425889 : Nat.Prime 241425889 := by
  refine prime_of_cert 241425889 7 [2, 2, 2, 2, 2, 3, 11, 37, 37, 167] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 37)
  · exact (by norm_num : Nat.Prime 37)
  · exact (by norm_num : Nat.Prime 167)
set_option maxRecDepth 20000 in
theorem prime_337729537 : Nat.Prime 337729537 := by
  refine prime_of_cert 337729537 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 73, 251] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 73)
  · exact (by norm_num : Nat.Prime 251)
set_option maxRecDepth 20000 in
theorem prime_346364929 : Nat.Prime 346364929 := by
  refine prime_of_cert 346364929 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 13, 59] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 59)
set_option maxRecDepth 20000 in
theorem prime_423161329 : Nat.Prime 423161329 := by
  refine prime_of_cert 423161329 11 [2, 2, 2, 2, 3, 41, 53, 4057] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 41)
  · exact (by norm_num : Nat.Prime 53)
  · exact (by norm_num : Nat.Prime 4057)
set_option maxRecDepth 20000 in
theorem prime_476041121 : Nat.Prime 476041121 := by
  refine prime_of_cert 476041121 3 [2, 2, 2, 2, 2, 5, 23, 277, 467] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 23)
  · exact (by norm_num : Nat.Prime 277)
  · exact (by norm_num : Nat.Prime 467)
set_option maxRecDepth 20000 in
theorem prime_482851777 : Nat.Prime 482851777 := by
  refine prime_of_cert 482851777 13 [2, 2, 2, 2, 2, 2, 3, 11, 37, 37, 167] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 37)
  · exact (by norm_num : Nat.Prime 37)
  · exact (by norm_num : Nat.Prime 167)
set_option maxRecDepth 20000 in
theorem prime_599053729 : Nat.Prime 599053729 := by
  refine prime_of_cert 599053729 11 [2, 2, 2, 2, 2, 3, 7, 13, 47, 1459] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 47)
  · exact (by norm_num : Nat.Prime 1459)
set_option maxRecDepth 20000 in
theorem prime_846322657 : Nat.Prime 846322657 := by
  refine prime_of_cert 846322657 5 [2, 2, 2, 2, 2, 3, 41, 53, 4057] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 41)
  · exact (by norm_num : Nat.Prime 53)
  · exact (by norm_num : Nat.Prime 4057)
set_option maxRecDepth 20000 in
theorem prime_847962097 : Nat.Prime 847962097 := by
  refine prime_of_cert 847962097 5 [2, 2, 2, 2, 3, 19, 31, 89, 337] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 31)
  · exact (by norm_num : Nat.Prime 89)
  · exact (by norm_num : Nat.Prime 337)
set_option maxRecDepth 20000 in
theorem prime_1198107457 : Nat.Prime 1198107457 := by
  refine prime_of_cert 1198107457 5 [2, 2, 2, 2, 2, 2, 3, 7, 13, 47, 1459] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 47)
  · exact (by norm_num : Nat.Prime 1459)
set_option maxRecDepth 20000 in
theorem prime_1253348353 : Nat.Prime 1253348353 := by
  refine prime_of_cert 1253348353 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 31, 41, 107] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 31)
  · exact (by norm_num : Nat.Prime 41)
  · exact (by norm_num : Nat.Prime 107)
set_option maxRecDepth 20000 in
theorem prime_1602657713 : Nat.Prime 1602657713 := by
  refine prime_of_cert 1602657713 3 [2, 2, 2, 2, 241, 415627] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 241)
  · exact (by norm_num : Nat.Prime 415627)
set_option maxRecDepth 20000 in
theorem prime_1692645313 : Nat.Prime 1692645313 := by
  refine prime_of_cert 1692645313 11 [2, 2, 2, 2, 2, 2, 3, 41, 53, 4057] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 41)
  · exact (by norm_num : Nat.Prime 53)
  · exact (by norm_num : Nat.Prime 4057)

theorem kill_a_3 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (_ : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 3) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 241 ∈ P := S2 241 (by norm_num : Nat.Prime 241) (by norm_num) (by simp)
    ((by decide +kernel : 241 ∣ 2 ^ (4 * 3) + 1).trans hd)
  exact S6 11 (by norm_num) (by norm_num) (by simp) 241 g0 (by norm_num)

theorem kill_a_5 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 5) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 61681 ∈ P := S2 61681 (by norm_num : Nat.Prime 61681) (by norm_num) (by simp)
    ((by decide +kernel : 61681 ∣ 2 ^ (4 * 5) + 1).trans hd)
  have g1 : 30841 ∈ P := S1 30841 (by norm_num : Nat.Prime 30841) (by norm_num) (by simp) 61681 g0 (by norm_num)
  have g2 : 2203 ∈ P := S1 2203 (by norm_num : Nat.Prime 2203) (by norm_num) (by simp) 30841 g1 (by norm_num)
  have g3 : 29 ∈ P := S1 29 (by norm_num : Nat.Prime 29) (by norm_num) (by simp) 2203 g2 (by norm_num)
  exact three_supplier S3 hs g3 (by norm_num) (by norm_num)

theorem kill_a_7 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 7) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 15790321 ∈ P := S2 15790321 prime_15790321 (by norm_num) (by simp)
    ((by decide +kernel : 15790321 ∣ 2 ^ (4 * 7) + 1).trans hd)
  have g1 : 1361 ∈ P := S1 1361 (by norm_num : Nat.Prime 1361) (by norm_num) (by simp) 15790321 g0 (by norm_num)
  exact three_supplier S3 hs g1 (by norm_num) (by norm_num)

theorem kill_a_11 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 11) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 353 ∈ P := S2 353 (by norm_num : Nat.Prime 353) (by norm_num) (by simp)
    ((by decide +kernel : 353 ∣ 2 ^ (4 * 11) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_13 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (_ : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 13) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 858001 ∈ P := S2 858001 (by norm_num : Nat.Prime 858001) (by norm_num) (by simp)
    ((by decide +kernel : 858001 ∣ 2 ^ (4 * 13) + 1).trans hd)
  have g1 : 337 ∈ P := S1 337 (by norm_num : Nat.Prime 337) (by norm_num) (by simp) 858001 g0 (by norm_num)
  exact S6 13 (by norm_num) (by norm_num) (by simp) 337 g1 (by norm_num)

theorem kill_a_17 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 17) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 354689 ∈ P := S2 354689 (by norm_num : Nat.Prime 354689) (by norm_num) (by simp)
    ((by decide +kernel : 354689 ∣ 2 ^ (4 * 17) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_19 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 19) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 1217 ∈ P := S2 1217 (by norm_num : Nat.Prime 1217) (by norm_num) (by simp)
    ((by decide +kernel : 1217 ∣ 2 ^ (4 * 19) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_29 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 29) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 59393 ∈ P := S2 59393 (by norm_num : Nat.Prime 59393) (by norm_num) (by simp)
    ((by decide +kernel : 59393 ∣ 2 ^ (4 * 29) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_31 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 31) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 290657 ∈ P := S2 290657 (by norm_num : Nat.Prime 290657) (by norm_num) (by simp)
    ((by decide +kernel : 290657 ∣ 2 ^ (4 * 31) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_41 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 41) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 13121 ∈ P := S2 13121 (by norm_num : Nat.Prime 13121) (by norm_num) (by simp)
    ((by decide +kernel : 13121 ∣ 2 ^ (4 * 41) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_47 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 47) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 1198107457 ∈ P := S2 1198107457 prime_1198107457 (by norm_num) (by simp)
    ((by decide +kernel : 1198107457 ∣ 2 ^ (4 * 47) + 1).trans hd)
  have g1 : 599053729 ∈ P := S1 599053729 prime_599053729 (by norm_num) (by simp) 1198107457 g0 (by norm_num)
  have g2 : 331 ∈ P := S1 331 (by norm_num : Nat.Prime 331) (by norm_num) (by simp) 599053729 g1 (by norm_num)
  have g3 : 83 ∈ P := S1 83 (by norm_num : Nat.Prime 83) (by norm_num) (by simp) 331 g2 (by norm_num)
  exact three_supplier S3 hs g3 (by norm_num) (by norm_num)

theorem kill_a_53 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 53) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 1692645313 ∈ P := S2 1692645313 prime_1692645313 (by norm_num) (by simp)
    ((by decide +kernel : 1692645313 ∣ 2 ^ (4 * 53) + 1).trans hd)
  have g1 : 846322657 ∈ P := S1 846322657 prime_846322657 (by norm_num) (by simp) 1692645313 g0 (by norm_num)
  have g2 : 423161329 ∈ P := S1 423161329 prime_423161329 (by norm_num) (by simp) 846322657 g1 (by norm_num)
  have g3 : 29 ∈ P := S1 29 (by norm_num : Nat.Prime 29) (by norm_num) (by simp) 423161329 g2 (by norm_num)
  exact three_supplier S3 hs g3 (by norm_num) (by norm_num)

theorem kill_a_59 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 59) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 1889 ∈ P := S2 1889 (by norm_num : Nat.Prime 1889) (by norm_num) (by simp)
    ((by decide +kernel : 1889 ∣ 2 ^ (4 * 59) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_61 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 61) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 977 ∈ P := S2 977 (by norm_num : Nat.Prime 977) (by norm_num) (by simp)
    ((by decide +kernel : 977 ∣ 2 ^ (4 * 61) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_67 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 67) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 75041 ∈ P := S2 75041 (by norm_num : Nat.Prime 75041) (by norm_num) (by simp)
    ((by decide +kernel : 75041 ∣ 2 ^ (4 * 67) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_71 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 71) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 2273 ∈ P := S2 2273 (by norm_num : Nat.Prime 2273) (by norm_num) (by simp)
    ((by decide +kernel : 2273 ∣ 2 ^ (4 * 71) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_79 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 79) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 504337 ∈ P := S2 504337 (by norm_num : Nat.Prime 504337) (by norm_num) (by simp)
    ((by decide +kernel : 504337 ∣ 2 ^ (4 * 79) + 1).trans hd)
  have g1 : 252169 ∈ P := S1 252169 (by norm_num : Nat.Prime 252169) (by norm_num) (by simp) 504337 g0 (by norm_num)
  have g2 : 167 ∈ P := S1 167 (by norm_num : Nat.Prime 167) (by norm_num) (by simp) 252169 g1 (by norm_num)
  exact three_supplier S3 hs g2 (by norm_num) (by norm_num)

theorem kill_a_97 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 97) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 25507121 ∈ P := S2 25507121 prime_25507121 (by norm_num) (by simp)
    ((by decide +kernel : 25507121 ∣ 2 ^ (4 * 97) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_103 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (_ : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 103) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 454849 ∈ P := S2 454849 (by norm_num : Nat.Prime 454849) (by norm_num) (by simp)
    ((by decide +kernel : 454849 ∣ 2 ^ (4 * 103) + 1).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (by simp) 454849 g0 (by norm_num)

theorem kill_a_107 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 107) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 4209809 ∈ P := S2 4209809 prime_4209809 (by norm_num) (by simp)
    ((by decide +kernel : 4209809 ∣ 2 ^ (4 * 107) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_109 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 109) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 598193 ∈ P := S2 598193 (by norm_num : Nat.Prime 598193) (by norm_num) (by simp)
    ((by decide +kernel : 598193 ∣ 2 ^ (4 * 109) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_113 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 113) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 9041 ∈ P := S2 9041 (by norm_num : Nat.Prime 9041) (by norm_num) (by simp)
    ((by decide +kernel : 9041 ∣ 2 ^ (4 * 113) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_137 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (_ : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 137) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 38226289 ∈ P := S2 38226289 prime_38226289 (by norm_num) (by simp)
    ((by decide +kernel : 38226289 ∣ 2 ^ (4 * 137) + 1).trans hd)
  exact S6 19 (by norm_num) (by norm_num) (by simp) 38226289 g0 (by norm_num)

theorem kill_a_139 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 139) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 6673 ∈ P := S2 6673 (by norm_num : Nat.Prime 6673) (by norm_num) (by simp)
    ((by decide +kernel : 6673 ∣ 2 ^ (4 * 139) + 1).trans hd)
  have g1 : 71 ∈ P := S1 71 (by norm_num : Nat.Prime 71) (by norm_num) (by simp) 6673 g0 (by norm_num)
  exact three_supplier S3 hs g1 (by norm_num) (by norm_num)

theorem kill_a_151 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 151) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 2417 ∈ P := S2 2417 (by norm_num : Nat.Prime 2417) (by norm_num) (by simp)
    ((by decide +kernel : 2417 ∣ 2 ^ (4 * 151) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_157 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 157) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 7537 ∈ P := S2 7537 (by norm_num : Nat.Prime 7537) (by norm_num) (by simp)
    ((by decide +kernel : 7537 ∣ 2 ^ (4 * 157) + 1).trans hd)
  have g1 : 3769 ∈ P := S1 3769 (by norm_num : Nat.Prime 3769) (by norm_num) (by simp) 7537 g0 (by norm_num)
  have g2 : 29 ∈ P := S1 29 (by norm_num : Nat.Prime 29) (by norm_num) (by simp) 3769 g1 (by norm_num)
  exact three_supplier S3 hs g2 (by norm_num) (by norm_num)

theorem kill_a_163 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 163) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 2609 ∈ P := S2 2609 (by norm_num : Nat.Prime 2609) (by norm_num) (by simp)
    ((by decide +kernel : 2609 ∣ 2 ^ (4 * 163) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_167 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 167) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 482851777 ∈ P := S2 482851777 prime_482851777 (by norm_num) (by simp)
    ((by decide +kernel : 482851777 ∣ 2 ^ (4 * 167) + 1).trans hd)
  have g1 : 241425889 ∈ P := S1 241425889 prime_241425889 (by norm_num) (by simp) 482851777 g0 (by norm_num)
  have g2 : 24142589 ∈ P := S1 24142589 prime_24142589 (by norm_num) (by simp) 241425889 g1 (by norm_num)
  exact three_supplier S3 hs g2 (by norm_num) (by norm_num)

theorem kill_a_181 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 181) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 2897 ∈ P := S2 2897 (by norm_num : Nat.Prime 2897) (by norm_num) (by simp)
    ((by decide +kernel : 2897 ∣ 2 ^ (4 * 181) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_197 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 197) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 72497 ∈ P := S2 72497 (by norm_num : Nat.Prime 72497) (by norm_num) (by simp)
    ((by decide +kernel : 72497 ∣ 2 ^ (4 * 197) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_211 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 211) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 91185761 ∈ P := S2 91185761 prime_91185761 (by norm_num) (by simp)
    ((by decide +kernel : 91185761 ∣ 2 ^ (4 * 211) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_223 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 223) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 267601 ∈ P := S2 267601 (by norm_num : Nat.Prime 267601) (by norm_num) (by simp)
    ((by decide +kernel : 267601 ∣ 2 ^ (4 * 223) + 1).trans hd)
  have g1 : 133801 ∈ P := S1 133801 (by norm_num : Nat.Prime 133801) (by norm_num) (by simp) 267601 g0 (by norm_num)
  have g2 : 149 ∈ P := S1 149 (by norm_num : Nat.Prime 149) (by norm_num) (by simp) 133801 g1 (by norm_num)
  exact three_supplier S3 hs g2 (by norm_num) (by norm_num)

theorem kill_a_227 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 227) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 83537 ∈ P := S2 83537 (by norm_num : Nat.Prime 83537) (by norm_num) (by simp)
    ((by decide +kernel : 83537 ∣ 2 ^ (4 * 227) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_233 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 233) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 74561 ∈ P := S2 74561 (by norm_num : Nat.Prime 74561) (by norm_num) (by simp)
    ((by decide +kernel : 74561 ∣ 2 ^ (4 * 233) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_241 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 241) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 1602657713 ∈ P := S2 1602657713 prime_1602657713 (by norm_num) (by simp)
    ((by decide +kernel : 1602657713 ∣ 2 ^ (4 * 241) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_269 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 269) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 4037153 ∈ P := S2 4037153 prime_4037153 (by norm_num) (by simp)
    ((by decide +kernel : 4037153 ∣ 2 ^ (4 * 269) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_271 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 271) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 4337 ∈ P := S2 4337 (by norm_num : Nat.Prime 4337) (by norm_num) (by simp)
    ((by decide +kernel : 4337 ∣ 2 ^ (4 * 271) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_277 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 277) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 476041121 ∈ P := S2 476041121 prime_476041121 (by norm_num) (by simp)
    ((by decide +kernel : 476041121 ∣ 2 ^ (4 * 277) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_281 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 281) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 205107521 ∈ P := S2 205107521 prime_205107521 (by norm_num) (by simp)
    ((by decide +kernel : 205107521 ∣ 2 ^ (4 * 281) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_293 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 293) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 9377 ∈ P := S2 9377 (by norm_num : Nat.Prime 9377) (by norm_num) (by simp)
    ((by decide +kernel : 9377 ∣ 2 ^ (4 * 293) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_313 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 313) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 5009 ∈ P := S2 5009 (by norm_num : Nat.Prime 5009) (by norm_num) (by simp)
    ((by decide +kernel : 5009 ∣ 2 ^ (4 * 313) + 1).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_a_331 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 331) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 15889 ∈ P := S2 15889 (by norm_num : Nat.Prime 15889) (by norm_num) (by simp)
    ((by decide +kernel : 15889 ∣ 2 ^ (4 * 331) + 1).trans hd)
  have g1 : 227 ∈ P := S1 227 (by norm_num : Nat.Prime 227) (by norm_num) (by simp) 15889 g0 (by norm_num)
  exact three_supplier S3 hs g1 (by norm_num) (by norm_num)

theorem kill_a_337 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (_ : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 337) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 847962097 ∈ P := S2 847962097 prime_847962097 (by norm_num) (by simp)
    ((by decide +kernel : 847962097 ∣ 2 ^ (4 * 337) + 1).trans hd)
  have g1 : 193 ∈ P := S1 193 (by norm_num : Nat.Prime 193) (by norm_num) (by simp) 847962097 g0 (by norm_num)
  have g2 : 97 ∈ P := S1 97 (by norm_num : Nat.Prime 97) (by norm_num) (by simp) 193 g1 (by norm_num)
  exact S6 7 (by norm_num) (by norm_num) (by simp) 97 g2 (by norm_num)

theorem kill_a_347 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (_ : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 347) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 16657 ∈ P := S2 16657 (by norm_num : Nat.Prime 16657) (by norm_num) (by simp)
    ((by decide +kernel : 16657 ∣ 2 ^ (4 * 347) + 1).trans hd)
  have g1 : 8329 ∈ P := S1 8329 (by norm_num : Nat.Prime 8329) (by norm_num) (by simp) 16657 g0 (by norm_num)
  exact S6 7 (by norm_num) (by norm_num) (by simp) 8329 g1 (by norm_num)

theorem kill_a_349 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 349) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 150769 ∈ P := S2 150769 (by norm_num : Nat.Prime 150769) (by norm_num) (by simp)
    ((by decide +kernel : 150769 ∣ 2 ^ (4 * 349) + 1).trans hd)
  have g1 : 15077 ∈ P := S1 15077 (by norm_num : Nat.Prime 15077) (by norm_num) (by simp) 150769 g0 (by norm_num)
  exact three_supplier S3 hs g1 (by norm_num) (by norm_num)

theorem kill_a_367 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 367) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 281857 ∈ P := S2 281857 (by norm_num : Nat.Prime 281857) (by norm_num) (by simp)
    ((by decide +kernel : 281857 ∣ 2 ^ (4 * 367) + 1).trans hd)
  have g1 : 140929 ∈ P := S1 140929 (by norm_num : Nat.Prime 140929) (by norm_num) (by simp) 281857 g0 (by norm_num)
  have g2 : 829 ∈ P := S1 829 (by norm_num : Nat.Prime 829) (by norm_num) (by simp) 140929 g1 (by norm_num)
  have g3 : 83 ∈ P := S1 83 (by norm_num : Nat.Prime 83) (by norm_num) (by simp) 829 g2 (by norm_num)
  exact three_supplier S3 hs g3 (by norm_num) (by norm_num)

theorem kill_a_373 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 2 ^ (4 * 373) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 35809 ∈ P := S2 35809 (by norm_num : Nat.Prime 35809) (by norm_num) (by simp)
    ((by decide +kernel : 35809 ∣ 2 ^ (4 * 373) + 1).trans hd)
  have g1 : 3581 ∈ P := S1 3581 (by norm_num : Nat.Prime 3581) (by norm_num) (by simp) 35809 g0 (by norm_num)
  exact three_supplier S3 hs g1 (by norm_num) (by norm_num)

theorem kill_e9_11 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 5632 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 101377 ∈ P := S7 101377 (by norm_num : Nat.Prime 101377) (by norm_num) (by simp)
    ((by decide +kernel : 101377 ∣ 1 + 17 ^ 5632).trans hd)
  have g1 : 173 ∈ P := S1 173 (by norm_num : Nat.Prime 173) (by norm_num) (by simp) 101377 g0 (by norm_num)
  exact three_supplier S3 hs g1 (by norm_num) (by norm_num)

theorem kill_e9_13 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 6656 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 1051649 ∈ P := S7 1051649 (by norm_num : Nat.Prime 1051649) (by norm_num) (by simp)
    ((by decide +kernel : 1051649 ∣ 1 + 17 ^ 6656).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_e9_29 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 14848 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 534529 ∈ P := S7 534529 (by norm_num : Nat.Prime 534529) (by norm_num) (by simp)
    ((by decide +kernel : 534529 ∣ 1 + 17 ^ 14848).trans hd)
  have g1 : 53453 ∈ P := S1 53453 (by norm_num : Nat.Prime 53453) (by norm_num) (by simp) 534529 g0 (by norm_num)
  exact three_supplier S3 hs g1 (by norm_num) (by norm_num)

theorem kill_e9_37 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 18944 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 4205569 ∈ P := S7 4205569 prime_4205569 (by norm_num) (by simp)
    ((by decide +kernel : 4205569 ∣ 1 + 17 ^ 18944).trans hd)
  have g1 : 420557 ∈ P := S1 420557 (by norm_num : Nat.Prime 420557) (by norm_num) (by simp) 4205569 g0 (by norm_num)
  exact three_supplier S3 hs g1 (by norm_num) (by norm_num)

theorem kill_e9_43 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 22016 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 176129 ∈ P := S7 176129 (by norm_num : Nat.Prime 176129) (by norm_num) (by simp)
    ((by decide +kernel : 176129 ∣ 1 + 17 ^ 22016).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_e9_53 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 27136 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 7760897 ∈ P := S7 7760897 prime_7760897 (by norm_num) (by simp)
    ((by decide +kernel : 7760897 ∣ 1 + 17 ^ 27136).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_e9_59 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 30208 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 346364929 ∈ P := S7 346364929 prime_346364929 (by norm_num) (by simp)
    ((by decide +kernel : 346364929 ∣ 1 + 17 ^ 30208).trans hd)
  have g1 : 2039 ∈ P := S1 2039 (by norm_num : Nat.Prime 2039) (by norm_num) (by simp) 346364929 g0 (by norm_num)
  exact three_supplier S3 hs g1 (by norm_num) (by norm_num)

theorem kill_e9_79 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 40448 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 80897 ∈ P := S7 80897 (by norm_num : Nat.Prime 80897) (by norm_num) (by simp)
    ((by decide +kernel : 80897 ∣ 1 + 17 ^ 40448).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_e9_83 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (_ : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 42496 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 254977 ∈ P := S7 254977 (by norm_num : Nat.Prime 254977) (by norm_num) (by simp)
    ((by decide +kernel : 254977 ∣ 1 + 17 ^ 42496).trans hd)
  exact S6 23 (by norm_num) (by norm_num) (by simp) 254977 g0 (by norm_num)

theorem kill_e9_97 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 49664 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 1191937 ∈ P := S7 1191937 (by norm_num : Nat.Prime 1191937) (by norm_num) (by simp)
    ((by decide +kernel : 1191937 ∣ 1 + 17 ^ 49664).trans hd)
  have g1 : 3187 ∈ P := S1 3187 (by norm_num : Nat.Prime 3187) (by norm_num) (by simp) 1191937 g0 (by norm_num)
  have g2 : 797 ∈ P := S1 797 (by norm_num : Nat.Prime 797) (by norm_num) (by simp) 3187 g1 (by norm_num)
  exact three_supplier S3 hs g2 (by norm_num) (by norm_num)

theorem kill_e9_103 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 52736 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 46196737 ∈ P := S7 46196737 prime_46196737 (by norm_num) (by simp)
    ((by decide +kernel : 46196737 ∣ 1 + 17 ^ 52736).trans hd)
  have g1 : 1093 ∈ P := S1 1093 (by norm_num : Nat.Prime 1093) (by norm_num) (by simp) 46196737 g0 (by norm_num)
  have g2 : 547 ∈ P := S1 547 (by norm_num : Nat.Prime 547) (by norm_num) (by simp) 1093 g1 (by norm_num)
  have g3 : 137 ∈ P := S1 137 (by norm_num : Nat.Prime 137) (by norm_num) (by simp) 547 g2 (by norm_num)
  exact three_supplier S3 hs g3 (by norm_num) (by norm_num)

theorem kill_e9_107 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 54784 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 1253348353 ∈ P := S7 1253348353 prime_1253348353 (by norm_num) (by simp)
    ((by decide +kernel : 1253348353 ∣ 1 + 17 ^ 54784).trans hd)
  have g1 : 1789 ∈ P := S1 1789 (by norm_num : Nat.Prime 1789) (by norm_num) (by simp) 1253348353 g0 (by norm_num)
  have g2 : 179 ∈ P := S1 179 (by norm_num : Nat.Prime 179) (by norm_num) (by simp) 1789 g1 (by norm_num)
  exact three_supplier S3 hs g2 (by norm_num) (by norm_num)

theorem kill_e10_7 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 7168 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 329729 ∈ P := S7 329729 (by norm_num : Nat.Prime 329729) (by norm_num) (by simp)
    ((by decide +kernel : 329729 ∣ 1 + 17 ^ 7168).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_e10_13 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 13312 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 79873 ∈ P := S7 79873 (by norm_num : Nat.Prime 79873) (by norm_num) (by simp)
    ((by decide +kernel : 79873 ∣ 1 + 17 ^ 13312).trans hd)
  have g1 : 39937 ∈ P := S1 39937 (by norm_num : Nat.Prime 39937) (by norm_num) (by simp) 79873 g0 (by norm_num)
  have g2 : 1051 ∈ P := S1 1051 (by norm_num : Nat.Prime 1051) (by norm_num) (by simp) 39937 g1 (by norm_num)
  have g3 : 263 ∈ P := S1 263 (by norm_num : Nat.Prime 263) (by norm_num) (by simp) 1051 g2 (by norm_num)
  exact three_supplier S3 hs g3 (by norm_num) (by norm_num)

theorem kill_e10_17 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 17408 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 557057 ∈ P := S7 557057 (by norm_num : Nat.Prime 557057) (by norm_num) (by simp)
    ((by decide +kernel : 557057 ∣ 1 + 17 ^ 17408).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_e10_23 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (_ : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 23552 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 4663297 ∈ P := S7 4663297 prime_4663297 (by norm_num) (by simp)
    ((by decide +kernel : 4663297 ∣ 1 + 17 ^ 23552).trans hd)
  have g1 : 2331649 ∈ P := S1 2331649 (by norm_num : Nat.Prime 2331649) (by norm_num) (by simp) 4663297 g0 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (by simp) 2331649 g1 (by norm_num)

theorem kill_e10_29 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 29696 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 59393 ∈ P := S7 59393 (by norm_num : Nat.Prime 59393) (by norm_num) (by simp)
    ((by decide +kernel : 59393 ∣ 1 + 17 ^ 29696).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_e10_37 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 37888 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 151553 ∈ P := S7 151553 (by norm_num : Nat.Prime 151553) (by norm_num) (by simp)
    ((by decide +kernel : 151553 ∣ 1 + 17 ^ 37888).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_e10_41 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 41984 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 83969 ∈ P := S7 83969 (by norm_num : Nat.Prime 83969) (by norm_num) (by simp)
    ((by decide +kernel : 83969 ∣ 1 + 17 ^ 41984).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_e10_43 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (_ : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 44032 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 10039297 ∈ P := S7 10039297 prime_10039297 (by norm_num) (by simp)
    ((by decide +kernel : 10039297 ∣ 1 + 17 ^ 44032).trans hd)
  have g1 : 5019649 ∈ P := S1 5019649 prime_5019649 (by norm_num) (by simp) 10039297 g0 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (by simp) 5019649 g1 (by norm_num)

theorem kill_e10_59 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 60416 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 120833 ∈ P := S7 120833 (by norm_num : Nat.Prime 120833) (by norm_num) (by simp)
    ((by decide +kernel : 120833 ∣ 1 + 17 ^ 60416).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_e10_73 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 74752 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 337729537 ∈ P := S7 337729537 prime_337729537 (by norm_num) (by simp)
    ((by decide +kernel : 337729537 ∣ 1 + 17 ^ 74752).trans hd)
  have g1 : 168864769 ∈ P := S1 168864769 prime_168864769 (by norm_num) (by simp) 337729537 g0 (by norm_num)
  have g2 : 7307 ∈ P := S1 7307 (by norm_num : Nat.Prime 7307) (by norm_num) (by simp) 168864769 g1 (by norm_num)
  exact three_supplier S3 hs g2 (by norm_num) (by norm_num)

theorem kill_e10_83 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 84992 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 71393281 ∈ P := S7 71393281 prime_71393281 (by norm_num) (by simp)
    ((by decide +kernel : 71393281 ∣ 1 + 17 ^ 84992).trans hd)
  have g1 : 759503 ∈ P := S1 759503 (by norm_num : Nat.Prime 759503) (by norm_num) (by simp) 71393281 g0 (by norm_num)
  exact three_supplier S3 hs g1 (by norm_num) (by norm_num)

theorem kill_e10_101 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 103424 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 26269697 ∈ P := S7 26269697 prime_26269697 (by norm_num) (by simp)
    ((by decide +kernel : 26269697 ∣ 1 + 17 ^ 103424).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

theorem kill_e10_103 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hd : 1 + 17 ^ 105472 ∣ 1 + 17 ^ e) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 1054721 ∈ P := S7 1054721 (by norm_num : Nat.Prime 1054721) (by norm_num) (by simp)
    ((by decide +kernel : 1054721 ∣ 1 + 17 ^ 105472).trans hd)
  exact three_supplier S3 hs g0 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
theorem sieve_a {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (hm : m % 8 = 4) :
    ∀ d ∈ ({3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 47, 53, 59, 61, 67, 71, 79, 97, 103, 107, 109, 113, 137,
      139, 151, 157, 163, 167, 181, 197, 211, 223, 227, 233, 241, 269, 271, 277, 281, 293, 313,
      331, 337, 347, 349, 367, 373} : Finset ℕ),
      ¬ d ∣ m := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun h => kill_a_3 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_5 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_7 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_11 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_13 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_17 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_19 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_29 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_31 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_41 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_47 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_53 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_59 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_61 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_67 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_71 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_79 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_97 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_103 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_107 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_109 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_113 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_137 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_139 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_151 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_157 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_163 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_167 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_181 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_197 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_211 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_223 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_227 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_233 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_241 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_269 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_271 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_277 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_281 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_293 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_313 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_331 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_337 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_347 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_349 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_367 hP E hs (two_lift (by omega))
  · exact fun h => kill_a_373 hP E hs (two_lift (by omega))

set_option maxHeartbeats 2000000 in
theorem sieve_e9 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (he : e % 1024 = 512) :
    ∀ d ∈ ({11, 13, 29, 37, 43, 53, 59, 79, 83, 97, 103, 107} : Finset ℕ), ¬ d ∣ e := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun h => kill_e9_11 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e9_13 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e9_29 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e9_37 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e9_43 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e9_53 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e9_59 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e9_79 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e9_83 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e9_97 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e9_103 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e9_107 hP E hs (seventeen_lift (by omega))

set_option maxHeartbeats 2000000 in
theorem sieve_e10 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47) (he : e % 2048 = 1024) :
    ∀ d ∈ ({7, 13, 17, 23, 29, 37, 41, 43, 59, 73, 83, 101, 103} : Finset ℕ), ¬ d ∣ e := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun h => kill_e10_7 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e10_13 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e10_17 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e10_23 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e10_29 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e10_37 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e10_41 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e10_43 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e10_59 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e10_73 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e10_83 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e10_101 hP E hs (seventeen_lift (by omega))
  · exact fun h => kill_e10_103 hP E hs (seventeen_lift (by omega))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R1.H1 := by
  classical
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n perfect repeated ha hsup h512 h2048 h3 h5
  have hn : n ≠ 0 := perfect.2.ne'
  have h17n : 17 ∣ n := (dvd_pow_self 17 (by norm_num : 2 ≠ 0)).trans ((repeated 17).mpr rfl).2.2
  have h17 : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h17n, hn⟩
  have simple (p) (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (hz : p ≠ 17) :
      n.factorization p = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have small : ¬ 2 ≤ n.factorization p := fun h =>
      hz ((repeated p).mp ⟨pr, h2, (pr.pow_dvd_iff_le_factorization hn).mpr h⟩)
    omega
  obtain ⟨primes, balance⟩ := kernel_balance_one perfect h17 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  generalize hPdef : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ)) = P
    at primes balance
  have hs : ∃ s ∈ P, s = 5 ∨ s = 11 ∨ s = 23 ∨ s = 47 := by
    obtain ⟨s, hsS, hsn⟩ := hsup
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
    refine ⟨s, ?_, hsS⟩
    rw [← hPdef]
    have hsp : s.Prime := by rcases hsS with rfl | rfl | rfl | rfl <;> norm_num
    have hs2 : s ≠ 2 := by rcases hsS with rfl | rfl | rfl | rfl <;> norm_num
    have hs17 : s ≠ 17 := by rcases hsS with rfl | rfl | rfl | rfl <;> norm_num
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hs2, Nat.mem_primeFactors.mpr ⟨hsp, hsn, hn⟩⟩,
      by simpa using hs17⟩
  have sieveA := sieve_a primes balance hs ha
  by_cases lvl : n.factorization 17 % 1024 = 512
  · exact (h1 n perfect repeated ha hsup lvl h3 h5 sieveA
      (sieve_e9 primes balance hs lvl)).trans (le_max_left _ _)
  · have lvl' : n.factorization 17 % 2048 = 1024 := by omega
    exact (h2 n perfect repeated ha hsup lvl' h3 h5 sieveA
      (sieve_e10 primes balance hs lvl')).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R1_H1_R1
