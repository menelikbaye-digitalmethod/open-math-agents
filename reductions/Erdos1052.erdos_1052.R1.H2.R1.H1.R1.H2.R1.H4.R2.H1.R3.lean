import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2

/-!
In the branch where 257 is the only repeated odd prime and a = v₂(n) is
8 modulo 16, the seed 2^a + 1 contributes exactly one copy of 257.
Two coprime divisors of 2^2056 + 1 give the obstruction. Each forces a
different simple prime congruent to 2 modulo 3, which would supply two
copies of 3 to the unitary-divisor sum.

The remaining questions are to bound the total valuation of the simple
prime successors at 257, and to bound a with the repeated exponent capped.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_quot_mod kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem exclude_seed_multiple {a : ℕ} {P : Finset ℕ}
    (ha : a % 16 = 8)
    (root : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 2 ^ a + 1 → p ∈ P)
    (unique : ∀ p ∈ P, ∀ q ∈ P, 3 ∣ p + 1 → 3 ∣ q + 1 → p = q) :
    ¬ 257 ∣ a := by
  rintro ⟨k, hk⟩
  have hkmod : k % 16 = 8 := by
    simpa only [hk, Nat.mul_mod 257 k 16, show 257 % 16 = 1 by decide,
      one_mul, Nat.mod_mod] using ha
  have hkdiv := Nat.mod_add_div k 16
  have hform : a = 4112 * (k / 16) + 2056 := by omega
  have hclass : a % (2 * 2056) = 2056 := by rw [hform]; omega
  have hseed : 1 + 2 ^ 2056 ∣ 2 ^ a + 1 := by
    simpa only [add_comm (2 ^ a) 1] using
      (one_add_pow_dvd_of_odd_mul (z := 2) hclass)
  let b : ℕ := 278174343833594068481
  let c : ℕ := 18211911279109580438028380542026088481
  have getPrime (d : ℕ) (h3 : d % 3 = 2) (h2 : ¬ 2 ∣ d) (hz : ¬ 257 ∣ d)
      (hd : d ∣ 1 + 2 ^ 2056) : ∃ p ∈ P, p.Prime ∧ p ∣ d ∧ 3 ∣ p + 1 := by
    obtain ⟨p, hp, hpd, hp3⟩ := exists_prime_mod3 d h3
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ hpd)
    have hpz : p ≠ 257 := fun h => hz (h ▸ hpd)
    exact ⟨p, root p hp hp2 hpz (hpd.trans (hd.trans hseed)), hp, hpd, by omega⟩
  have hb : b ∣ 1 + 2 ^ 2056 := by
    dsimp only [b]
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    reduce_mod_char
  have hc : c ∣ 1 + 2 ^ 2056 := by
    dsimp only [c]
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    reduce_mod_char
  obtain ⟨p, hpP, hp, hpb, hp3⟩ := getPrime b (by decide) (by decide) (by decide) hb
  obtain ⟨q, hqP, _, hqc, hq3⟩ := getPrime c (by decide) (by decide) (by decide) hc
  have hpq := unique p hpP q hqP hp3 hq3
  subst q
  have hgc := Nat.dvd_gcd hpb hqc
  rw [show Nat.gcd b c = 1 by decide] at hgc
  exact hp.not_dvd_one hgc

theorem seed_valuation {a : ℕ} (ha : a % 16 = 8) (hnot : ¬ 257 ∣ a) :
    (2 ^ a + 1).factorization 257 = 1 := by
  let m := 2 * (a / 16) + 1
  have hform : a = 8 * m := by
    dsimp [m]
    have := Nat.mod_add_div a 16
    omega
  have hm : Odd m := ⟨a / 16, rfl⟩
  obtain ⟨Q, hQ, hmod⟩ := exists_quot_mod (z := 256) hm
  have hprod : 2 ^ a + 1 = 257 * Q := calc
    2 ^ a + 1 = 2 ^ (8 * m) + 1 := congrArg (fun t : ℕ => 2 ^ t + 1) hform
    _ = 257 * Q := by
      rw [pow_mul]
      change 256 ^ m + 1 = 257 * Q
      simpa only [add_comm (256 ^ m) 1] using hQ
  have hfree : ¬ 257 ∣ Q := by
    intro hd
    have hQ0 := Nat.mod_eq_zero_of_dvd hd
    have hm0 : 257 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    apply hnot
    rw [hform]
    exact hm0.mul_left 8
  have hQpos : Q ≠ 0 := by
    rintro rfl
    exact hfree (dvd_zero 257)
  rw [hprod, Nat.factorization_mul (by decide) hQpos, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hfree, Nat.add_zero]
  exact (show Nat.Prime 257 by norm_num).factorization_self

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    (∑ p ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)),
      (p + 1).factorization 257) ≤ B

def H2 : Prop :=
  ∀ E : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    n.factorization 257 ≤ E → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.H1 := by
  rintro ⟨B, hB⟩ hfixed
  obtain ⟨A, hA⟩ := hfixed (1 + B)
  refine ⟨A, ?_⟩
  intro n hn hs ha heven
  apply hA n hn hs ha heven
  let a := padicValNat 2 n
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  change (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
    2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p at balance
  obtain ⟨_, root, unique, _⟩ := facts hP (prime_dvd_prime_pow hz) balance
  have hnot := exclude_seed_multiple (P := P) ha
    (fun p hp h2 h257 => root p hp h2 (by simpa only [Finset.mem_singleton] using h257))
    (unique 3 (by decide) (by decide) (by decide))
  have hseed : (2 ^ a + 1).factorization 257 = 1 := seed_valuation ha hnot
  have he : 0 < e := hz.factorization_pos_of_dvd hn.2.ne' hzn
  have hpow : 257 ∣ 257 ^ e := dvd_pow_self 257 he.ne'
  have hunit : (1 + 257 ^ e).factorization 257 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  have hd : 257 ^ e ∣ (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [balance]
    exact ⟨2 ^ (a + 1) * ∏ p ∈ P, p, by ring⟩
  have hpos : ∀ p ∈ P, p + 1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have hprod : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hpos
  have hleft : (2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) hprod
  have hbound := (hz.pow_dvd_iff_le_factorization hleft).mp hd
  rw [Nat.factorization_mul (by positivity) hprod, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    hseed, hunit, Nat.add_zero, Nat.factorization_prod_apply hpos] at hbound
  exact hbound.trans (Nat.add_le_add_left (hB n hn hs ha heven) 1)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3
