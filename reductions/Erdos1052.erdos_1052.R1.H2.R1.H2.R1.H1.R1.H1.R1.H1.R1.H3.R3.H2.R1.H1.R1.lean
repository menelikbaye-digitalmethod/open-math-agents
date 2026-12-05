import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1

/-! Exponent sieve on the two kernel primes 13313 and 39937 (both in S, so both have exponent >= 2).
If the exponent e of a prime z dividing n satisfies e = 2^v (mod 2^(v+1)), then e = 2^v * m with m odd,
so 1 + z^(2^v) divides 1 + z^e, which divides 2n by the unitary balance product (prod_eq_two_mul).
Every prime below 2100 dividing n is one of 2, 3, 5, 7, 19, 31, 223, 607, so an unlisted odd prime
r < 2100 dividing 1 + z^(2^v) rules out the class v.
For z = 13313 (exponent even by hypothesis): 73 | 1 + z^2, 17 | 1 + z^4, 353 | 1 + z^16,
577 | 1 + z^32, 257 | 1 + z^128, so v2(e) is 3, 6 or at least 8.
For z = 39937: 1051 | 1 + z, 17 | 1 + z^2, 41 | 1 + z^4, 97 | 1 + z^8, 193 | 1 + z^16,
449 | 1 + z^32, 257 | 1 + z^128, so 64 | e and e mod 256 is not 128.
main proves these facts; H1 is the case v2(e_13313) = 3, H2 the case 64 | e_13313
(with e_13313 mod 256 not 128). Both keep every hypothesis of the step. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H1
-- Credit: @EmmettOsborne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1

open Finset

/-- The case e_13313 = 8 (mod 16), with the sieve facts on e_39937. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 44 →
    13313 ∈ S → 39937 ∈ S → 13313 ∣ 2 ^ padicValNat 2 n + 1 →
    Even (n.factorization 13313) →
    padicValNat 2 n % 512 = 256 → 13 ∣ padicValNat 2 n →
    n.factorization 13313 % 16 = 8 →
    64 ∣ n.factorization 39937 → n.factorization 39937 % 256 ≠ 128 →
    padicValNat 2 n ≤ A

/-- The case 64 | e_13313 (and e_13313 mod 256 is not 128), with the sieve facts on e_39937. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 44 →
    13313 ∈ S → 39937 ∈ S → 13313 ∣ 2 ^ padicValNat 2 n + 1 →
    Even (n.factorization 13313) →
    padicValNat 2 n % 512 = 256 → 13 ∣ padicValNat 2 n →
    64 ∣ n.factorization 13313 → n.factorization 13313 % 256 ≠ 128 →
    64 ∣ n.factorization 39937 → n.factorization 39937 % 256 ≠ 128 →
    padicValNat 2 n ≤ A

theorem shift_dvd_of_odd (x v m : ℕ) (hm : Odd m) :
    x ^ (2 ^ v) + 1 ∣ x ^ (2 ^ v * m) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (x ^ (2 ^ v)) 1 hm
  rw [one_pow, ← pow_mul] at h
  exact h

theorem dvd_of_shift_mod {n p r v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime)
    (hpn : p ∣ n) (hmod : n.factorization p % (2 * 2 ^ v) = 2 ^ v) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrd : r ∣ p ^ (2 ^ v) + 1) : r ∣ n := by
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩
  set e := n.factorization p with he
  have hsplit : 2 ^ v * (2 * (e / (2 * 2 ^ v)) + 1) = e := by
    have h := Nat.div_add_mod e (2 * 2 ^ v)
    rw [hmod] at h
    calc 2 ^ v * (2 * (e / (2 * 2 ^ v)) + 1) = 2 * 2 ^ v * (e / (2 * 2 ^ v)) + 2 ^ v := by ring
      _ = e := h
  have hodd : Odd (2 * (e / (2 * 2 ^ v)) + 1) := odd_two_mul_add_one _
  have h1 : p ^ (2 ^ v) + 1 ∣ 1 + p ^ e := by
    have := shift_dvd_of_odd p v _ hodd
    rw [hsplit] at this
    rw [add_comm 1]
    exact this
  have h2 : 1 + p ^ e ∣ 2 * n := by
    rw [← hbal]
    exact dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hpf
  have h3 : r ∣ 2 * n := hrd.trans (h1.trans h2)
  exact ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left h3

theorem not_dvd_unlisted (n r : ℕ) (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hr : r.Prime) (hlt : r < 2100)
    (hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 19 ∧ r ≠ 31 ∧ r ≠ 223 ∧ r ≠ 607) :
    ¬ r ∣ n := by
  intro h
  rcases hSmall r hr h hlt with h | h | h | h | h | h | h | h <;> omega

/-- The sieve step: the class e = 2^v (mod 2^(v+1)) is impossible when an unlisted prime
below 2100 divides 1 + z^(2^v). -/
theorem kill {n z r v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hz : z.Prime) (hzn : z ∣ n) (hr : r.Prime) (hlt : r < 2100)
    (hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 19 ∧ r ≠ 31 ∧ r ≠ 223 ∧ r ≠ 607)
    (hrd : r ∣ z ^ (2 ^ v) + 1) : n.factorization z % (2 * 2 ^ v) ≠ 2 ^ v := fun hm =>
  not_dvd_unlisted n r hSmall hr hlt hne (dvd_of_shift_mod hn hz hzn hm hr hne.1 hrd)

/-- Case split for e_13313 from the killed classes (small standalone arithmetic). -/
theorem split13313 (e : ℕ) (h0 : e % 2 = 0) (k1 : e % 4 ≠ 2) (k2 : e % 8 ≠ 4) (k4 : e % 32 ≠ 16)
    (k5 : e % 64 ≠ 32) : e % 16 = 8 ∨ 64 ∣ e := by
  omega

/-- 64 | e_39937 from the killed classes (small standalone arithmetic). -/
theorem dvd64_39937 (e : ℕ) (k0 : e % 2 = 0) (k1 : e % 4 ≠ 2) (k2 : e % 8 ≠ 4) (k3 : e % 16 ≠ 8)
    (k4 : e % 32 ≠ 16) (k5 : e % 64 ≠ 32) : 64 ∣ e := by
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hN S hS hFloor hProd h3 h5 h7 h19 h31 h223 h607 hEnl hSmall h48 h128 hThick hC3 hC44
    hA hB hDvd hEven hMod hThirteen
  have pA : (13313 : ℕ).Prime := ((hS 13313).mp hA).1
  have dA : 13313 ∣ n := (dvd_pow_self 13313 (by norm_num)).trans ((hS 13313).mp hA).2.2
  have pB : (39937 : ℕ).Prime := ((hS 39937).mp hB).1
  have dB : 39937 ∣ n := (dvd_pow_self 39937 (by norm_num)).trans ((hS 39937).mp hB).2.2
  have a1 := kill (v := 1) hn hSmall pA dA (r := 73) (by norm_num) (by norm_num) (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by norm_num))
  have a2 := kill (v := 2) hn hSmall pA dA (r := 17) (by norm_num) (by norm_num) (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by norm_num))
  have a4 := kill (v := 4) hn hSmall pA dA (r := 353) (by norm_num) (by norm_num) (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by norm_num))
  have a5 := kill (v := 5) hn hSmall pA dA (r := 577) (by norm_num) (by norm_num) (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by norm_num))
  have a7 := kill (v := 7) hn hSmall pA dA (r := 257) (by norm_num) (by norm_num) (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by norm_num))
  have b0 := kill (v := 0) hn hSmall pB dB (r := 1051) (by norm_num) (by norm_num) (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by norm_num))
  have b1 := kill (v := 1) hn hSmall pB dB (r := 17) (by norm_num) (by norm_num) (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by norm_num))
  have b2 := kill (v := 2) hn hSmall pB dB (r := 41) (by norm_num) (by norm_num) (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by norm_num))
  have b3 := kill (v := 3) hn hSmall pB dB (r := 97) (by norm_num) (by norm_num) (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by norm_num))
  have b4 := kill (v := 4) hn hSmall pB dB (r := 193) (by norm_num) (by norm_num) (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by norm_num))
  have b5 := kill (v := 5) hn hSmall pB dB (r := 449) (by norm_num) (by norm_num) (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by norm_num))
  have b7 := kill (v := 7) hn hSmall pB dB (r := 257) (by norm_num) (by norm_num) (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by norm_num))
  norm_num at a1 a2 a4 a5 a7 b0 b1 b2 b3 b4 b5 b7
  have hE0 : n.factorization 13313 % 2 = 0 := Nat.even_iff.mp hEven
  have hB64 : 64 ∣ n.factorization 39937 := dvd64_39937 _ b0 b1 b2 b3 b4 b5
  rcases split13313 _ hE0 a1 a2 a4 a5 with hc | hc
  · exact le_trans (h1 n hn hN S hS hFloor hProd h3 h5 h7 h19 h31 h223 h607 hEnl hSmall h48 h128
      hThick hC3 hC44 hA hB hDvd hEven hMod hThirteen hc hB64 b7) (le_max_left _ _)
  · exact le_trans (h2 n hn hN S hS hFloor hProd h3 h5 h7 h19 h31 h223 h607 hEnl hSmall h48 h128
      hThick hC3 hC44 hA hB hDvd hEven hMod hThirteen hc a7 hB64 b7) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1
