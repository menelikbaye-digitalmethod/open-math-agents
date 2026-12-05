import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2

/-! Exponent sieve on the two possible extra repeated primes 274177 and 137089. If the exponent
e of a prime z in S satisfies e = 2^v (mod 2^(v+1)), then e = 2^v * m with m odd, so
1 + z^(2^v) divides 1 + z^e, which divides 2n by the unitary balance product (prod_eq_two_mul).
Any odd prime r below 5057 dividing 1 + z^(2^v) must then be one of the listed primes.
For z = 274177: 2617 | 1 + z^4, 97 | 1 + z^16, 193 | 1 + z^32, 257 | 1 + z^64, so v2(e) is not
2, 4, 5 or 6. For z = 137089: 109 | 1 + z^2, 313 | 1 + z^4, 97 | 1 + z^16, 257 | 1 + z^128, so
v2(e) is not 1, 2, 4 or 7. main proves these facts and splits on which of the two primes is in S. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2
-- Credit: @EmmettOsborne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1

open Finset

/-- The case 274177 ∈ S, with the sieve facts on its exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 128 = 64 → (∀ d ∈ ({3, 13} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    274177 ∈ S → n.factorization 274177 % 8 ≠ 4 → n.factorization 274177 % 32 ≠ 16 →
    n.factorization 274177 % 64 ≠ 32 → n.factorization 274177 % 128 ≠ 64 →
    padicValNat 2 n ≤ A

/-- The case 274177 ∉ S and 137089 ∈ S, with the sieve facts on the exponent of 137089. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 128 = 64 → (∀ d ∈ ({3, 13} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    274177 ∉ S → 137089 ∈ S → n.factorization 137089 % 4 ≠ 2 → n.factorization 137089 % 8 ≠ 4 →
    n.factorization 137089 % 32 ≠ 16 → n.factorization 137089 % 256 ≠ 128 →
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

theorem not_dvd_unlisted (n r : ℕ) (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967)
    (hr : r.Prime) (hlt : r < 5057)
    (hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 19 ∧ r ≠ 31 ∧ r ≠ 223 ∧ r ≠ 607 ∧ r ≠ 3967) :
    ¬ r ∣ n := by
  intro h
  rcases hSmall r hr h hlt with h | h | h | h | h | h | h | h | h <;> omega

/-- The sieve step: the class e = 2^v (mod 2^(v+1)) is impossible when an unlisted prime
below 5057 divides 1 + z^(2^v). -/
theorem kill {n z r v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967)
    (hz : z.Prime) (hzn : z ∣ n) (hr : r.Prime) (hlt : r < 5057)
    (hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 19 ∧ r ≠ 31 ∧ r ≠ 223 ∧ r ≠ 607 ∧ r ≠ 3967)
    (hrd : r ∣ z ^ (2 ^ v) + 1) : n.factorization z % (2 * 2 ^ v) ≠ 2 ^ v := fun hm =>
  not_dvd_unlisted n r hSmall hr hlt hne (dvd_of_shift_mod hn hz hzn hm hr hne.1 hrd)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour h31 hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191 h7933 hN7933sq hOneTwentyEight hD hMb hOr hCard h8e hE32 hE128
  by_cases hA : 274177 ∈ S
  · have hp : (274177 : ℕ).Prime := ((hS 274177).mp hA).1
    have hd : 274177 ∣ n := (dvd_pow_self 274177 (by norm_num)).trans ((hS 274177).mp hA).2.2
    have k2 := kill (v := 2) hn hSmall hp hd (r := 2617) (by norm_num) (by norm_num) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by norm_num))
    have k4 := kill (v := 4) hn hSmall hp hd (r := 97) (by norm_num) (by norm_num) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by norm_num))
    have k5 := kill (v := 5) hn hSmall hp hd (r := 193) (by norm_num) (by norm_num) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by norm_num))
    have k6 := kill (v := 6) hn hSmall hp hd (r := 257) (by norm_num) (by norm_num) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by norm_num))
    norm_num at k2 k4 k5 k6
    exact le_trans (h1 n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour h31 hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191 h7933 hN7933sq hOneTwentyEight hD hMb hOr hCard h8e hE32 hE128 hA k2 k4 k5 k6) (le_max_left _ _)
  · have hB : 137089 ∈ S := hOr.resolve_left hA
    have hp : (137089 : ℕ).Prime := ((hS 137089).mp hB).1
    have hd : 137089 ∣ n := (dvd_pow_self 137089 (by norm_num)).trans ((hS 137089).mp hB).2.2
    have k1 := kill (v := 1) hn hSmall hp hd (r := 109) (by norm_num) (by norm_num) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by norm_num))
    have k2 := kill (v := 2) hn hSmall hp hd (r := 313) (by norm_num) (by norm_num) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by norm_num))
    have k4 := kill (v := 4) hn hSmall hp hd (r := 97) (by norm_num) (by norm_num) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by norm_num))
    have k7 := kill (v := 7) hn hSmall hp hd (r := 257) (by norm_num) (by norm_num) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by norm_num))
    norm_num at k1 k2 k4 k7
    exact le_trans (h2 n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour h31 hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191 h7933 hN7933sq hOneTwentyEight hD hMb hOr hCard h8e hE32 hE128 hA hB k1 k2 k4 k7) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1
