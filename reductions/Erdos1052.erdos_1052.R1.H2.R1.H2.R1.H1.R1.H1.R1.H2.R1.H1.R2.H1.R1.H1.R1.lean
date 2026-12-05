import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1

/-! Exponent sieve on the repeated primes 414721 and 44479210368001 (both in S, and with
65537 they are the three prime factors of 2^80 + 1). If the exponent e of z satisfies
e = 128 (mod 256) then e = 128 * m with m odd, so 1 + z^128 divides 1 + z^e, which divides 2n
by the unitary balance product. The prime 257 divides both 1 + 414721^128 and
1 + 44479210368001^128 and is not an allowed prime below 5057, so e = 128 (mod 256) is
impossible for both (proved in main). With the given conditions the exponent of 414721 is then
4 (mod 8) or divisible by 256. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R1.H1
-- Credit: @EmmettOsborne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1

open Finset

/-- The case v_414721(n) = 4 (mod 8). -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    5 ∣ padicValNat 2 n → 414721 ∈ S → 4 ∣ n.factorization 414721 →
    n.factorization 414721 % 16 ≠ 8 → n.factorization 414721 % 32 ≠ 16 →
    n.factorization 414721 % 64 ≠ 32 → n.factorization 414721 % 128 ≠ 64 →
    44479210368001 ∈ S → Even (n.factorization 44479210368001) →
    n.factorization 44479210368001 % 16 ≠ 8 → n.factorization 44479210368001 % 32 ≠ 16 →
    3 ≤ S.card →
        n.factorization 44479210368001 % 256 ≠ 128 → n.factorization 414721 % 8 = 4 →
    padicValNat 2 n ≤ A

/-- The case 256 divides v_414721(n). -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    5 ∣ padicValNat 2 n → 414721 ∈ S → 4 ∣ n.factorization 414721 →
    n.factorization 414721 % 16 ≠ 8 → n.factorization 414721 % 32 ≠ 16 →
    n.factorization 414721 % 64 ≠ 32 → n.factorization 414721 % 128 ≠ 64 →
    44479210368001 ∈ S → Even (n.factorization 44479210368001) →
    n.factorization 44479210368001 % 16 ≠ 8 → n.factorization 44479210368001 % 32 ≠ 16 →
    3 ≤ S.card →
        n.factorization 44479210368001 % 256 ≠ 128 → 256 ∣ n.factorization 414721 →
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

theorem not_257_dvd (n : ℕ) (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) :
    ¬ 257 ∣ n := by
  intro h
  rcases hSmall 257 (by norm_num) h (by norm_num) with h | h | h | h | h | h | h | h | h <;>
    norm_num at h

theorem e_cases (e : ℕ) (h4 : 4 ∣ e) (h16 : e % 16 ≠ 8) (h32 : e % 32 ≠ 16) (h64 : e % 64 ≠ 32)
    (h128 : e % 128 ≠ 64) : e % 256 = 128 ∨ e % 8 = 4 ∨ 256 ∣ e := by
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour h31 hSmall
      h223 h607 h3967 h80 hMassHi h25000 h8191 hN8191sq hThirtyTwo hD1 hM65537 h16e hE64 hE128
      h5a hM414721 h4e hF16 hF32 hF64 hF128 hMbig hEvenBig hB16 hB32 hCard3
  have h257 := not_257_dvd n hSmall
  have hpA : (414721 : ℕ).Prime := ((hS 414721).mp hM414721).1
  have hpB : (44479210368001 : ℕ).Prime := ((hS 44479210368001).mp hMbig).1
  have hdA : 414721 ∣ n := (dvd_pow_self 414721 (by norm_num)).trans ((hS 414721).mp hM414721).2.2
  have hdB : 44479210368001 ∣ n :=
    (dvd_pow_self 44479210368001 (by norm_num)).trans ((hS 44479210368001).mp hMbig).2.2
  have kA : 257 ∣ 414721 ^ (2 ^ 7) + 1 := Nat.dvd_of_mod_eq_zero (by norm_num)
  have kB : 257 ∣ 44479210368001 ^ (2 ^ 7) + 1 := Nat.dvd_of_mod_eq_zero (by norm_num)
  have hBig7 : n.factorization 44479210368001 % 256 ≠ 128 := by
    intro hm
    have hm' : n.factorization 44479210368001 % (2 * 2 ^ 7) = 2 ^ 7 := by norm_num; exact hm
    exact h257 (dvd_of_shift_mod hn hpB hdB hm' (by norm_num) (by norm_num) kB)
  rcases e_cases (n.factorization 414721) h4e hF16 hF32 hF64 hF128 with hc | hc | hc
  · have hm' : n.factorization 414721 % (2 * 2 ^ 7) = 2 ^ 7 := by norm_num; exact hc
    exact (h257 (dvd_of_shift_mod hn hpA hdA hm' (by norm_num) (by norm_num) kA)).elim
  · exact le_trans (h1 n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour h31 hSmall
      h223 h607 h3967 h80 hMassHi h25000 h8191 hN8191sq hThirtyTwo hD1 hM65537 h16e hE64 hE128
      h5a hM414721 h4e hF16 hF32 hF64 hF128 hMbig hEvenBig hB16 hB32 hCard3 hBig7 hc) (le_max_left _ _)
  · exact le_trans (h2 n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour h31 hSmall
      h223 h607 h3967 h80 hMassHi h25000 h8191 hN8191sq hThirtyTwo hD1 hM65537 h16e hE64 hE128
      h5a hM414721 h4e hF16 hF32 hF64 hF128 hMbig hEvenBig hB16 hB32 hCard3 hBig7 hc) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1
