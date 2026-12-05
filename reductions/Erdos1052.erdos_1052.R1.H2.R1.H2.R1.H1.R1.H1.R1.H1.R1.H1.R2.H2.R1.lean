import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2

/-! Exponent sieve on the forced repeated prime 5304641. Its exponent e is even; write
e = 2^v * m with m odd. Then 1 + 5304641^(2^v) divides 1 + 5304641^e, which divides 2n by the
unitary balance product. For v = 1, 3, 5, 7 the primes 53, 17, 449, 257 divide 1 + 5304641^(2^v);
all are below 2100 and are excluded, so these classes are impossible (proved in main). The
classes v = 2, 4, 6 (no prime below 2100 divides 1 + 5304641^(2^v)) and v >= 8 remain. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2
-- Credit: @EmmettOsborne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1

open Finset

/-- The case v2(v_5304641(n)) in 2, 4, 6. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    ¬ 5 ∣ padicValNat 2 n → 11 ∣ padicValNat 2 n →
    5304641 ^ 2 ∣ n → Even (n.factorization 5304641) → 3 ≤ S.card →
        ((n.factorization 5304641).factorization 2 = 2 ∨
      (n.factorization 5304641).factorization 2 = 4 ∨
      (n.factorization 5304641).factorization 2 = 6) →
    padicValNat 2 n ≤ A

/-- The case v2(v_5304641(n)) at least 8. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    ¬ 5 ∣ padicValNat 2 n → 11 ∣ padicValNat 2 n →
    5304641 ^ 2 ∣ n → Even (n.factorization 5304641) → 3 ≤ S.card →
        8 ≤ (n.factorization 5304641).factorization 2 →
    padicValNat 2 n ≤ A

theorem shift_dvd_of_odd (x v m : ℕ) (hm : Odd m) :
    x ^ (2 ^ v) + 1 ∣ x ^ (2 ^ v * m) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (x ^ (2 ^ v)) 1 hm
  rw [one_pow, ← pow_mul] at h
  exact h

theorem prime_5304641 : Nat.Prime 5304641 := by norm_num

/-- If r is a prime dividing 1 + p^(2^v) where v = v2(v_p(n)) and p is a prime factor of a
unitary perfect n, then r divides n (for odd r). -/
theorem dvd_of_shift {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime)
    (hpn : p ∣ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrd : r ∣ p ^ (2 ^ (n.factorization p).factorization 2) + 1) : r ∣ n := by
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩
  set e := n.factorization p with he
  have he0 : e ≠ 0 := by
    have := (hp.dvd_iff_one_le_factorization hpos.ne').mp hpn
    omega
  have hodd : Odd (e / 2 ^ e.factorization 2) := by
    have hc := Nat.coprime_ordCompl Nat.prime_two he0
    exact Nat.odd_iff.mpr (by
      rcases Nat.even_or_odd (e / 2 ^ e.factorization 2) with h | h
      · exact absurd (Nat.Coprime.coprime_dvd_right (even_iff_two_dvd.mp h) hc)
          (by norm_num)
      · exact Nat.odd_iff.mp h)
  have hsplit : 2 ^ e.factorization 2 * (e / 2 ^ e.factorization 2) = e :=
    Nat.ordProj_mul_ordCompl_eq_self e 2
  have h1 : p ^ (2 ^ e.factorization 2) + 1 ∣ 1 + p ^ e := by
    have := shift_dvd_of_odd p (e.factorization 2) _ hodd
    rw [hsplit] at this
    rw [add_comm 1]
    exact this
  have h2 : 1 + p ^ e ∣ 2 * n := by
    rw [← hbal]
    exact dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hpf
  have h3 : r ∣ 2 * n := hrd.trans (h1.trans h2)
  exact ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left h3

theorem v_cases (v : ℕ) (hv : 1 ≤ v) :
    v = 1 ∨ v = 3 ∨ v = 5 ∨ v = 7 ∨ (v = 2 ∨ v = 4 ∨ v = 6) ∨ 8 ≤ v := by
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour h31 hSmall
    h223 h607 hFortyEight hMass hCard hThirtyTwo h65537 hNot3 hNot7 h16e hE65537 hNot5 h11
    hBig hEvenE hCard3
  have hpos : 0 < n := hn.2
  have hpn : 5304641 ∣ n := (dvd_pow_self 5304641 (by norm_num)).trans hBig
  have hex : ∀ r : ℕ, r.Prime → r < 2100 → r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 7 → r ≠ 19 →
      r ≠ 31 → r ≠ 223 → r ≠ 607 →
      ¬ r ∣ 5304641 ^ (2 ^ (n.factorization 5304641).factorization 2) + 1 := by
    intro r hr hlt h2 h3' h5' h7' h19' h31' h223' h607' hd
    have hrn : r ∣ n := dvd_of_shift (p := 5304641) hn prime_5304641 hpn hr h2 hd
    rcases hSmall r hr hrn hlt with h | h | h | h | h | h | h | h
    exacts [h2 h, h3' h, h5' h, h7' h, h19' h, h31' h, h223' h, h607' h]
  have he0 : n.factorization 5304641 ≠ 0 := by
    have := (prime_5304641.dvd_iff_one_le_factorization hpos.ne').mp hpn
    exact Nat.pos_iff_ne_zero.mp this
  have hv1 : 1 ≤ (n.factorization 5304641).factorization 2 := by
    rcases hEvenE with ⟨k, hk⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization he0).mp ⟨k, by rw [hk]; ring⟩
  have hcase := v_cases _ hv1
  have k53 : 53 ∣ 5304641 ^ (2 ^ 1) + 1 := Nat.dvd_of_mod_eq_zero (by norm_num)
  have k17 : 17 ∣ 5304641 ^ (2 ^ 3) + 1 := Nat.dvd_of_mod_eq_zero (by norm_num)
  have k449 : 449 ∣ 5304641 ^ (2 ^ 5) + 1 := Nat.dvd_of_mod_eq_zero (by norm_num)
  have k257 : 257 ∣ 5304641 ^ (2 ^ 7) + 1 := Nat.dvd_of_mod_eq_zero (by norm_num)
  rcases hcase with hv' | hv' | hv' | hv' | hv' | hv'
  · exact (hex 53 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hv']; exact k53)).elim
  · exact (hex 17 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hv']; exact k17)).elim
  · exact (hex 449 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hv']; exact k449)).elim
  · exact (hex 257 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hv']; exact k257)).elim
  · exact le_trans (h1 n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour
      h31 hSmall h223 h607 hFortyEight hMass hCard hThirtyTwo h65537 hNot3 hNot7 h16e hE65537
      hNot5 h11 hBig hEvenE hCard3 hv') (le_max_left _ _)
  · exact le_trans (h2 n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour
      h31 hSmall h223 h607 hFortyEight hMass hCard hThirtyTwo h65537 hNot3 hNot7 h16e hE65537
      hNot5 h11 hBig hEvenE hCard3 hv') (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1
