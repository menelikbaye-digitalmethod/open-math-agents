import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1

/-! Exponent sieve on the repeated prime 126943. Write its exponent e = 2^v * m with m odd.
Then 1 + 126943^(2^v) divides 1 + 126943^e, which divides 2n by the unitary balance product.
A prime r < 25000 dividing n is simple (every prime of S is at least 25000), so it must be on
the list of allowed simple primes. For v = 1, 2, 4, 8 the unlisted primes 17, 113, 97, 12289
divide 1 + 126943^(2^v), so these classes are impossible (proved in main). The classes v = 0,
v in 3, 5, 6, 7 and v >= 9 remain. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1.H2
-- Credit: @EmmettOsborne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H2_R1

open Finset

/-- The case of an odd exponent of 126943. -/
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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    126943 ^ 2 ∣ n →
    126943 ∈ S →
        (n.factorization 126943).factorization 2 = 0 →
    padicValNat 2 n ≤ A

/-- The cases v2(v_126943(n)) in 3, 5, 6, 7. -/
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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    126943 ^ 2 ∣ n →
    126943 ∈ S →
        ((n.factorization 126943).factorization 2 = 3 ∨ (n.factorization 126943).factorization 2 = 5 ∨
      (n.factorization 126943).factorization 2 = 6 ∨ (n.factorization 126943).factorization 2 = 7) →
    padicValNat 2 n ≤ A

/-- The case v2(v_126943(n)) at least 9. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    126943 ^ 2 ∣ n →
    126943 ∈ S →
        9 ≤ (n.factorization 126943).factorization 2 →
    padicValNat 2 n ≤ A

theorem shift_dvd_of_odd (x v m : ℕ) (hm : Odd m) :
    x ^ (2 ^ v) + 1 ∣ x ^ (2 ^ v * m) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (x ^ (2 ^ v)) 1 hm
  rw [one_pow, ← pow_mul] at h
  exact h

theorem prime_126943 : Nat.Prime 126943 := by norm_num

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

theorem v_cases (v : ℕ) :
    v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 8 ∨ v = 0 ∨ (v = 3 ∨ v = 5 ∨ v = 6 ∨ v = 7) ∨ 9 ≤ v := by
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3'⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour h31 h223 h607
      h3967 h64 hMassLo hMassHi h25000 h8191 hN7933 h16381 hN19423 h126943 hSmall hSq hMem
  have hpos : 0 < n := hn.2
  have hex : ∀ r : ℕ, r.Prime → r < 25000 → r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 7 → r ≠ 19 →
      r ≠ 31 → r ≠ 223 → r ≠ 607 → r ≠ 3967 → r ≠ 8191 → r ≠ 16381 →
      ¬ r ∣ 126943 ^ (2 ^ (n.factorization 126943).factorization 2) + 1 := by
    intro r hr hlt e2 e3 e5 e7 e19 e31 e223 e607 e3967 e8191 e16381 hd
    have hrn : r ∣ n := dvd_of_shift (p := 126943) hn prime_126943 h126943 hr e2 hd
    have hnsq : ¬ r ^ 2 ∣ n := by
      intro hsq
      have hrS : r ∈ S := (hS r).mpr ⟨hr, e2, hsq⟩
      have := h25000 r hrS
      exact absurd hlt (not_lt.mpr this)
    rcases hSmall r hr hrn hnsq (lt_trans hlt (by norm_num)) with
      h | h | h | h | h | h | h | h | h | h | h
    exacts [e2 h, e3 h, e5 h, e7 h, e19 h, e31 h, e223 h, e607 h, e3967 h, e8191 h, e16381 h]
  have k17 : 17 ∣ 126943 ^ (2 ^ 1) + 1 := Nat.dvd_of_mod_eq_zero (by norm_num)
  have k113 : 113 ∣ 126943 ^ (2 ^ 2) + 1 := Nat.dvd_of_mod_eq_zero (by norm_num)
  have k97 : 97 ∣ 126943 ^ (2 ^ 4) + 1 := Nat.dvd_of_mod_eq_zero (by norm_num)
  have k12289 : 12289 ∣ 126943 ^ (2 ^ 8) + 1 := Nat.dvd_of_mod_eq_zero (by norm_num)
  rcases v_cases ((n.factorization 126943).factorization 2) with hv' | hv' | hv' | hv' | hv' | hv' | hv'
  · exact (hex 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hv']; exact k17)).elim
  · exact (hex 113 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hv']; exact k113)).elim
  · exact (hex 97 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hv']; exact k97)).elim
  · exact (hex 12289 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hv']; exact k12289)).elim
  · exact le_trans (h1 n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour h31 h223 h607
      h3967 h64 hMassLo hMassHi h25000 h8191 hN7933 h16381 hN19423 h126943 hSmall hSq hMem hv') (le_max_left _ _)
  · exact le_trans (h2 n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour h31 h223 h607
      h3967 h64 hMassLo hMassHi h25000 h8191 hN7933 h16381 hN19423 h126943 hSmall hSq hMem hv')
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (h3' n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour h31 h223 h607
      h3967 h64 hMassLo hMassHi h25000 h8191 hN7933 h16381 hN19423 h126943 hSmall hSq hMem hv')
      (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H2_R1
