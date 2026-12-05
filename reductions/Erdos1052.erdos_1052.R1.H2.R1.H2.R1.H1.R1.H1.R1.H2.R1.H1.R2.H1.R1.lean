import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R1 of step
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.
Credit: @survexman

Splits the v_2(a) = 4 branch (a % 32 = 16) by whether 5 divides a = v_2(n).
  * H1 (5 ∣ a, so a % 160 = 80): 2^80 + 1 = 65537 * 414721 * 44479210368001 divides 2^a + 1,
    so 414721 and 44479210368001 divide n. Unitary-component witnesses (11, 13, 17, 97, 449, 1153
    for 414721 and 61, 17, 2081 for 44479210368001) force both into S, with 4 ∣ e(414721),
    e(414721) % 16, 32, 64, 128 avoiding 8, 16, 32, 64, Even e(44479210368001),
    e(44479210368001) % 16 ≠ 8, % 32 ≠ 16, and 3 ≤ S.card.
  * H2 (¬ 5 ∣ a).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1

namespace E1052R2H1R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.Erdos1052H2H1R2

theorem prime_6096383 : Nat.Prime 6096383 := by norm_num

theorem prime_44479210368001 : Nat.Prime 44479210368001 := by
  refine lucas_primality 44479210368001 (13 : ZMod 44479210368001) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 44479210368001) (a := 13) (e := 44479210368000)
      [true, false, true, false, false, false, false, true, true, true, false, true, false, false, false, false, false, true, true, true, true, true, true, false, false, false, true, false, false, false, true, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false]
      (by decide) (by decide)
  · have e : 44479210368001 - 1 = 2 ^ 10 * (3 * (5 ^ 3 * (19 * 6096383))) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)]
      exact zmod_pow_ne_one_bits (p := 44479210368001) (a := 13) (e := 22239605184000)
        [true, false, true, false, false, false, false, true, true, true, false, true, false, false, false, false, false, true, true, true, true, true, true, false, false, false, true, false, false, false, true, false, true, false, true, true, false, false, false, false, false, false, false, false, false]
        (by decide) (by decide)
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
        exact zmod_pow_ne_one_bits (p := 44479210368001) (a := 13) (e := 14826403456000)
          [true, true, false, true, false, true, true, true, true, true, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false]
          (by decide) (by decide)
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h3)]
          exact zmod_pow_ne_one_bits (p := 44479210368001) (a := 13) (e := 8895842073600)
            [true, false, false, false, false, false, false, true, false, true, true, true, false, false, true, true, true, false, false, true, true, false, false, false, false, false, false, true, true, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false]
            (by decide) (by decide)
        · rcases hq.dvd_mul.mp h3 with h4 | h4
          · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4]
            exact zmod_pow_ne_one_bits (p := 44479210368001) (a := 13) (e := 2341011072000)
              [true, false, false, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, false, true, false, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false]
              (by decide) (by decide)
          · rw [(Nat.prime_dvd_prime_iff_eq hq prime_6096383).mp h4]
            exact zmod_pow_ne_one_bits (p := 44479210368001) (a := 13) (e := 7296000)
              [true, true, false, true, true, true, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false]
              (by decide) (by decide)

theorem two_le_of_odd_ne {e : ℕ} (hp : 0 < e) (h1 : e % (2 * 1) ≠ 1) : 2 ≤ e := by omega

theorem four_dvd_of_ne {e : ℕ} (h1 : e % (2 * 1) ≠ 1) (h2 : e % (2 * 2) ≠ 2) : 4 ∣ e := by omega

theorem even_of_ne {e : ℕ} (h1 : e % (2 * 1) ≠ 1) : Even e := Nat.even_iff.mpr (by omega)

theorem prime_414721 : Nat.Prime 414721 := by norm_num

theorem five_facts {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h2 : 2 ∣ n)
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967)
    (h32 : padicValNat 2 n % 32 = 16) (h5a : 5 ∣ padicValNat 2 n) :
    414721 ∈ S ∧ 4 ∣ n.factorization 414721 ∧ n.factorization 414721 % 16 ≠ 8 ∧
    n.factorization 414721 % 32 ≠ 16 ∧ n.factorization 414721 % 64 ≠ 32 ∧
    n.factorization 414721 % 128 ≠ 64 ∧
    44479210368001 ∈ S ∧ Even (n.factorization 44479210368001) ∧
    n.factorization 44479210368001 % 16 ≠ 8 ∧ n.factorization 44479210368001 % 32 ≠ 16 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hmod : n.factorization 2 % (2 * 80) = 80 := by rw [hfac]; omega
  have hd1 : 414721 ∣ 2 ^ n.factorization 2 + 1 :=
    lift_odd_dvd hmod (⟨2915034009887681537, by norm_num⟩ : 414721 ∣ 2 ^ 80 + 1)
  have hd2 : 44479210368001 ∣ 2 ^ n.factorization 2 + 1 :=
    lift_odd_dvd hmod (⟨27179570177, by norm_num⟩ : 44479210368001 ∣ 2 ^ 80 + 1)
  have hn1 : 414721 ∣ n := component_dvd h Nat.prime_two h2 prime_414721 (by decide) hd1
  have hn2 : 44479210368001 ∣ n := component_dvd h Nat.prime_two h2 prime_44479210368001 (by decide) hd2
  clear hd1 hd2 hmod hfac h32 h5a
  have a1 : n.factorization 414721 % (2 * 1) ≠ 1 :=
    not_mod_of_witness (d := 1) h prime_414721 hn1 (by norm_num : Nat.Prime 11)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 11) (b := 414721) (a := 1) (by decide)
        [true] (by decide) (by decide))
  have a2 : n.factorization 414721 % (2 * 2) ≠ 2 :=
    not_mod_of_witness (d := 2) h prime_414721 hn1 (by norm_num : Nat.Prime 13)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 13) (b := 414721) (a := 2) (by decide)
        [true, false] (by decide) (by decide))
  have a8 : n.factorization 414721 % (2 * 8) ≠ 8 :=
    not_mod_of_witness (d := 8) h prime_414721 hn1 (by norm_num : Nat.Prime 17)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 17) (b := 414721) (a := 8) (by decide)
        [true, false, false, false] (by decide) (by decide))
  have a16 : n.factorization 414721 % (2 * 16) ≠ 16 :=
    not_mod_of_witness (d := 16) h prime_414721 hn1 (by norm_num : Nat.Prime 97)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 97) (b := 414721) (a := 16) (by decide)
        [true, false, false, false, false] (by decide) (by decide))
  have a32 : n.factorization 414721 % (2 * 32) ≠ 32 :=
    not_mod_of_witness (d := 32) h prime_414721 hn1 (by norm_num : Nat.Prime 449)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 449) (b := 414721) (a := 32) (by decide)
        [true, false, false, false, false, false] (by decide) (by decide))
  have a64 : n.factorization 414721 % (2 * 64) ≠ 64 :=
    not_mod_of_witness (d := 64) h prime_414721 hn1 (by norm_num : Nat.Prime 1153)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 1153) (b := 414721) (a := 64) (by decide)
        [true, false, false, false, false, false, false] (by decide) (by decide))
  have b1 : n.factorization 44479210368001 % (2 * 1) ≠ 1 :=
    not_mod_of_witness (d := 1) h prime_44479210368001 hn2 (by norm_num : Nat.Prime 61)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 61) (b := 44479210368001) (a := 1) (by decide)
        [true] (by decide) (by decide))
  have b8 : n.factorization 44479210368001 % (2 * 8) ≠ 8 :=
    not_mod_of_witness (d := 8) h prime_44479210368001 hn2 (by norm_num : Nat.Prime 17)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 17) (b := 44479210368001) (a := 8) (by decide)
        [true, false, false, false] (by decide) (by decide))
  have b16 : n.factorization 44479210368001 % (2 * 16) ≠ 16 :=
    not_mod_of_witness (d := 16) h prime_44479210368001 hn2 (by norm_num : Nat.Prime 2081)
      (by decide) (by decide) (by decide) hall
      (dvd_pow_add_one_bits (p := 2081) (b := 44479210368001) (a := 16) (by decide)
        [true, false, false, false, false] (by decide) (by decide))
  have p1 : 0 < n.factorization 414721 := prime_414721.factorization_pos_of_dvd hn0 hn1
  have p2 : 0 < n.factorization 44479210368001 := prime_44479210368001.factorization_pos_of_dvd hn0 hn2
  have s1 : 414721 ∈ S := (hS 414721).mpr ⟨prime_414721, by decide,
    (prime_414721.pow_dvd_iff_le_factorization hn0).mpr (two_le_of_odd_ne p1 a1)⟩
  have s2 : 44479210368001 ∈ S := (hS 44479210368001).mpr ⟨prime_44479210368001, by decide,
    (prime_44479210368001.pow_dvd_iff_le_factorization hn0).mpr (two_le_of_odd_ne p2 b1)⟩
  exact ⟨s1, four_dvd_of_ne a1 a2, a8, a16, a32, a64, s2, even_of_ne b1, b8, b16⟩

end E1052R2H1R1

-- H1: 5 ∣ a; 414721 and 44479210368001 (factors of 2^80+1) forced into S with exponent constraints.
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
    padicValNat 2 n ≤ A

-- H2: ¬ 5 ∣ a.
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
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    ¬ 5 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hsq S hS hadm1 hadm2 h4d h3n h5n h7n h19n hres h16 h64 h31 hl
    h223 h607 h3967 h80 hthin hge25 h8191 hn8191 hm32 hda h65S h16e hne64 hne128 => ?_⟩
  by_cases h5a : 5 ∣ padicValNat 2 n
  · have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide) h80)
    obtain ⟨s1, e1, e2, e3, e4, e5, s2, f1, f2, f3⟩ :=
      E1052R2H1R1.five_facts h hS h2n hl hm32 h5a
    have hcard : 3 ≤ S.card := by
      have hsub : ({65537, 414721, 44479210368001} : Finset ℕ) ⊆ S := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      exact le_trans (by decide) (Finset.card_le_card hsub)
    exact (h1 n h hsq S hS hadm1 hadm2 h4d h3n h5n h7n h19n hres h16 h64 h31 hl
      h223 h607 h3967 h80 hthin hge25 h8191 hn8191 hm32 hda h65S h16e hne64 hne128
      h5a s1 e1 e2 e3 e4 e5 s2 f1 f2 f3 hcard).trans (le_max_left _ _)
  · exact (h2 n h hsq S hS hadm1 hadm2 h4d h3n h5n h7n h19n hres h16 h64 h31 hl
      h223 h607 h3967 h80 hthin hge25 h8191 hn8191 hm32 hda h65S h16e hne64 hne128
      h5a).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1
