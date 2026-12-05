import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1
import Mathlib

/-!
# Exponent Boosts for 2478250459649 and 9113387193240421672340993

In `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.H3`, both
`p1 = 2478250459649` and `p2 = 9113387193240421672340993` belong to `S` with even
exponents `e1 = n.factorization p1` and `e2 = n.factorization p2`, while every prime
divisor of `n` below `152` lies in `{2, 3, 5, 7, 19, 31}` and every prime in `S` is at
least `128`.
- For `p2`: `5 ∣ p2^2 + 1` (colliding with `5 ∣ 1 + 19` since `5 ∉ S` and `19 ∉ S`),
  `17 ∣ p2^4 + 1`, and `97 ∣ p2^16 + 1` force `8 ∣ e2` and `e2 % 32 ≠ 16`.
- For `p1`: `17 ∣ p1^4 + 1` and `97 ∣ p1^8 + 1` exclude `e1 % 8 = 4` and `e1 % 16 = 8`,
  splitting the even exponent `e1` into `e1 % 4 = 2` (`H1`) and `16 ∣ e1` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

private lemma dvd_pow_add_one_of_odd {b k : ℕ} (hk : Odd k) :
    b + 1 ∣ b ^ k + 1 := by
  simpa using hk.nat_add_dvd_pow_add_pow b 1

private lemma dvd_one_add_pow_of_mod {b p d e : ℕ} (hp : p ∣ b ^ d + 1) (hmod : e % (2 * d) = d) :
    p ∣ 1 + b ^ e := by
  have hdiv := Nat.div_add_mod e (2 * d)
  rw [hmod] at hdiv
  have hq : e = d * (2 * (e / (2 * d)) + 1) := by linarith
  rw [hq, pow_mul, add_comm]
  exact hp.trans (dvd_pow_add_one_of_odd ⟨e / (2 * d), rfl⟩)

private lemma dvd_5_p2_sq : 5 ∣ 9113387193240421672340993 ^ 2 + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]

private lemma dvd_17_p2_pow4 : 17 ∣ 9113387193240421672340993 ^ 4 + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]

private lemma dvd_97_p2_pow16 : 97 ∣ 9113387193240421672340993 ^ 16 + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod,
    show (16 : ℕ) = 4 * 4 by rfl, pow_mul, Nat.pow_mod]
  norm_num

private lemma dvd_17_p1_pow4 : 17 ∣ 2478250459649 ^ 4 + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]

private lemma dvd_97_p1_pow8 : 97 ∣ 2478250459649 ^ 8 + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod,
    show (8 : ℕ) = 4 * 2 by rfl, pow_mul, Nat.pow_mod]
  norm_num

private lemma dvd4_of_even_ne2 {e : ℕ} (he : Even e) (hne : e % 4 ≠ 2) : 4 ∣ e := by
  obtain ⟨k, hk⟩ := he
  omega

private lemma mod8_of_dvd4_not8 {e : ℕ} (h4 : 4 ∣ e) (h8 : ¬ 8 ∣ e) : e % 8 = 4 := by
  omega

private lemma e1_split {e : ℕ} (he : Even e) (h8 : e % 8 ≠ 4) (h16 : e % 16 ≠ 8) :
    e % 4 = 2 ∨ 16 ∣ e := by
  obtain ⟨k, hk⟩ := he
  omega

private lemma eq_one_of_ge1_not_ge2 {k : ℕ} (h1 : 1 ≤ k) (h2 : ¬ 2 ≤ k) : k = 1 := by
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    n.factorization 65537 % 512 = 256 →
    2478250459649 ∈ S → 9113387193240421672340993 ∈ S →
    n.factorization 2478250459649 % 4 = 2 →
    8 ∣ n.factorization 9113387193240421672340993 →
    n.factorization 9113387193240421672340993 % 32 ≠ 16 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    n.factorization 65537 % 512 = 256 →
    2478250459649 ∈ S → 9113387193240421672340993 ∈ S →
    16 ∣ n.factorization 2478250459649 →
    8 ∣ n.factorization 9113387193240421672340993 →
    n.factorization 9113387193240421672340993 % 32 ≠ 16 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hgap h223
    hmod32 h65537 h512 hp1S hp2S he1 he2 => ?_⟩
  have hn0 : n ≠ 0 := (sum_udiv_of_isUnitaryPerfect h).1.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul h
  have hp1_data := (hS 2478250459649).mp hp1S
  have hp2_data := (hS 9113387193240421672340993).mp hp2S
  have hp1_n : 2478250459649 ∣ n := (dvd_pow_self _ (by norm_num : 2 ≠ 0)).trans hp1_data.2.2
  have hp2_n : 9113387193240421672340993 ∣ n :=
    (dvd_pow_self _ (by norm_num : 2 ≠ 0)).trans hp2_data.2.2
  have hp1_mem : 2478250459649 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp1_data.1, hp1_n, hn0⟩
  have hp2_mem : 9113387193240421672340993 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp2_data.1, hp2_n, hn0⟩
  have h19_mem : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h19, hn0⟩
  have h19_fac : n.factorization 19 = 1 := by
    have hge1 : 1 ≤ n.factorization 19 :=
      (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) hn0).mp h19
    have hlt2 : ¬ 2 ≤ n.factorization 19 := fun h2le => by
      have hsq19 : 19 ^ 2 ∣ n :=
        (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hn0).mpr h2le
      have := (hadm1 19 ((hS 19).mpr ⟨by norm_num, by norm_num, hsq19⟩)).1
      norm_num at this
    exact eq_one_of_ge1_not_ge2 hge1 hlt2
  have hd_p1 : 1 + 2478250459649 ^ n.factorization 2478250459649 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp1_mem
  have hd_p2 : 1 + 9113387193240421672340993 ^ n.factorization 9113387193240421672340993 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp2_mem
  have hd_pair : (1 + 19 ^ n.factorization 19) *
      (1 + 9113387193240421672340993 ^ n.factorization 9113387193240421672340993) ∣ 2 * n := by
    rw [← hprod]
    have hsub : ({19, 9113387193240421672340993} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h19_mem
      · exact hp2_mem
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
    rw [Finset.prod_pair (by norm_num : (19 : ℕ) ≠ 9113387193240421672340993)] at hd
    exact hd
  have hnot17 : ¬ 17 ∣ n := fun h17n => by
    rcases hgap 17 (by norm_num) h17n (by norm_num) with e | e | e | e | e | e <;> norm_num at e
  have hnot97 : ¬ 97 ∣ n := fun h97n => by
    rcases hgap 97 (by norm_num) h97n (by norm_num) with e | e | e | e | e | e <;> norm_num at e
  have hp2_not2 : n.factorization 9113387193240421672340993 % 4 ≠ 2 := by
    intro h2mod
    have h5_19 : 5 ∣ 1 + 19 ^ n.factorization 19 := by rw [h19_fac]; norm_num
    have h5_p2 : 5 ∣ 1 + 9113387193240421672340993 ^ n.factorization 9113387193240421672340993 :=
      dvd_one_add_pow_of_mod dvd_5_p2_sq h2mod
    have h25_2n : 5 ^ 2 ∣ 2 * n := by
      rw [sq]
      exact (mul_dvd_mul h5_19 h5_p2).trans hd_pair
    have h25_n : 5 ^ 2 ∣ n := (by norm_num : Nat.Coprime (5 ^ 2) 2).dvd_of_dvd_mul_left h25_2n
    have := (hadm1 5 ((hS 5).mpr ⟨by norm_num, by norm_num, h25_n⟩)).1
    norm_num at this
  have hp2_4 : 4 ∣ n.factorization 9113387193240421672340993 := dvd4_of_even_ne2 he2 hp2_not2
  have hp2_8 : 8 ∣ n.factorization 9113387193240421672340993 := by
    by_contra hnot8
    have h17_2n : 17 ∣ 2 * n :=
      (dvd_one_add_pow_of_mod dvd_17_p2_pow4 (mod8_of_dvd4_not8 hp2_4 hnot8)).trans hd_p2
    exact hnot17 ((by norm_num : Nat.Coprime 17 2).dvd_of_dvd_mul_left h17_2n)
  have hp2_not16 : n.factorization 9113387193240421672340993 % 32 ≠ 16 := by
    intro h16mod
    have h97_2n : 97 ∣ 2 * n := (dvd_one_add_pow_of_mod dvd_97_p2_pow16 h16mod).trans hd_p2
    exact hnot97 ((by norm_num : Nat.Coprime 97 2).dvd_of_dvd_mul_left h97_2n)
  have hp1_not4 : n.factorization 2478250459649 % 8 ≠ 4 := by
    intro h4mod
    have h17_2n : 17 ∣ 2 * n := (dvd_one_add_pow_of_mod dvd_17_p1_pow4 h4mod).trans hd_p1
    exact hnot17 ((by norm_num : Nat.Coprime 17 2).dvd_of_dvd_mul_left h17_2n)
  have hp1_not8 : n.factorization 2478250459649 % 16 ≠ 8 := by
    intro h8mod
    have h97_2n : 97 ∣ 2 * n := (dvd_one_add_pow_of_mod dvd_97_p1_pow8 h8mod).trans hd_p1
    exact hnot97 ((by norm_num : Nat.Coprime 97 2).dvd_of_dvd_mul_left h97_2n)
  rcases e1_split he1 hp1_not4 hp1_not8 with hmod4 | hd16
  · exact (hA1 n h hsq S hS hadm1 hadm2 h3 h5 h7 h19 hres h31 hgap h223 hmod32 h65537 h512
      hp1S hp2S hmod4 hp2_8 hp2_not16).trans (le_max_left _ _)
  · exact (hA2 n h hsq S hS hadm1 hadm2 h3 h5 h7 h19 hres h31 hgap h223 hmod32 h65537 h512
      hp1S hp2S hd16 hp2_8 hp2_not16).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R1
