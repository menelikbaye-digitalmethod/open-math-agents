import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1
import Mathlib

/-! Forced Fermat factors and excluded seed residues in the order-18 supplier branch. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1_H3_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1.RepeatedSourceCore

private theorem residue_seed {a d q : ℕ} (hr : a % (2*d) = d)
    (hcycle : (2:ℕ)^(2*d) ≡ 1 [MOD q]) (hm : 2^d + 1 ≡ 0 [MOD q]) :
    q ∣ 2^a + 1 := by
  have ha := Nat.mod_add_div a (2*d)
  rw [hr] at ha
  apply Nat.modEq_zero_iff_dvd.mp
  calc
    2^a+1 = 2^d*((2:ℕ)^(2*d))^(a/(2*d))+1 := by
      conv_lhs => rw [← ha, pow_add, pow_mul]
    _ ≡ 2^d*(1:ℕ)^(a/(2*d))+1 [MOD q] :=
      ((Nat.ModEq.refl (2^d)).mul (hcycle.pow _)).add (Nat.ModEq.refl 1)
    _ ≡ 0 [MOD q] := by simpa only [one_pow, mul_one] using hm

private theorem cycle_of_square {q d v : ℕ} (h : (2:ℕ)^d ≡ v [MOD q])
    (hs : v^2 ≡ 1 [MOD q]) : (2:ℕ)^(2*d) ≡ 1 [MOD q] := by
  rw [Nat.mul_comm 2 d, pow_mul]
  exact (h.pow 2).trans hs

private theorem prime_from_lucas_list (q : ℕ) (g : ZMod q) (fs : List (ℕ × ℕ))
    (hprod : (fs.map (fun rt => rt.1 ^ rt.2)).prod = q - 1)
    (hfull : g ^ (q - 1) = 1)
    (hparts : ∀ rt ∈ fs, rt.1.Prime ∧ g ^ ((q - 1) / rt.1) ≠ 1) : q.Prime := by
  apply lucas_primality q g hfull
  intro r hr hd
  rw [← hprod] at hd
  obtain ⟨_, hm, hd⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  obtain ⟨rt, ht, rfl⟩ := List.mem_map.mp hm
  have hrt := hparts rt ht
  have heq := (Nat.prime_dvd_prime_iff_eq hr hrt.1).mp (hr.dvd_of_dvd_pow hd)
  simpa [heq] using hrt.2

private theorem prime_65537 : Nat.Prime 65537 := by
  apply prime_from_lucas_list 65537 (3 : ZMod 65537) [(2, 16)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    subst rt
    refine ⟨by norm_num, ?_⟩
    reduce_mod_char
    decide

private theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  apply prime_from_lucas_list 67280421310721 (3 : ZMod 67280421310721) [(2, 8), (5, 1), (47, 1), (373, 1), (2998279, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, ?_⟩ <;> reduce_mod_char <;> decide

private theorem prime_52673 : Nat.Prime 52673 := by
  apply prime_from_lucas_list 52673 (3 : ZMod 52673) [(2, 6), (823, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide

private theorem prime_1896229 : Nat.Prime 1896229 := by
  apply prime_from_lucas_list 1896229 (2 : ZMod 1896229) [(2, 2), (3, 2), (52673, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_52673, ?_⟩
      reduce_mod_char
      decide

private theorem prime_18533742247 : Nat.Prime 18533742247 := by
  apply prime_from_lucas_list 18533742247 (6 : ZMod 18533742247) [(2, 1), (3, 3), (181, 1), (1896229, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_1896229, ?_⟩
      reduce_mod_char
      decide

private theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply prime_from_lucas_list 116503103764643 (2 : ZMod 116503103764643) [(2, 1), (7, 1), (449, 1), (18533742247, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_18533742247, ?_⟩
      reduce_mod_char
      decide

private theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply prime_from_lucas_list 59649589127497217 (3 : ZMod 59649589127497217) [(2, 9), (116503103764643, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_116503103764643, ?_⟩
      reduce_mod_char
      decide

private theorem prime_16747 : Nat.Prime 16747 := by
  apply prime_from_lucas_list 16747 (2 : ZMod 16747) [(2, 1), (3, 1), (2791, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide

private theorem prime_3853149761 : Nat.Prime 3853149761 := by
  apply prime_from_lucas_list 3853149761 (6 : ZMod 3853149761) [(2, 6), (5, 1), (719, 1), (16747, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_16747, ?_⟩
      reduce_mod_char
      decide

private theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  apply prime_from_lucas_list 1238926361552897 (3 : ZMod 1238926361552897) [(2, 11), (157, 1), (3853149761, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨by norm_num, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_3853149761, ?_⟩
      reduce_mod_char
      decide

theorem profile {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hl : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (ha : 16 ≤ padicValNat 2 n) (ha16 : 16 ∣ padicValNat 2 n)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hrest : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) :
    padicValNat 2 n % 64 ≠ 32 ∧
    padicValNat 2 n % 96 ≠ 48 ∧
    padicValNat 2 n % 224 ≠ 112 ∧
    padicValNat 2 n % 384 ≠ 192 ∧
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S ∧ Even (n.factorization 65537)) ∧
    (padicValNat 2 n % 128 = 64 → 67280421310721 ∈ S ∧ Even (n.factorization 67280421310721)) ∧
    (padicValNat 2 n % 256 = 128 → 59649589127497217 ∈ S ∧ Even (n.factorization 59649589127497217)) ∧
    (padicValNat 2 n % 512 = 256 → 1238926361552897 ∈ S ∧ Even (n.factorization 1238926361552897)) := by
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, hl z hz⟩
  have hNb := adm_ge_2100 hNS hprod
  have small {p : ℕ} (hp : p < 2100) : p ∉ S := big_notMem hNb hp
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → n.factorization p = 1 :=
    fun p hp hp2 hpS => factorization_eq_one_of_notMem hn.2 hS
      (Nat.prime_of_mem_primeFactors hp) hp2 (Nat.dvd_of_mem_primeFactors hp) hpS
  have hn2 : 2 ∣ n := by
    by_contra! h
    have hzero := padicValNat.eq_zero_of_not_dvd h
    omega
  obtain ⟨K,K',P,hP,hK,_,E,hmem⟩ := exists_balance hn hNS hprod hs hn2
  obtain ⟨child,seed,unique,_,_,nosquare,_,_⟩ := facts hP hK E
  have m5 : 5 ∈ P := (hmem 5).mpr ⟨by norm_num, by decide,h5, small (by decide)⟩
  have m19 : 19 ∈ P := (hmem 19).mpr ⟨by norm_num,by decide,h19,small (by decide)⟩
  have hhalf := (core_two_adic hP hNS hK E hNb m5 (dvd_trans (by decide) ha16)).2
  have hx193 : padicValNat 2 n % 96 ≠ 48 := by
    intro hh
    have hdiv : 193 ∣ 2^padicValNat 2 n + 1 :=
      residue_seed (d := 48) hh (by decide) (by decide)
    have h193 := seed 193 (by norm_num) (by decide) (small (by decide)) hdiv
    have h97 := child 97 (by norm_num) (by decide) (small (by decide)) 193 h193 (by decide)
    exact nosquare 7 (by norm_num) (by decide) (small (by decide)) 97 h97 (by decide)
  have hx449 : padicValNat 2 n % 224 ≠ 112 := by
    intro hh
    have hdiv : 449 ∣ 2^padicValNat 2 n + 1 :=
      residue_seed (d := 112) hh (by decide) (by decide)
    have h449 := seed 449 (by norm_num) (by decide) (small (by decide)) hdiv
    exact nosquare 3 (by norm_num) (by decide) (small (by decide)) 449 h449 (by decide)
  have hx769 : padicValNat 2 n % 384 ≠ 192 := by
    intro hh
    have hdiv : 769 ∣ 2^padicValNat 2 n + 1 :=
      residue_seed (d := 192) hh
        (cycle_of_square (v := 768) (by decide) (by decide)) (by decide)
    have h769 := seed 769 (by norm_num) (by decide) (small (by decide)) hdiv
    have heq := unique 5 (by norm_num) (by decide) (small (by decide)) 769 h769 19 m19
      (by decide) (by decide)
    omega
  have heven := (kernel_seed hn hS hl hprod ha).2
  have force {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hq5 : q ≠ 5)
      (hres : q % 3 = 2) (hdiv : q ∣ 2^padicValNat 2 n + 1) :
      q ∈ S ∧ Even (n.factorization q) := by
    have hqS : q ∈ S := by
      by_contra hno
      have hqd := ((hmem q).mp (seed q hq hq2 hno hdiv)).2.2.1
      have hqf := Nat.mem_primeFactors.mpr ⟨hq,hqd,hn.2.ne'⟩
      have hh := hrest q hqf hq2 hq3 hq5 hno
      omega
    exact ⟨hqS,heven q hqS hres⟩
  refine ⟨hhalf,hx193,hx449,hx769,?_,?_,?_,?_⟩
  · intro hh
    exact force prime_65537 (by decide) (by decide) (by decide) (by decide)
      (residue_seed (d := 16) hh (by decide) (by decide))
  · intro hh
    exact force prime_67280421310721 (by decide) (by decide) (by decide) (by decide)
      (residue_seed (d := 64) hh (by decide) (by decide))
  · intro hh
    exact force prime_59649589127497217 (by decide) (by decide) (by decide) (by decide)
      (residue_seed (d := 128) hh (by decide) (by decide))
  · intro hh
    exact force prime_1238926361552897 (by decide) (by decide) (by decide) (by decide)
      (residue_seed (d := 256) hh
        (cycle_of_square (v := 1238926361552896) (by decide) (by decide)) (by decide))




private theorem no_dvd_of_check {a b c period bad res : ℕ} (hp : 0 < period)
    (hb : b ∣ period) (hc : c ∣ period) (ha : a % b = res) (hn : a % period ≠ bad)
    (finite : ∀ r : Fin period, r.val % b = res → r.val ≠ bad → r.val % c ≠ 0) :
    ¬ c ∣ a := by
  intro h
  have h1 := Nat.mod_mod_of_dvd a hb
  have h2 := Nat.mod_mod_of_dvd a hc
  exact finite ⟨a % period, Nat.mod_lt _ hp⟩ (h1.trans ha) hn
    (h2.trans (Nat.dvd_iff_mod_eq_zero.mp h))

private theorem high_level {a : ℕ} (h16 : 16 ∣ a)
    (h4 : a % 32 ≠ 16) (h5 : a % 64 ≠ 32) (h6 : a % 128 ≠ 64) : 128 ∣ a := by
  have finite : ∀ r : Fin 128,
      r.val % 16 = 0 → r.val % 32 ≠ 16 → r.val % 64 ≠ 32 → r.val ≠ 64 → r.val = 0 := by
    decide +kernel
  exact Nat.dvd_iff_mod_eq_zero.mpr (finite ⟨a % 128, Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd a (by decide : 16 ∣ 128)).trans (Nat.dvd_iff_mod_eq_zero.mp h16))
    (by rwa [Nat.mod_mod_of_dvd a (by decide : 32 ∣ 128)])
    (by rwa [Nat.mod_mod_of_dvd a (by decide : 64 ∣ 128)]) h6)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    31 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 607 ∣ n →
    (∀ u ∈ S, ¬ 7 ∣ 1+u^n.factorization u) →
    ∀ z ∈ S, 19 ∣ 1+z^n.factorization z → ¬ 19^2 ∣ 1+z^n.factorization z →
    z % 3 = 1 → Odd (n.factorization z) → ¬ 19 ∣ n.factorization z →
    z % 19 ≠ 18 → z % 19 ≠ 8 → z % 19 ≠ 12 → 9 ∣ n.factorization z → padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    65537 ∈ S → Even (n.factorization 65537) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    31 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 607 ∣ n →
    (∀ u ∈ S, ¬ 7 ∣ 1+u^n.factorization u) →
    ∀ z ∈ S, 19 ∣ 1+z^n.factorization z → ¬ 19^2 ∣ 1+z^n.factorization z →
    z % 3 = 1 → Odd (n.factorization z) → ¬ 19 ∣ n.factorization z →
    z % 19 ≠ 18 → z % 19 ≠ 8 → z % 19 ≠ 12 → 9 ∣ n.factorization z → padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n →
    67280421310721 ∈ S → Even (n.factorization 67280421310721) → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    31 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 607 ∣ n →
    (∀ u ∈ S, ¬ 7 ∣ 1+u^n.factorization u) →
    ∀ z ∈ S, 19 ∣ 1+z^n.factorization z → ¬ 19^2 ∣ 1+z^n.factorization z →
    z % 3 = 1 → Odd (n.factorization z) → ¬ 19 ∣ n.factorization z →
    (∃ r ∈ S, r ≠ z ∧ r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2^padicValNat 2 n + 1) →
    z % 19 ≠ 18 → z % 19 ≠ 8 → z % 19 ≠ 12 → 9 ∣ n.factorization z → 128 ∣ padicValNat 2 n →
    (padicValNat 2 n % 256 = 128 → 59649589127497217 ∈ S ∧ Even (n.factorization 59649589127497217)) →
    (padicValNat 2 n % 512 = 256 → 1238926361552897 ∈ S ∧ Even (n.factorization 1238926361552897)) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1.H3 := by
  intro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hns S hS hl hp ha h16 h3 h5 h7 h19 h13 hrest h31 h223 h433 h607 hno7
    z hz hd19 hn361 hz3 hoe hne19 hr hn18 hn8 hn12 he9
  obtain ⟨hna32,hna48,hna112,hna192,hF4,hF6,hF7,hF8⟩ :=
    profile hn hS hl hp ha h16 h5 h19 hrest
  by_cases ht4 : padicValNat 2 n % 32 = 16
  · obtain ⟨hq,he⟩ := hF4 ht4
    have no3 : ¬ 3 ∣ padicValNat 2 n :=
      no_dvd_of_check (by decide) (by decide) (by decide) ht4 hna48 (by decide +kernel)
    have no7 : ¬ 7 ∣ padicValNat 2 n :=
      no_dvd_of_check (by decide) (by decide) (by decide) ht4 hna112 (by decide +kernel)
    exact (hA n hn hns S hS hl hp ha h16 h3 h5 h7 h19 h13 hrest h31 h223 h433 h607 hno7
      z hz hd19 hn361 hz3 hoe hne19 hn18 hn8 hn12 he9 ht4 no3 no7 hq he).trans (le_max_left _ _)
  by_cases ht6 : padicValNat 2 n % 128 = 64
  · obtain ⟨hq,he⟩ := hF6 ht6
    have no3 : ¬ 3 ∣ padicValNat 2 n :=
      no_dvd_of_check (by decide) (by decide) (by decide) ht6 hna192 (by decide +kernel)
    exact (hB n hn hns S hS hl hp ha h16 h3 h5 h7 h19 h13 hrest h31 h223 h433 h607 hno7
      z hz hd19 hn361 hz3 hoe hne19 hn18 hn8 hn12 he9 ht6 no3 hq he).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hh := high_level h16 ht4 hna32 ht6
  exact (hC n hn hns S hS hl hp ha h16 h3 h5 h7 h19 h13 hrest h31 h223 h433 h607 hno7
    z hz hd19 hn361 hz3 hoe hne19 hr hn18 hn8 hn12 he9 hh hF7 hF8).trans
    ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1_H3_R1
