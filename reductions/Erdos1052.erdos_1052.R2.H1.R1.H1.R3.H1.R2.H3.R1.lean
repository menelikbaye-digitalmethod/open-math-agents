import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2
import Mathlib

/-!
# 2-adic Trichotomy, Squarefree-Seed Elimination, and Mod-8 Filter for Seed Repeated Part

For `Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1.R2.H3`, let `a = n.factorization 2`, `z = 2 ^ a + 1`,
and `F = z.primeFactors.filter (fun p => z.factorization p ≠ 1)`:
- If `F = ∅`, the target product equals `1`, handled directly without hypothesis.
- Since `4 ≤ S.card`, `n ∉ {6, 60, 90}`, boosting `3 ≤ a` to `4 ≤ a`.
- Splitting on `a mod 4`:
  - `H1`: `Odd a` (`5 ≤ a`), forcing `3 ∣ z` and hence `3 ∣ n`.
  - `H2`: `a % 4 = 2` (`6 ≤ a`), forcing `5 ∣ z` (`5 ∣ n`) and `¬ 3 ∣ z`.
  - `H3`: `4 ∣ a`, forcing `orderOf (2 ^ (a / 4) : ZMod p) = 8` and hence `p % 8 = 1`
    for every prime `p ∈ z.primeFactors`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R2 (small_two_exponent)

private lemma primeFactors_subset_235 {n : ℕ} (h : n = 6 ∨ n = 60 ∨ n = 90) :
    n.primeFactors ⊆ ({2, 3, 5} : Finset ℕ) := by
  intro p hp
  obtain ⟨hp', hd, -⟩ := Nat.mem_primeFactors.mp hp
  have hd30 : p ∣ 2 * (3 * 5) := by
    rcases h with rfl | rfl | rfl
    · exact hd.trans (by norm_num : 6 ∣ 2 * (3 * 5))
    · have h1 : p ∣ (2 * 2) * (3 * 5) := hd
      rcases hp'.dvd_mul.mp h1 with h2 | h35
      · exact (hp'.dvd_mul.mp h2).elim (fun h => h.mul_right _) (fun h => h.mul_right _)
      · exact h35.mul_left 2
    · have h1 : p ∣ 2 * ((3 * 3) * 5) := hd
      rcases hp'.dvd_mul.mp h1 with h2 | h45
      · exact h2.mul_right _
      · rcases hp'.dvd_mul.mp h45 with h9 | h5
        · exact ((hp'.dvd_mul.mp h9).elim (fun h => h.mul_right _) (fun h => h.mul_right _)).mul_left 2
        · exact (h5.mul_left 3).mul_left 2
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hp'.dvd_mul.mp hd30 with h2 | h35
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp' (by norm_num)).mp h2)
  · rcases hp'.dvd_mul.mp h35 with h3 | h5
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp' (by norm_num)).mp h3))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp' (by norm_num)).mp h5))

private lemma card_simple_lt_four_of_small {n : ℕ} (h : n = 6 ∨ n = 60 ∨ n = 90) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card < 4 := by
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆
      ({2, 3, 5} : Finset ℕ) := (Finset.filter_subset _ _).trans (primeFactors_subset_235 h)
  have hcard : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
  have hle := Finset.card_le_card hsub
  omega

private lemma dvd_3_of_odd {a : ℕ} (ha : Odd a) : 3 ∣ 2 ^ a + 1 := by
  simpa using ha.nat_add_dvd_pow_add_pow 2 1

private lemma dvd_5_of_mod4_eq_2 {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  have hdiv := Nat.div_add_mod a 4
  rw [ha] at hdiv
  have hq : a = 2 * (2 * (a / 4) + 1) := by linarith
  rw [hq, pow_mul]
  have hodd : Odd (2 * (a / 4) + 1) := ⟨a / 4, rfl⟩
  simpa using hodd.nat_add_dvd_pow_add_pow 4 1

private lemma not_dvd_3_of_even {a : ℕ} (ha : Even a) : ¬ 3 ∣ 2 ^ a + 1 := by
  obtain ⟨k, hk⟩ := ha
  rw [hk, ← two_mul, pow_mul, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  norm_num

private lemma mod_eight_eq_one_of_dvd_pow4 {a p : ℕ} (ha : 4 ≤ a) (h4 : 4 ∣ a) (hp : p.Prime)
    (hd : p ∣ 2 ^ a + 1) : p % 8 = 1 := by
  have ha0 : a ≠ 0 := by omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hd
    norm_num at h1
  obtain ⟨k, hk⟩ := h4
  have : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := ((2 ^ k : ℕ) : ZMod p)
  have hx4 : x ^ 4 = -1 := by
    have hz : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    have hpow : x ^ 4 = (2 : ZMod p) ^ a := by
      dsimp [x]
      push_cast
      rw [← pow_mul, hk, mul_comm]
    rw [hpow]
    linear_combination hz
  have hneg_ne : (-1 : ZMod p) ≠ 1 := by
    intro heq
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -heq
    have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2p)
  have hx_ne : x ^ (2 ^ 2) ≠ 1 := by
    change x ^ 4 ≠ 1
    rw [hx4]
    exact hneg_ne
  have hx_eq : x ^ (2 ^ (2 + 1)) = 1 := by
    change x ^ 8 = 1
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hx4]
    norm_num
  have hord : orderOf x = 2 ^ (2 + 1) := orderOf_eq_prime_pow hx_ne hx_eq
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hx_eq
    exact zero_ne_one hx_eq
  have hd8 : 8 ∣ p - 1 := by
    have h := ZMod.orderOf_dvd_card_sub_one hx0
    rw [hord] at h
    exact h
  have hp2le := hp.two_le
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let z := 2 ^ n.factorization 2 + 1
    4 ≤ S.card → 5 ≤ n.factorization 2 → Odd (n.factorization 2) → 3 ∣ n →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    z.primeFactors ⊆ n.primeFactors.erase 2 →
    (∀ p ∈ z.primeFactors, z.factorization p ≠ 1 → p ^ 2 ∣ n) →
    (z.primeFactors.filter (fun p => z.factorization p ≠ 1)).Nonempty →
    (∏ p ∈ z.primeFactors.filter (fun p => z.factorization p ≠ 1), p ^ z.factorization p) ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let z := 2 ^ n.factorization 2 + 1
    4 ≤ S.card → 6 ≤ n.factorization 2 → n.factorization 2 % 4 = 2 → 5 ∣ n → ¬ 3 ∣ z →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    z.primeFactors ⊆ n.primeFactors.erase 2 →
    (∀ p ∈ z.primeFactors, z.factorization p ≠ 1 → p ^ 2 ∣ n) →
    (z.primeFactors.filter (fun p => z.factorization p ≠ 1)).Nonempty →
    (∏ p ∈ z.primeFactors.filter (fun p => z.factorization p ≠ 1), p ^ z.factorization p) ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let z := 2 ^ n.factorization 2 + 1
    4 ≤ S.card → 4 ≤ n.factorization 2 → 4 ∣ n.factorization 2 →
    (∀ p ∈ z.primeFactors, p % 8 = 1) →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    z.primeFactors ⊆ n.primeFactors.erase 2 →
    (∀ p ∈ z.primeFactors, z.factorization p ≠ 1 → p ^ 2 ∣ n) →
    (z.primeFactors.filter (fun p => z.factorization p ≠ 1)).Nonempty →
    (∏ p ∈ z.primeFactors.filter (fun p => z.factorization p ≠ 1), p ^ z.factorization p) ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max 1 (max A1 (max A2 A3)), fun n hn => ?_⟩
  dsimp only
  intro hS ha3 hsum2 hsub hsq
  set z := 2 ^ n.factorization 2 + 1
  set F := z.primeFactors.filter (fun p => z.factorization p ≠ 1)
  by_cases hF : F.Nonempty
  · have ha4 : 4 ≤ n.factorization 2 := by
      by_contra hlt
      have hsm := small_two_exponent hn (by omega)
      have := card_simple_lt_four_of_small hsm
      omega
    rcases Nat.even_or_odd (n.factorization 2) with heven | hodd
    · have hmod4 : n.factorization 2 % 4 = 2 ∨ 4 ∣ n.factorization 2 := by
        obtain ⟨k, hk⟩ := heven
        omega
      rcases hmod4 with h42 | h4dvd
      · have ha6 : 6 ≤ n.factorization 2 := by omega
        have h5z : 5 ∣ z := dvd_5_of_mod4_eq_2 h42
        have h5mem : 5 ∈ z.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨by norm_num, h5z, Nat.succ_ne_zero _⟩
        have h5n : 5 ∣ n := (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (hsub h5mem))).2.1
        have hnot3z : ¬ 3 ∣ z := not_dvd_3_of_even heven
        exact (hA2 n hn hS ha6 h42 h5n hnot3z hsum2 hsub hsq hF).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      · have hmod8 : ∀ p ∈ z.primeFactors, p % 8 = 1 := fun p hp => by
          obtain ⟨hpr, hpd, -⟩ := Nat.mem_primeFactors.mp hp
          exact mod_eight_eq_one_of_dvd_pow4 ha4 h4dvd hpr hpd
        exact (hA3 n hn hS ha4 h4dvd hmod8 hsum2 hsub hsq hF).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · have ha5 : 5 ≤ n.factorization 2 := by
        obtain ⟨k, hk⟩ := hodd
        omega
      have h3z : 3 ∣ z := dvd_3_of_odd hodd
      have h3mem : 3 ∈ z.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by norm_num, h3z, Nat.succ_ne_zero _⟩
      have h3n : 3 ∣ n := (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (hsub h3mem))).2.1
      exact (hA1 n hn hS ha5 hodd h3n hsum2 hsub hsq hF).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.prod_empty]
    exact le_max_left _ _

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2_H3_R1
