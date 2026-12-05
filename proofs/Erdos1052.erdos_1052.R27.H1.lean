import OMAReductions.R_Erdos1052_erdos_1052_R27
import Mathlib

-- Step Erdos1052.erdos_1052.R27.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R27

/-!
For an odd prime `p` and exponent `e`: if `e` is even then `p ^ e ≡ 1 (mod 8)`, if `e` is odd
then `p ^ e ≡ p (mod 8)`, and if `p ≡ 1 (mod 4)` then `p ^ e ≡ 1 (mod 4)`. Hence the `2`-adic
valuation of `1 + p ^ e` is `1` on the first class, `2` on the second and at least `3` on the
third. The three classes partition the odd prime factors, and the valuation at `2` of the
product `∏ (1 + p ^ e) = 2 n` is `v_2(n) + 1`, the factor at `p = 2` being odd.
-/

namespace OMAE1052R27H1

lemma v2_eq (x k : ℕ) (hx : x ≠ 0) (h1 : 2 ^ k ∣ x) (h2 : ¬ 2 ^ (k + 1) ∣ x) :
    x.factorization 2 = k := by
  have a := (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp h1
  have b : ¬ k + 1 ≤ x.factorization 2 := fun h =>
    h2 ((Nat.prime_two.pow_dvd_iff_le_factorization hx).mpr h)
  omega

lemma sq_mod8 (p : ℕ) (hp : p % 2 = 1) : p ^ 2 % 8 = 1 := by
  have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases this with h | h | h | h <;> rw [Nat.pow_mod, h]

lemma pow_mod8_even (p e : ℕ) (hp : p % 2 = 1) (he : e % 2 = 0) : p ^ e % 8 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
  rw [pow_mul, Nat.pow_mod, sq_mod8 p hp, one_pow, Nat.one_mod]

lemma pow_mod8_odd (p e : ℕ) (hp : p % 2 = 1) (he : e % 2 = 1) : p ^ e % 8 = p % 8 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
  rw [pow_succ, Nat.mul_mod, pow_mod8_even p (2 * k) hp (by omega), one_mul, Nat.mod_mod]

lemma pow_mod4 (p e : ℕ) (hp : p % 4 = 1) : p ^ e % 4 = 1 := by
  rw [Nat.pow_mod, hp, one_pow, Nat.one_mod]

lemma v2_class (p e : ℕ) (hp : p % 2 = 1) :
    ((e % 2 = 0 ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1) ∧
    ((e % 2 = 1 ∧ p % 8 = 3) → (1 + p ^ e).factorization 2 = 2) ∧
    ((e % 2 = 1 ∧ p % 8 = 7) → 3 ≤ (1 + p ^ e).factorization 2) := by
  have hx : 1 + p ^ e ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hm : (1 + p ^ e) % 4 = 2 := by
      rcases h with h | h
      · have := pow_mod8_even p e hp h; omega
      · have := pow_mod4 p e h; omega
    apply v2_eq _ 1 hx
    · norm_num; omega
    · norm_num; omega
  · rintro ⟨he, h8⟩
    have := pow_mod8_odd p e hp he
    have hm : (1 + p ^ e) % 8 = 4 := by omega
    apply v2_eq _ 2 hx
    · norm_num; omega
    · norm_num; omega
  · rintro ⟨he, h8⟩
    have := pow_mod8_odd p e hp he
    have hm : (1 + p ^ e) % 8 = 0 := by omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp (by norm_num; omega)

end OMAE1052R27H1

open OMAE1052R27H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R27.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R27.H1
  intro n hn ha hprod
  have hn0 : n ≠ 0 := by omega
  have hodd : ∀ p ∈ n.primeFactors.erase 2, p % 2 = 1 := by
    intro p hp
    have h1 := Finset.mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors h1.2
    exact Nat.odd_iff.mp (hpr.odd_of_ne_two h1.1)
  have hcls := fun p hp => v2_class p (n.factorization p) (hodd p hp)
  have hpt : ∀ g : ℕ → ℕ, ∑ p ∈ n.primeFactors.erase 2, g p =
      ∑ p ∈ (n.primeFactors.erase 2).filter
        (fun p => Even (n.factorization p) ∨ p % 4 = 1), g p +
      ∑ p ∈ (n.primeFactors.erase 2).filter
        (fun p => Odd (n.factorization p) ∧ p % 8 = 3), g p +
      ∑ p ∈ (n.primeFactors.erase 2).filter
        (fun p => Odd (n.factorization p) ∧ p % 8 = 7), g p := by
    intro g
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have := hodd p hp
    simp only [Nat.even_iff, Nat.odd_iff]
    split_ifs <;> omega
  have hcard := hpt (fun _ => 1)
  simp only [← Finset.card_eq_sum_ones] at hcard
  have hP1 : ∀ p ∈ (n.primeFactors.erase 2).filter
      (fun p => Even (n.factorization p) ∨ p % 4 = 1),
      (1 + p ^ n.factorization p).factorization 2 = 1 := by
    intro p hp
    obtain ⟨hpS, hP⟩ := Finset.mem_filter.mp hp
    rw [Nat.even_iff] at hP
    exact (hcls p hpS).1 hP
  have hP2 : ∀ p ∈ (n.primeFactors.erase 2).filter
      (fun p => Odd (n.factorization p) ∧ p % 8 = 3),
      (1 + p ^ n.factorization p).factorization 2 = 2 := by
    intro p hp
    obtain ⟨hpS, hP⟩ := Finset.mem_filter.mp hp
    rw [Nat.odd_iff] at hP
    exact (hcls p hpS).2.1 hP
  have hP3 : ∀ p ∈ (n.primeFactors.erase 2).filter
      (fun p => Odd (n.factorization p) ∧ p % 8 = 7),
      3 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hpS, hP⟩ := Finset.mem_filter.mp hp
    rw [Nat.odd_iff] at hP
    exact (hcls p hpS).2.2 hP
  have h2dvd : 2 ∣ n := by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr ha
    simpa using this
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hfac : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  rw [hprod, ← Finset.add_sum_erase _ _ h2mem] at hfac
  have h2n : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
    ring
  have hf2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    omega
  rw [h2n, hf2, zero_add] at hfac
  have hsplit := hpt (fun p => (1 + p ^ n.factorization p).factorization 2)
  have hC1 : ∑ p ∈ (n.primeFactors.erase 2).filter
      (fun p => Even (n.factorization p) ∨ p % 4 = 1),
      (1 + p ^ n.factorization p).factorization 2 =
      ((n.primeFactors.erase 2).filter (fun p => Even (n.factorization p) ∨ p % 4 = 1)).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl hP1
  have hC2 : ∑ p ∈ (n.primeFactors.erase 2).filter
      (fun p => Odd (n.factorization p) ∧ p % 8 = 3),
      (1 + p ^ n.factorization p).factorization 2 =
      2 * ((n.primeFactors.erase 2).filter (fun p => Odd (n.factorization p) ∧ p % 8 = 3)).card := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p hp => by rw [hP2 p hp, mul_one])
  have hC3 : 3 * ((n.primeFactors.erase 2).filter
      (fun p => Odd (n.factorization p) ∧ p % 8 = 7)).card ≤
      ∑ p ∈ (n.primeFactors.erase 2).filter
      (fun p => Odd (n.factorization p) ∧ p % 8 = 7),
      (1 + p ^ n.factorization p).factorization 2 := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum]
    exact Finset.sum_le_sum (fun p hp => by simpa using hP3 p hp)
  refine ⟨hcard.symm, hP1, hP2, hP3, ?_, ?_, ?_⟩
  · rw [hfac, hsplit, hC1, hC2]
  · omega
  · intro hlt
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.sum_empty] at hsplit
    rw [hempty, Finset.card_empty] at hcard
    omega
