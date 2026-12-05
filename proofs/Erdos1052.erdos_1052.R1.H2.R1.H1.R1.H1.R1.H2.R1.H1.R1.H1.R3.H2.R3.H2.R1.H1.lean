import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3_H2_R1
import Mathlib

namespace OMA.Erdos1052_R19count

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3 three_dvd_two_pow_add_one prime_dvd_prime_pow)

/-- The ternary budget: `3 ^ v ∣ 2 ^ m + 1` leaves at most `8 - v` primes `s ∈ P` with `3 ∣ s + 1`. -/
theorem ternary_budget {m v : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ m + 1) * 8192 * (∏ q ∈ P, (q + 1)) = 2 ^ (m + 1) * 6561 * (∏ q ∈ P, q))
    (hv : 3 ^ v ∣ 2 ^ m + 1) : (P.filter (fun s => 3 ∣ s + 1)).card + v ≤ 8 := by
  set T := P.filter (fun s => 3 ∣ s + 1) with hT
  have h1 : 3 ^ T.card ∣ ∏ q ∈ P, (q + 1) := by
    calc 3 ^ T.card = ∏ _s ∈ T, 3 := (Finset.prod_const 3).symm
      _ ∣ ∏ s ∈ T, (s + 1) := Finset.prod_dvd_prod_of_dvd _ _ (fun s hs => (Finset.mem_filter.1 hs).2)
      _ ∣ ∏ q ∈ P, (q + 1) := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have h2 : 3 ^ (T.card + v) ∣ 3 ^ 8 * (2 ^ (m + 1) * ∏ q ∈ P, q) := by
    have h3 : 3 ^ (T.card + v) ∣ (2 ^ m + 1) * 8192 * (∏ q ∈ P, (q + 1)) := by
      rw [pow_add, mul_comm (3 ^ T.card), mul_right_comm]
      exact (mul_dvd_mul hv h1).mul_right 8192
    rw [E] at h3
    have e : 2 ^ (m + 1) * 6561 * ∏ q ∈ P, q = 3 ^ 8 * (2 ^ (m + 1) * ∏ q ∈ P, q) := by ring
    rwa [e] at h3
  have hcop : Nat.Coprime (3 ^ (T.card + v)) (2 ^ (m + 1) * ∏ q ∈ P, q) := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).1
        (Nat.prime_three.dvd_of_dvd_pow h)
      omega
    · obtain ⟨q, hq, h3q⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).1 h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q hq).1).1 h3q
      exact (hP q hq).2.2 this.symm
  have h4 : 3 ^ (T.card + v) ∣ 3 ^ 8 := hcop.dvd_of_dvd_mul_right h2
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h4

theorem count_le {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ m + 1) * 8192 * (∏ q ∈ P, (q + 1)) = 2 ^ (m + 1) * 6561 * (∏ q ∈ P, q)) :
    ((2 ^ m + 1).primeFactors.filter (fun r => 3 < r ∧ r % 24 = 19)).card ≤
      (P.filter (fun s => 3 ∣ s + 1)).card := by
  obtain ⟨closed, seed, uniq, -⟩ := facts (N := {3}) (fun q h => ⟨(hP q h).1, (hP q h).2.1⟩)
    (prime_dvd_prime_pow (e := 8) Nat.prime_three) E
  have key : ∀ r ∈ (2 ^ m + 1).primeFactors.filter (fun r => 3 < r ∧ r % 24 = 19),
      ∃ t, t ∈ P.filter (fun s => 3 ∣ s + 1) ∧ t ∣ r + 1 ∧ t.Prime ∧ t ≠ 2 ∧ t ∉ ({3} : Finset ℕ) ∧
        r ∈ P := by
    intro r hr
    obtain ⟨hrf, hr3, hr24⟩ := Finset.mem_filter.1 hr
    obtain ⟨hrp, hrd, -⟩ := Nat.mem_primeFactors.1 hrf
    have hrP : r ∈ P := seed r hrp (by omega) (by simp; omega) hrd
    obtain ⟨t, htp, htd, ht3⟩ := exists_prime_mod3 ((r + 1) / 4) (by omega)
    have ht2 : t ≠ 2 := by
      rintro rfl
      omega
    have htd' : t ∣ r + 1 := htd.trans (Nat.div_dvd_of_dvd (by omega : 4 ∣ r + 1))
    have htn : t ∉ ({3} : Finset ℕ) := by simp; omega
    have htP : t ∈ P := closed t htp ht2 htn r hrP htd'
    exact ⟨t, Finset.mem_filter.2 ⟨htP, by omega⟩, htd', htp, ht2, htn, hrP⟩
  choose! f hf using key
  apply Finset.card_le_card_of_injOn f (fun r hr => (hf r hr).1)
  intro r1 hr1 r2 hr2 heq
  obtain ⟨-, hd1, hp1, h21, hn1, hP1⟩ := hf r1 hr1
  obtain ⟨-, hd2, -, -, -, hP2⟩ := hf r2 hr2
  have hd2' : f r1 ∣ r2 + 1 := by
    have : f r1 = f r2 := heq
    rw [this]; exact hd2
  exact uniq (f r1) hp1 h21 hn1 r1 hP1 r2 hP2 hd1 hd2'

end OMA.Erdos1052_R19count

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3_H2_R1.H1 := by
  intro m P hm hP E
  dsimp only
  have hc := OMA.Erdos1052_R19count.count_le hP E
  have hmod : m % 2 = 1 := Nat.odd_iff.1 hm
  have b1 := OMA.Erdos1052_R19count.ternary_budget (v := 1) hP E
    (by simpa using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.three_dvd_two_pow_add_one hmod)
  refine ⟨hc, by omega, fun h3 => ?_⟩
  obtain ⟨j, rfl⟩ := h3
  have hj : Odd j := by
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | h
    · exfalso; omega
    · exact h
  have h9 : 3 ^ 2 ∣ 2 ^ (3 * j) + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow 8 1 hj
    rw [pow_mul]
    simpa using this
  have b2 := OMA.Erdos1052_R19count.ternary_budget (v := 2) hP E h9
  omega
