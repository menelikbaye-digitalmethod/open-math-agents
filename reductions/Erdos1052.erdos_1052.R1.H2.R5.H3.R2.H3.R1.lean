import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H3_R1

open scoped BigOperators

/-- A product equal to twice its denominator needs a small base of exponent one.
The square and higher powers are controlled by the telescoping product of
t ^ 2 / (t ^ 2 - 1) over integers t at least seven. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ) (e : ℕ → ℕ), 4 ≤ e 2 →
    (∀ t ∈ s, t ≠ 2 → 7 ≤ t) → (∀ t ∈ s, 0 < e t) →
    (∏ t ∈ s, (1 + t ^ e t)) = 2 * ∏ t ∈ s, t ^ e t →
    ∃ q ∈ s, e q = 1 ∧ q ≤ 4 * (s.filter (fun t => e t = 1)).card

/-- Bound the valuation in the presence of a larger, singly occurring prime
whose successor divides twice the number and which lies in a linear window. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n p q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    p ∈ n.primeFactors → 7 ≤ p → (∀ r ∈ n.primeFactors, r ≠ 2 → p ≤ r) →
    2 ≤ n.factorization p → ((p % 3 = 2 ∨ p % 5 = 4) → Even (n.factorization p)) →
    ¬ 3 ∣ n → ¬ 5 ∣ n →
    (∀ r ∈ n.primeFactors, ¬ 3 ∣ 1 + r ^ n.factorization r ∧ ¬ 5 ∣ 1 + r ^ n.factorization r) →
    4 ∣ a → 4 ≤ a → 2 ^ a + 1 ∣ n → p ≤ 2 ^ a + 1 →
    q ∈ n.primeFactors → n.factorization q = 1 → p < q → q ≤ 4 * (a + 1) →
    q % 3 = 1 → q % 5 ≠ 4 → q + 1 ∣ 2 * n → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2.H3 := by
  intro hsmall ⟨A, hbound⟩
  refine ⟨A, ?_⟩
  intro n p hn a hp hp7 hmin hrep hpar h3 h5 hfree hfour ha hseed hple
  have hval := Nat.factorization_def n Nat.prime_two
  change 4 ≤ padicValNat 2 n at ha
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  obtain ⟨q, hq, he, hsize⟩ := hsmall n.primeFactors (fun t => n.factorization t)
    (by omega) (fun t ht ht2 => hp7.trans (hmin t ht ht2))
    (fun t ht => (Nat.prime_of_mem_primeFactors ht).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors ht))
    (by simpa only [OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne'] using hprod)
  have hq2 : q ≠ 2 := by rintro rfl; omega
  have hlt : p < q := lt_of_le_of_ne (hmin q hq hq2) (by rintro rfl; omega)
  have hsub : n.primeFactors.filter (fun t => n.factorization t = 1) ⊆
      n.primeFactors.filter (fun t => t ≠ 2) := by
    intro t ht
    obtain ⟨hm, heq⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hm, by rintro rfl; omega⟩
  have hc := (Finset.card_le_card hsub).trans
    (OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn)
  obtain ⟨hf3, hf5⟩ := hfree q hq
  rw [he, pow_one] at hf3 hf5
  have h3q : ¬ 3 ∣ q := fun hd => h3 (hd.trans (Nat.dvd_of_mem_primeFactors hq))
  have hd := Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hq
  rw [hprod, he, pow_one, add_comm] at hd
  exact hbound n p q hn hp hp7 hmin hrep hpar h3 h5 hfree hfour ha hseed hple
    hq he hlt (by omega) (by omega) (by omega) hd

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H3_R1
