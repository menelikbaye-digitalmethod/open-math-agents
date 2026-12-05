import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Total binary weight from shifts that are coprime to the repeated prime. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
    (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p →
    (∑ p ∈ P.filter (fun p => ¬ 3 ∣ p + 1), (p + 1).factorization 2) ≤ B

/-- A pointwise bound, not a sum: inspect just one shift hitting the repeated prime. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
    (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p →
    ∀ p ∈ P, 3 ∣ p + 1 → (p + 1).factorization 2 ≤ D

/-- The ternary multiplicity budget controls the number of shifts in the second class.
This statement works for arbitrary repeated-prime exponent, not just 764. -/
def H3 : Prop :=
  ∀ (m e : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
    (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p →
    (P.filter (fun p => 3 ∣ p + 1)).card ≤ e

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨B,hB⟩ ⟨D,hD⟩ h3
  refine ⟨B + 764 * D + (1 + 3^764 : ℕ).factorization 2, ?_⟩
  intro n hn hrep he heven _
  rw [← Nat.factorization_def n Nat.prime_two] at heven ⊢
  let m := n.factorization 2
  by_cases hm : m = 0
  · change m ≤ _
    omega
  have h3mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (by omega : n.factorization 3 ≠ 0), hn.2.ne'⟩
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have pp := Nat.prime_of_mem_primeFactors hp
    have hpos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hsmall : ¬ 2 ≤ n.factorization p := fun h =>
      hp3 ((hrep p).mp ⟨pp,hp2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({3} : Finset ℕ))
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3mem (by decide) hs
  change (∀ p ∈ P, p.Prime ∧ p ≠ 2) at hP
  change (2^m+1)*(1+3^n.factorization 3)*(∏ p ∈ P, (p+1)) =
    2^(m+1)*3^n.factorization 3*(∏ p ∈ P, p) at E
  rw [he] at E
  have hnot : 3 ∉ P := by simp [P]
  have card := h3 m 764 P hP hnot E
  have low := hB m (Nat.pos_of_ne_zero hm) heven P hP hnot E
  have high := hD m (Nat.pos_of_ne_zero hm) heven P hP hnot E
  have highSum : (∑ p ∈ P.filter (fun p => 3 ∣ p + 1), (p+1).factorization 2) ≤ 764*D := by
    calc
      _ ≤ ∑ p ∈ P.filter (fun p => 3 ∣ p + 1), D :=
        Finset.sum_le_sum fun p hp => high p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
      _ ≤ _ := by simpa using Nat.mul_le_mul_right D card
  have split := Finset.sum_filter_add_sum_filter_not P (fun p : ℕ => 3 ∣ p+1)
    (fun p => (p+1).factorization 2)
  have hdvd : 2^(m+1) ∣ (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) := by
    rw [E]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hprod : (∏ p ∈ P, (p+1)) ≠ 0 := (Finset.prod_pos fun p _ => Nat.succ_pos p).ne'
  have hseed : (2^m+1 : ℕ).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have hd := dvd_pow_self 2 hm
    omega
  have v := (Nat.prime_two.pow_dvd_iff_le_factorization
    (mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) hprod)).mp hdvd
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) (by positivity)) hprod,
    Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_prod
      (fun p (_ : p ∈ P) => Nat.succ_ne_zero p)] at v
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, hseed, zero_add] at v
  change m + 1 ≤ (1 + 3 ^ 764 : ℕ).factorization 2 + ∑ p ∈ P, (p + 1).factorization 2 at v
  change m ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3
