import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Forest Parent Uniqueness, q-Seed Stripping, and q mod 3 Split

For `Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R2.H2`, we decompose the non-binary primes
`S.filter (fun p => ¬ p ∣ 1 + 2 ^ a)` into:
1. Primes dividing `1 + q ^ e`, whose count is uniformly bounded by `(1 + q ^ e).primeFactors.card`
   (depending only on `q` and `e`).
2. Tree primes `S_tree = S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + q ^ e)`.
From the balance equation `(1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p`,
every `p ∈ S` has exact `p`-adic valuation `1` on the RHS, forcing every `p ∈ S_tree` to have a
unique parent `r ∈ S` with `p ∣ 1 + r` (and `2 * p ∣ 1 + r`, hence `2 * p ≤ 1 + r`).
We then split `q` into `q = 3` (`H1`), `q % 3 = 1` (`H2`), and `q % 3 = 2` (`H3`, where `Even a`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1

open Finset

private lemma card_non_binary_le {a q e : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) :
    (S.filter (fun p => ¬ p ∣ 1 + 2 ^ a)).card ≤
      (1 + q ^ e).primeFactors.card +
        (S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + q ^ e)).card := by
  have hsub : S.filter (fun p => ¬ p ∣ 1 + 2 ^ a) ⊆
      (1 + q ^ e).primeFactors ∪ S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + q ^ e) := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_union]
    by_cases hqe : p ∣ 1 + q ^ e
    · left
      exact Nat.mem_primeFactors.mpr ⟨(hS p hp.1).1, hqe, by omega⟩
    · right
      exact mem_filter.mpr ⟨hp.1, hp.2, hqe⟩
  exact (card_le_card hsub).trans (card_union_le _ _)

private lemma unique_parent_of_tree {a q e p : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ q)
    (hbal : (1 + 2 ^ a) * (1 + q ^ e) * (∏ r ∈ S, (1 + r)) =
      2 ^ (a + 1) * q ^ e * (∏ r ∈ S, r))
    (hpS : p ∈ S) (hnot2a : ¬ p ∣ 1 + 2 ^ a) (hnotqe : ¬ p ∣ 1 + q ^ e) :
    (∃! r, r ∈ S ∧ p ∣ 1 + r) ∧ ∀ r ∈ S, p ∣ 1 + r → 2 * p ≤ 1 + r := by
  obtain ⟨hp, hp2, hpq⟩ := hS p hpS
  have hp_rhs : p ∣ 2 ^ (a + 1) * q ^ e * ∏ r ∈ S, r :=
    (dvd_prod_of_mem id hpS).mul_left _
  rw [← hbal] at hp_rhs
  have hp_prod : p ∣ ∏ r ∈ S, (1 + r) := by
    rcases hp.dvd_mul.mp hp_rhs with hleft | hprod
    · rcases hp.dvd_mul.mp hleft with h1 | h2
      · exact absurd h1 hnot2a
      · exact absurd h2 hnotqe
    · exact hprod
  obtain ⟨r0, hr0S, hpr0⟩ := (hp.prime.dvd_finsetProd_iff _).mp hp_prod
  have huniq : ∀ r ∈ S, p ∣ 1 + r → r = r0 := by
    intro r hrS hpr
    by_contra hne
    have hsub : ({r, r0} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hrS
      · exact hr0S
    have hd_pair : (1 + r) * (1 + r0) ∣ ∏ x ∈ S, (1 + x) := by
      have hd := prod_dvd_prod_of_subset _ _ (fun x => 1 + x) hsub
      rwa [prod_pair hne] at hd
    have hp2_lhs : p ^ 2 ∣ (1 + 2 ^ a) * (1 + q ^ e) * ∏ x ∈ S, (1 + x) := by
      rw [sq]
      exact ((mul_dvd_mul hpr hpr0).trans hd_pair).mul_left _
    rw [hbal] at hp2_lhs
    have hprod_eq : ∏ x ∈ S, x = p * ∏ x ∈ S.erase p, x := (mul_prod_erase S id hpS).symm
    rw [hprod_eq] at hp2_lhs
    have hrearr : p * p ∣ p * (2 ^ (a + 1) * q ^ e * ∏ x ∈ S.erase p, x) := by
      rw [← sq]
      simpa [mul_assoc, mul_left_comm, mul_comm] using hp2_lhs
    have hd : p ∣ 2 ^ (a + 1) * q ^ e * ∏ x ∈ S.erase p, x :=
      (mul_dvd_mul_iff_left hp.ne_zero).mp hrearr
    rcases hp.dvd_mul.mp hd with hleft | hprod'
    · rcases hp.dvd_mul.mp hleft with h2pow | hqpow
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2pow))
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hqpow))
    · obtain ⟨x, hxerase, hpx⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod'
      obtain ⟨hxne, hxS⟩ := mem_erase.mp hxerase
      exact hxne ((Nat.prime_dvd_prime_iff_eq hp (hS x hxS).1).mp hpx).symm
  refine ⟨⟨r0, ⟨hr0S, hpr0⟩, fun r hr => huniq r hr.1 hr.2⟩, fun r hrS hpr => ?_⟩
  obtain ⟨hr, hr2, -⟩ := hS r hrS
  have hrodd : r % 2 = 1 := by
    have := hr.eq_two_or_odd
    omega
  have h2r : 2 ∣ 1 + r := by omega
  have hcop : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm)
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2r hpr)

private lemma prime_mod3_trichotomy {q : ℕ} (hq : q.Prime) : q = 3 ∨ q % 3 = 1 ∨ q % 3 = 2 := by
  by_cases h0 : q % 3 = 0
  · left
    exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  · omega

def H1 : Prop :=
  ∀ e : ℕ, 3 ≤ e → Odd e →
    1 + 3 ∣ 1 + 3 ^ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 3 ^ e)) →
      4 ≤ S.card → S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + 3 ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 3 ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p) →
      (∀ p ∈ S, ¬ p ∣ 1 + 2 ^ a → ¬ p ∣ 1 + 3 ^ e →
        (∃! r, r ∈ S ∧ p ∣ 1 + r) ∧ ∀ r ∈ S, p ∣ 1 + r → 2 * p ≤ 1 + r) →
      (S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + 3 ^ e)).card ≤ K

def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q % 3 = 1 → 3 ≤ e → Odd e →
    1 + q ∣ 1 + q ^ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) →
      4 ≤ S.card → S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      (∀ p ∈ S, ¬ p ∣ 1 + 2 ^ a → ¬ p ∣ 1 + q ^ e →
        (∃! r, r ∈ S ∧ p ∣ 1 + r) ∧ ∀ r ∈ S, p ∣ 1 + r → 2 * p ≤ 1 + r) →
      (S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + q ^ e)).card ≤ K

def H3 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → q % 3 = 2 → 3 ≤ e → Odd e →
    1 + q ∣ 1 + q ^ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → Even a →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) →
      4 ≤ S.card → S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      (∀ p ∈ S, ¬ p ∣ 1 + 2 ^ a → ¬ p ∣ 1 + q ^ e →
        (∃! r, r ∈ S ∧ p ∣ 1 + r) ∧ ∀ r ∈ S, p ∣ 1 + r → 2 * p ≤ 1 + r) →
      (S.filter (fun p => ¬ p ∣ 1 + 2 ^ a ∧ ¬ p ∣ 1 + q ^ e)).card ≤ K

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 q e hq hq2 he3 heodd h1q hqsq
  rcases prime_mod3_trichotomy hq with rfl | hq1 | hq32
  · obtain ⟨K, hK⟩ := h1 e he3 heodd h1q hqsq
    refine ⟨(1 + 3 ^ e).primeFactors.card + K, fun a S ha5 _ h2asq hdisj hScard hSIcc hS h2aS hqeS hbal => ?_⟩
    have htree := hK a S ha5 h2asq hdisj hScard hSIcc hS h2aS hqeS hbal
      (fun p hpS hnot2a hnotqe => unique_parent_of_tree hq hS hbal hpS hnot2a hnotqe)
    exact (card_non_binary_le hS).trans (Nat.add_le_add_left htree _)
  · obtain ⟨K, hK⟩ := h2 q e hq hq1 he3 heodd h1q hqsq
    refine ⟨(1 + q ^ e).primeFactors.card + K, fun a S ha5 _ h2asq hdisj hScard hSIcc hS h2aS hqeS hbal => ?_⟩
    have htree := hK a S ha5 h2asq hdisj hScard hSIcc hS h2aS hqeS hbal
      (fun p hpS hnot2a hnotqe => unique_parent_of_tree hq hS hbal hpS hnot2a hnotqe)
    exact (card_non_binary_le hS).trans (Nat.add_le_add_left htree _)
  · obtain ⟨K, hK⟩ := h3 q e hq hq2 hq32 he3 heodd h1q hqsq
    refine ⟨(1 + q ^ e).primeFactors.card + K, fun a S ha5 heven_imp h2asq hdisj hScard hSIcc hS h2aS hqeS hbal => ?_⟩
    have htree := hK a S ha5 (heven_imp hq32) h2asq hdisj hScard hSIcc hS h2aS hqeS hbal
      (fun p hpS hnot2a hnotqe => unique_parent_of_tree hq hS hbal hpS hnot2a hnotqe)
    exact (card_non_binary_le hS).trans (Nat.add_le_add_left htree _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1
