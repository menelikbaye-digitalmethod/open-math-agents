import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3

/-!
Split the dyadic valuation budget for non-Mersenne simple successors by whether
the single repeated odd prime z divides p + 1. When z fails to divide p + 1,
balance modulo p forces an odd prime factor q != z of n to divide p + 1.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

theorem exists_odd_prime_dvd_of_ne_two_pow {m : ℕ} (hm0 : m ≠ 0)
    (hne : m ≠ 2 ^ m.factorization 2) : ∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ m := by
  by_contra! hall
  apply hne
  refine Nat.eq_of_factorization_eq hm0 (by positivity) fun q => ?_
  by_cases hq : q.Prime
  · by_cases hq2 : q = 2
    · subst q
      rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    · rw [Nat.prime_two.factorization_pow, Finsupp.single_apply, if_neg (Ne.symm hq2),
        Nat.factorization_eq_zero_of_not_dvd (hall q hq hq2)]
  · have hzero : ∀ x : ℕ, x.factorization q = 0 := fun x =>
      Finsupp.notMem_support_iff.mp fun h =>
        hq (Nat.prime_of_mem_primeFactors (Nat.support_factorization x ▸ h))
    rw [hzero, hzero]

theorem exists_simple_div_of_not_z_dvd {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hlo : 5 ≤ z) (hrep : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (hp : p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)))
    (hm : p + 1 ≠ 2 ^ (p + 1).factorization 2) (hznd : ¬ z ∣ p + 1) :
    ∃ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), q ∣ p + 1 := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  change p ∈ P at hp
  have hzs : z ^ 2 ∣ n := ((hrep z).mpr rfl).2.2
  have hzmem : z ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hz, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzs, hn.2.ne'⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
    intro r hr hr2 hrz
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hf
    exact hrz ((hrep r).mp ⟨hpr, hr2, (hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨_, hbal⟩ := kernel_balance_one hn hzmem (by omega) simple
  obtain ⟨q, hq, hq2, hqp⟩ := exists_odd_prime_dvd_of_ne_two_pow (by omega) hm
  have hdiv : q ∣ 2 ^ (n.factorization 2 + 1) * z ^ n.factorization z * ∏ r ∈ P, r := by
    rw [← hbal]
    exact hqp.trans ((Finset.dvd_prod_of_mem (fun r : ℕ => r + 1) hp).trans (dvd_mul_left _ _))
  have hqz : q ≠ z := fun h => hznd (h ▸ hqp)
  have hnq2 : ¬ q ∣ 2 ^ (n.factorization 2 + 1) := fun h =>
    hq2 (le_antisymm (Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h)) hq.two_le)
  have hnqz : ¬ q ∣ z ^ n.factorization z := fun h =>
    hqz ((hz.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow h)).symm
  have hqP : q ∣ ∏ r ∈ P, r := by
    rcases hq.dvd_mul.mp hdiv with h12 | hP
    · rcases hq.dvd_mul.mp h12 with h1 | h2
      · exact absurd h1 hnq2
      · exact absurd h2 hnqz
    · exact hP
  obtain ⟨r, hrP, hqr⟩ := (hq.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp hqP
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hrP).1)
  have heq : q = r := ((hrp.dvd_iff_eq hq.ne_one).mp hqr).symm
  exact ⟨q, heq ▸ hrP, hqp⟩

theorem dyadic_sum_le_of_bdd {S : Finset ℕ} {B : ℕ} (h : ∀ p ∈ S, p ≤ B) :
    ∑ p ∈ S, (p + 1).factorization 2 ≤ (B + 1) * B := by
  have hsub : S ⊆ range (B + 1) := fun p hp => mem_range.mpr (Nat.lt_succ_of_le (h p hp))
  have hcard : S.card ≤ B + 1 := by simpa using card_le_card hsub
  calc
    ∑ p ∈ S, (p + 1).factorization 2 ≤ ∑ _p ∈ S, B := sum_le_sum fun p hp => by
      have hpB := h p hp
      have hlt := Nat.factorization_lt 2 (by omega : p + 1 ≠ 0)
      omega
    _ = S.card * B := by simp
    _ ≤ (B + 1) * B := Nat.mul_le_mul_right _ hcard

/-- Cutoff for non-Mersenne simple primes p with z dividing p + 1. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    ∀ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))).filter
      (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2), z ∣ p + 1 → p ≤ B

/-- Dyadic mass of z-free non-Mersenne simple primes supplied within the simple odd support. -/
def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    ∑ p ∈ (((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))).filter
      (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).filter
      (fun p => ¬ z ∣ p + 1 ∧ ∃ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), q ∣ p + 1),
      (p + 1).factorization 2 ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H2 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨(B + 1) * B + C, ?_⟩
  intro n hn z hz hlo hhi hrep hmod h5 h7
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  let Q := P.filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)
  have h1 : ∀ p ∈ Q.filter (fun p => z ∣ p + 1), p ≤ B := by
    intro p hp
    obtain ⟨hpQ, hpz⟩ := mem_filter.mp hp
    exact hB n hn z hz hlo hhi hrep hmod h5 h7 p hpQ hpz
  have hbd1 := dyadic_sum_le_of_bdd h1
  have hfilt : Q.filter (fun p => ¬ z ∣ p + 1) =
      Q.filter (fun p => ¬ z ∣ p + 1 ∧ ∃ q ∈ P, q ∣ p + 1) := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨hpQ, hnz⟩
      obtain ⟨hpP, hpm⟩ := mem_filter.mp hpQ
      exact ⟨hpQ, hnz, exists_simple_div_of_not_z_dvd hn hz hlo hrep hpP hpm hnz⟩
    · rintro ⟨hpQ, hnz, -⟩
      exact ⟨hpQ, hnz⟩
  have hbd2 : ∑ p ∈ Q.filter (fun p => ¬ z ∣ p + 1), (p + 1).factorization 2 ≤ C := by
    rw [hfilt]
    exact hC n hn z hz hlo hhi hrep hmod h5 h7
  have hsplit := (sum_filter_add_sum_filter_not Q (fun p => z ∣ p + 1) (fun p => (p + 1).factorization 2)).symm
  change ∑ p ∈ Q, (p + 1).factorization 2 ≤ (B + 1) * B + C
  rw [hsplit]
  exact Nat.add_le_add hbd1 hbd2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1
