import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib

/-! The dyadic budget of a unitary perfect number separates by the odd
part of the successor. A cutoff for Mersenne divisors controls their
entire contribution since each such divisor occurs just once. The other
simple successors need only their aggregate dyadic contribution controlled.
The repeated prime, although its exponent is unbounded, costs at most
twelve bits in this branch. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

/-- Cutoff for simple Mersenne divisors. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p+1 = 2 ^ (p+1).factorization 2 → p ≤ B

/-- Dyadic mass of simple successors with a nontrivial odd part. -/
def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    ∑ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))).filter (fun p => p + 1 ≠ 2 ^ (p+1).factorization 2), (p+1).factorization 2 ≤ C

/-- Raising an odd base to a power cannot increase the dyadic valuation of its successor. -/
def H3 : Prop := ∀ z e : ℕ, Odd z → (1 + z^e).factorization 2 ≤ (1+z).factorization 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩ hker
  refine ⟨(B+1)*B+C+12, ?_⟩
  intro n hn z hz hlo hhi hrep hmod h5 h7
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  let M (p : ℕ) := p+1 = 2 ^ (p+1).factorization 2
  have hpure := hB n hn z hz hlo hhi hrep hmod h5 h7
  have hmix := hC n hn z hz hlo hhi hrep hmod h5 h7
  have hzs := ((hrep z).mpr rfl).2.2
  have hzmem := Nat.mem_primeFactors.mpr ⟨hz,(dvd_pow_self z (by decide : 2 ≠ 0)).trans hzs,hn.2.ne'⟩
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ z → n.factorization p = 1 := by
    intro p hp hp2 hpz
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra hf
    exact hpz ((hrep p).mp ⟨hpr,hp2,(hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨_,E⟩ := kernel_balance_one hn hzmem (by omega) simple
  let a := n.factorization 2
  have div : 2^(a+1) ∣ (2^a+1)*(1+z^n.factorization z)*∏ p ∈ P, (p+1) := by
    rw [E]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hnz : ∀ p ∈ P, p+1 ≠ 0 := fun _ _ => by omega
  have hpz : (∏ p ∈ P, (p+1)) ≠ 0 := prod_ne_zero_iff.mpr hnz
  have v := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp div
  rw [Nat.factorization_mul (by positivity) hpz, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_prod_apply hnz] at v
  have hs : (2^a+1).factorization 2 ≤ 1 := by
    by_cases ha : a = 0
    · rw [ha]
      exact Nat.factorization_le_of_le_pow (by decide)
    · have hd := dvd_pow_self 2 ha
      rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2^a+1)]
      omega
  have hzv := (hker z (n.factorization z) (hz.odd_of_ne_two (by omega))).trans
    (Nat.factorization_le_of_le_pow (p := 2) (b := 12) (by omega : 1+z ≤ 2^12))
  have hsub : P.filter M ⊆ range (B+1) := by
    intro p hp
    obtain ⟨hP,hm⟩ := mem_filter.mp hp
    exact mem_range.mpr (Nat.lt_succ_of_le (hpure p hP hm))
  have hcard : (P.filter M).card ≤ B+1 := by simpa using card_le_card hsub
  have hm : ∑ p ∈ P.filter M, (p+1).factorization 2 ≤ (B+1)*B := by
    calc
      _ ≤ ∑ _p ∈ P.filter M, B := sum_le_sum fun p hp => by
        have := hpure p (mem_filter.mp hp).1 (mem_filter.mp hp).2
        have := Nat.factorization_lt 2 (by omega : p+1 ≠ 0)
        omega
      _ = (P.filter M).card * B := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  have hsum := sum_filter_add_sum_filter_not P M (fun p => (p+1).factorization 2)
  change ∑ p ∈ P.filter (fun p => ¬ M p), (p+1).factorization 2 ≤ C at hmix
  rw [← Nat.factorization_def _ Nat.prime_two]
  change a ≤ _
  let fm := fun p : ℕ => (p+1).factorization 2
  have hsplit : P.sum fm = (P.filter M).sum fm + (P.filter (fun p => ¬ M p)).sum fm :=
    (sum_filter_add_sum_filter_not P M fm).symm
  have hbudget : P.sum fm ≤ (B+1)*B + C := hsplit ▸ Nat.add_le_add hm hmix
  change a+1 ≤ (2^a+1).factorization 2 + (1+z^n.factorization z).factorization 2 + P.sum fm at v
  have total := v.trans (Nat.add_le_add (Nat.add_le_add hs hzv) hbudget)
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3
