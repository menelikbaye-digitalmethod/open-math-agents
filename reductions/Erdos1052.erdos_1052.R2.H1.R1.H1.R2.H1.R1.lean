import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2
import Mathlib

/-!
Write F = 2^(2^s)+1, where s is the 2-adic valuation of a = v₂(n).
A prime of F can occur repeatedly in n in three ways. It can already occur twice
in F, divide the odd multiplier of the exponent a (lifting the exponent), or
receive a second contribution from an odd prime power in the unitary divisor sum.
Only the Fermat indices at which these events occur need to be bounded.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2

/-- Indices of nonsquarefree Fermat factors among the admissible exponents. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    let s := a.factorization 2
    let F := 2 ^ (2 ^ s) + 1
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    (¬ Squarefree F) → s ≤ K

/-- Indices where a Fermat prime divisor also divides the odd part of the exponent. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    let s := a.factorization 2
    let F := 2 ^ (2 ^ s) + 1
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    (∃ p : ℕ, p.Prime ∧ p ∣ F ∧ p ∣ ordCompl[2] a) → s ≤ K

/-- Indices where a Fermat prime divisor receives a contribution from an odd source. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    let s := a.factorization 2
    let F := 2 ^ (2 ^ s) + 1
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    (∃ p : ℕ, p.Prime ∧ p ∣ F ∧ ∃ q ∈ n.primeFactors.erase 2, p ∣ 1 + q ^ n.factorization q) → s ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  let K := max A (max B C)
  refine ⟨2 ^ (2 ^ K) + 1, ?_⟩
  intro n hn
  dsimp only
  intro hS _ ha _
  let a := n.factorization 2
  let s := a.factorization 2
  let F := 2 ^ (2 ^ s) + 1
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ p ∈ R, p ^ n.factorization p
  change Nat.gcd c F ≤ 2 ^ (2 ^ K) + 1
  have hF : 0 < F := Nat.succ_pos _
  by_cases hs : s ≤ K
  · exact (Nat.gcd_le_right c hF).trans (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hs)) 1)
  have hsA : ¬ s ≤ A := fun h => hs (h.trans (le_max_left _ _))
  have hsB : ¬ s ≤ B := fun h => hs (h.trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hsC : ¬ s ≤ C := fun h => hs (h.trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hsq : Squarefree F := by
    by_contra hf
    exact hsA (hA n hn hS hf)
  suffices hc : c.Coprime F by
    rw [hc.gcd_eq_one]
    exact Nat.succ_le_succ (Nat.zero_le _)
  apply Nat.coprime_of_dvd
  intro p hp hpc hpF
  have hsub : R ⊆ n.primeFactors := Finset.filter_subset _ _
  have hpR : p ∈ R := by
    rw [← primeFactors_ppart hsub]
    exact Nat.mem_primeFactors.mpr ⟨hp, hpc, ppart_ne_zero hsub⟩
  have hrep := (Finset.mem_filter.mp hpR).2
  have hpN := (Finset.mem_filter.mp hpR).1
  have hfacpos := hp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hpN).2.2
    (Nat.dvd_of_mem_primeFactors hpN)
  have hpOdd : ¬ p ∣ ordCompl[2] a := fun hd => hsB (hB n hn hS ⟨p, hp, hpF, hd⟩)
  let P := ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)
  have hpP : ¬ p ∣ P := by
    intro hd
    obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    exact hsC (hC n hn hS ⟨p, hp, hpF, q, hq, hdq⟩)
  obtain ⟨hnpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hprod
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hbudget : (2 ^ a + 1) * P = 2 * n := by
    rw [← hprod]
    simpa only [a, P, Nat.add_comm (2 ^ n.factorization 2) 1] using
      (Finset.mul_prod_erase n.primeFactors (fun q => 1 + q ^ n.factorization q) htwo)
  let Q := (2 ^ a + 1) / F
  have ha' : 0 < a := by change 4 ≤ a at ha; omega
  have hFQ : F * Q = 2 ^ a + 1 := Nat.mul_div_cancel' (fermat_dvd_seed ha')
  have hQ0 : Q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hFQ
    exact Nat.succ_ne_zero _ hFQ.symm
  have hP0 : P ≠ 0 := by intro hz; rw [hz, mul_zero] at hbudget; omega
  have hvQ : Q.factorization p = 0 :=
    (quotient_factorization_of_dvd_fermat ha' hp hpF).trans
      (Nat.factorization_eq_zero_of_not_dvd hpOdd)
  have hval := congrArg (fun m : ℕ => m.factorization p) hbudget
  change ((2 ^ a + 1) * P).factorization p = (2 * n).factorization p at hval
  rw [← hFQ, Nat.factorization_mul (mul_ne_zero hF.ne' hQ0) hP0,
    Nat.factorization_mul hF.ne' hQ0, Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hnpos.ne',
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    hvQ, Nat.factorization_eq_zero_of_not_dvd hpP] at hval
  have hsmall := (Nat.squarefree_iff_factorization_le_one hF.ne').mp hsq p
  have hne : n.factorization p ≠ 1 := hrep.2
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1
