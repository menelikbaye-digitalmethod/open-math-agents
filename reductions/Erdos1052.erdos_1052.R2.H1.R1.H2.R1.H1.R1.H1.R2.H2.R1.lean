import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2

/-!
It suffices to bound the largest prime q in each shift's odd support.
A second, smaller prime r forces two repeated core primes and a divisor
2 * q * r of p + 1. At q the unitary divisor-sum identity accounts for
every copy of q in n. Either the block p + 1 supplies all of them, or
another block supplies part of the exponent.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1

/-- The largest odd shift prime receives its entire exponent from p + 1. -/
def H1 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → 2 ≤ R.card → S.card + R.card ≤ n.factorization 2 + 1 →
    ∀ p ∈ T, let P := (ordCompl[2] (p + 1)).primeFactors
      P ⊆ R → ∀ q ∈ P, (∀ s ∈ P, s ≤ q) →
      ∀ r ∈ P, r < q → 2 ≤ n.factorization q → 2 ≤ n.factorization r →
      2 * q * r ∣ p + 1 → 2 * q * r ≤ p + 1 →
      q ^ n.factorization q ∣ p + 1 →
      (∀ t ∈ n.primeFactors.erase p, ¬ q ∣ 1 + t ^ n.factorization t) → q ≤ Q

/-- A different prime-power block supplies part of the largest shift prime's exponent. -/
def H2 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → 2 ≤ R.card → S.card + R.card ≤ n.factorization 2 + 1 →
    ∀ p ∈ T, let P := (ordCompl[2] (p + 1)).primeFactors
      P ⊆ R → ∀ q ∈ P, (∀ s ∈ P, s ≤ q) →
      ∀ r ∈ P, r < q → 2 ≤ n.factorization q → 2 ≤ n.factorization r →
      2 * q * r ∣ p + 1 → 2 * q * r ≤ p + 1 →
      (p + 1).factorization q < n.factorization q →
      (∃ t ∈ n.primeFactors.erase p, q ∣ 1 + t ^ n.factorization t) → q ≤ Q

theorem core_exponent_ge_two {n s : ℕ}
    (hs : s ∈ n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t ≠ 1)) :
    2 ≤ n.factorization s := by
  obtain ⟨hmem, _, hne⟩ := Finset.mem_filter.mp hs
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hmem
  omega

/-- Two distinct primes in the odd part occur together with a factor of two. -/
theorem pair_dvd_shift {p q r : ℕ} (hp : Odd p)
    (hq : q ∈ (ordCompl[2] (p + 1)).primeFactors)
    (hr : r ∈ (ordCompl[2] (p + 1)).primeFactors) (hne : q ≠ r) :
    2 * q * r ∣ p + 1 := by
  have hcop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
    (Nat.prime_of_mem_primeFactors hr)).mpr hne
  have hpair := hcop.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hr)
  have hodd := Nat.prime_two.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero p))
  obtain ⟨k, hk⟩ := hp
  have htwo : 2 ∣ p + 1 := ⟨k + 1, by omega⟩
  rw [Nat.mul_assoc]
  exact (Nat.mul_dvd_mul_left 2 hpair).trans
    (hodd.mul_dvd_of_dvd_of_dvd htwo (Nat.ordCompl_dvd (p + 1) 2))

/-- Isolating the simple block at p gives the exact exponent contributed elsewhere. -/
theorem other_blocks_balance {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors.filter (fun s => s ≠ 2 ∧ n.factorization s = 1))
    (hq : q ≠ 2) :
    (∑ t ∈ n.primeFactors.erase p, (1 + t ^ n.factorization t).factorization q) +
      (p + 1).factorization q = n.factorization q := by
  have h := sink_balance hn (Finset.singleton_subset_iff.mpr hp) hq
  simpa [Finset.sdiff_singleton_eq_erase, Nat.factorization_ordCompl, Finsupp.erase_ne hq] using h

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2.H2 := by
  rintro ⟨Q₁, h₁⟩ ⟨Q₂, h₂⟩
  refine ⟨max Q₁ Q₂, fun n hn => ?_⟩
  intro S R c T hS _ _ p hp hcard s hs _ _
  let P := (ordCompl[2] (p + 1)).primeFactors
  have hsub : P ⊆ R := by
    intro t ht
    have hd := (Nat.dvd_of_mem_primeFactors ht).trans (Finset.mem_filter.mp hp).2.2
    have htc : t ∈ c.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors ht, hd, (core_odd (n := n)).pos.ne'⟩
    change t ∈ (∏ r ∈ R, r ^ n.factorization r).primeFactors at htc
    rwa [primeFactors_ppart (Finset.filter_subset _ _)] at htc
  have hR : 2 ≤ R.card := hcard.trans (Finset.card_le_card hsub)
  have hcount := odd_prime_count_le_v2_succ hn
  have hnonempty : P.Nonempty := ⟨s, hs⟩
  let q := P.max' hnonempty
  have hq : q ∈ P := P.max'_mem hnonempty
  have hmax : ∀ t ∈ P, t ≤ q := fun t ht => P.le_max' t ht
  obtain ⟨r, hr, hne⟩ := Finset.exists_mem_ne (s := P) hcard q
  have hrq : r < q := lt_of_le_of_ne (hmax r hr) hne
  have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
  obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hpS
  have hd := pair_dvd_shift ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2) hq hr hne.symm
  have hle := Nat.le_of_dvd (Nat.succ_pos p) hd
  have heq := core_exponent_ge_two (hsub hq)
  have her := core_exponent_ge_two (hsub hr)
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hb := other_blocks_balance hn hpS (Finset.mem_filter.mp (hsub hq)).2.1
  let A := ∑ t ∈ n.primeFactors.erase p, (1 + t ^ n.factorization t).factorization q
  change A + (p + 1).factorization q = n.factorization q at hb
  apply (hmax s hs).trans
  by_cases hzero : A = 0
  · have hexp : (p + 1).factorization q = n.factorization q := by
      simpa only [hzero, zero_add] using hb
    have hfull : q ^ n.factorization q ∣ p + 1 :=
      (hprime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr hexp.ge
    have honly : ∀ t ∈ n.primeFactors.erase p, ¬ q ∣ 1 + t ^ n.factorization t := by
      intro t ht hdiv
      have hpos := hprime.factorization_pos_of_dvd (by positivity : 1 + t ^ n.factorization t ≠ 0) hdiv
      have hA : 0 < A := Finset.sum_pos_iff.mpr ⟨t, ht, hpos⟩
      omega
    exact (h₁ n hn hS hR hcount p hp hsub q hq hmax r hr hrq heq her hd hle hfull honly).trans
      (le_max_left _ _)
  · have hA : 0 < A := Nat.pos_of_ne_zero hzero
    obtain ⟨t, ht, hpos⟩ := Finset.sum_pos_iff.mp hA
    exact (h₂ n hn hS hR hcount p hp hsub q hq hmax r hr hrq heq her hd hle (by omega)
      ⟨t, ht, Nat.dvd_of_factorization_pos hpos.ne'⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1
