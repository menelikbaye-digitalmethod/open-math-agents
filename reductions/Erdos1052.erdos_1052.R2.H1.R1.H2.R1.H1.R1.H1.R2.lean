import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1

/-!
# Separation of prime-power and multi-prime pure sink shifts with core-descent bounds

Reduction of `Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R1.H1` (uniform prime cutoff `q <= Q`
on pure sink shifts `ordCompl[2] (p + 1) | c`).

For every `p in T` and every `q in (ordCompl[2] (p + 1)).primeFactors`, we unconditionally prove:
1. Core membership `q in R`: since `q | ordCompl[2] (p + 1) | c` and `c` is the repeated odd
   core product over `R`, `q in c.primeFactors = R`.
2. Strict descent `q < p`: since `p in S` is an odd prime (`p >= 3`) and `q` is an odd prime
   dividing `ordCompl[2] (p + 1) | (p + 1) / 2`, we have `2 * q | p + 1`, hence `q < p`.
3. Nonempty prime-factor support splits cleanly by `(ordCompl[2] (p + 1)).primeFactors.card`:
   - `H1`: prime-power pure sink shifts (`card = 1`, i.e. `(p + 1) / 2^v = q^e`)
   - `H2`: composite-support pure sink shifts (`2 <= card`)
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1

/-- Uniform cutoff for prime-power pure sink shifts (`ordCompl[2] (p + 1)` has one prime factor). -/
def H1 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, (ordCompl[2] (p + 1)).primeFactors.card = 1 →
      ∀ q ∈ (ordCompl[2] (p + 1)).primeFactors, q ∈ R → q < p → q ≤ Q

/-- Uniform cutoff for multi-prime pure sink shifts (`2 <= (ordCompl[2] (p + 1)).primeFactors.card`). -/
def H2 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, 2 ≤ (ordCompl[2] (p + 1)).primeFactors.card →
      ∀ q ∈ (ordCompl[2] (p + 1)).primeFactors, q ∈ R → q < p → q ≤ Q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨Q1, hQ1⟩ ⟨Q2, hQ2⟩
  refine ⟨max Q1 Q2, fun n hn => ?_⟩
  dsimp only
  intro hS hR ha p hp q hq
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ r ∈ R, r ^ n.factorization r
  let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd_ord : q ∣ ordCompl[2] (p + 1) := Nat.dvd_of_mem_primeFactors hq
  have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
  have hord_dvd_c : ordCompl[2] (p + 1) ∣ c := (Finset.mem_filter.mp hp).2.2
  have hq_dvd_c : q ∣ c := hq_dvd_ord.trans hord_dvd_c
  have hc_pos : 0 < c := (core_odd (n := n)).pos
  have hqc : q ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hqP, hq_dvd_c, hc_pos.ne'⟩
  have hqR : q ∈ R := by
    change q ∈ (∏ r ∈ R, r ^ n.factorization r).primeFactors at hqc
    rwa [primeFactors_ppart (Finset.filter_subset _ _)] at hqc
  have hp_mem := Finset.mem_filter.mp hpS
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp_mem.1
  have hp2 : p ≠ 2 := hp_mem.2.1
  have hp_odd : Odd p := hpP.odd_of_ne_two hp2
  have h2_dvd : 2 ∣ p + 1 := by
    obtain ⟨k, hk⟩ := hp_odd
    exact ⟨k + 1, by omega⟩
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero p) hq_dvd_ord
  have hcop2q : Nat.Coprime 2 q :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
      hq_ne2 ((hqP.dvd_iff_eq (by decide : 2 ≠ 1)).mp hd)
  have hq_dvd_succ : q ∣ p + 1 := hq_dvd_ord.trans (Nat.ordCompl_dvd (p + 1) 2)
  have h2q_dvd : 2 * q ∣ p + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2_dvd hq_dvd_succ
  have h2q_le : 2 * q ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) h2q_dvd
  have hq_two : 2 ≤ q := hqP.two_le
  have hqp_lt : q < p := by omega
  have hcard_pos : 1 ≤ (ordCompl[2] (p + 1)).primeFactors.card :=
    Finset.card_pos.mpr ⟨q, hq⟩
  by_cases h1 : (ordCompl[2] (p + 1)).primeFactors.card = 1
  · exact (hQ1 n hn hS hR ha p hp h1 q hq hqR hqp_lt).trans (le_max_left _ _)
  · exact (hQ2 n hn hS hR ha p hp (by omega) q hq hqR hqp_lt).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2
