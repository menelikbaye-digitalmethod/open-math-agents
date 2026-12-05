import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H1_R1
import Mathlib

/-!
# Repeated-prime extraction and 3-way collision split (`Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R2.H1.R1.H2.R2`)

For any simple odd prime `p ∈ S` of a unitary perfect number `n`, every odd prime `q ∣ p + 1`
that also divides a second unitary-divisor component `1 + r ^ v_r(n)` (`r ∈ n.primeFactors.erase p`)
divides `(1 + p) * (1 + r ^ v_r(n)) ∣ ∏ t ∈ n.primeFactors, (1 + t ^ v_t(n)) = 2 * n` to at least
the second power, forcing `q ^ 2 ∣ n` (and `q < p` since `2 * q ∣ p + 1`; cf. `@stephentaylor-com`,
desk note `#283805`).

Splitting the second supplier `r ∈ n.primeFactors.erase p` into:
- `r = 2` (binary-seed collision: `q ∣ 1 + 2 ^ v_2(n)`, hypothesis `H1`),
- `r ∈ S` (simple-prime collision: `r ≠ p`, `q < r`, `q ∣ r + 1`, hypothesis `H2`), and
- `r ≠ 2 ∧ 2 ≤ v_r(n)` (repeated-component collision: `q ≠ r`, `q ∣ 1 + r ^ v_r(n)`, hypothesis `H3`),
gives `A.card ≤ B₁ + B₂ + B₃`.
-/

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R2.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R2.H1.R1.H2
-- Credit: @ACabrejas (formalizing the repeated-prime extraction of @stephentaylor-com, note #283805)

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R2

private lemma prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n := by
  obtain ⟨hpos, h⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at h
  exact h

private lemma lt_of_odd_prime_dvd_succ {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : q ∣ p + 1) : q < p := by
  have h2 : 2 ∣ p + 1 := even_iff_two_dvd.mp (hp.odd_of_ne_two hp2).add_one
  have hcop : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  have hd2 : q * 2 ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd hd h2
  have hle : q * 2 ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hd2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  omega

/-- Binary-seed collisions: repeated odd primes `q ∣ p + 1` (`q < p`, `q ^ 2 ∣ n`) also dividing `1 + 2 ^ v_2(n)`. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    4 ≤ S.card → ∀ p ∈ S,
      ((p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ q < p ∧ q ^ 2 ∣ n ∧ ¬ q ^ 2 ∣ p + 1 ∧
        q ∣ 1 + 2 ^ n.factorization 2)).card ≤ B

/-- Simple-prime collisions: repeated odd primes `q ∣ p + 1` also dividing `r + 1` for some `r ∈ S`, `r ≠ p`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    4 ≤ S.card → ∀ p ∈ S,
      ((p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ q < p ∧ q ^ 2 ∣ n ∧ ¬ q ^ 2 ∣ p + 1 ∧
        ∃ r ∈ S, r ≠ p ∧ q < r ∧ q ∣ r + 1)).card ≤ B

/-- Repeated-component collisions: repeated odd primes `q ∣ p + 1` also dividing `1 + r ^ v_r(n)` for a repeated odd `r ≠ p`. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    4 ≤ S.card → ∀ p ∈ S,
      ((p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ q < p ∧ q ^ 2 ∣ n ∧ ¬ q ^ 2 ∣ p + 1 ∧
        ∃ r ∈ n.primeFactors.erase p, r ≠ 2 ∧ r ≠ q ∧ 2 ≤ n.factorization r ∧
          q ∣ 1 + r ^ n.factorization r)).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H1_R1.H2 := by
  classical
  rintro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ ⟨B₃, hB₃⟩
  refine ⟨B₁ + B₂ + B₃, ?_⟩
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  intro hS p hpS
  have hp_pf : p ∈ n.primeFactors := (Finset.mem_filter.mp hpS).1
  have hp2 : p ≠ 2 := (Finset.mem_filter.mp hpS).2.1
  have hpe1 : n.factorization p = 1 := (Finset.mem_filter.mp hpS).2.2
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  set A := (p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ ¬ q ^ 2 ∣ p + 1 ∧
    ∃ r ∈ n.primeFactors.erase p, q ∣ 1 + r ^ n.factorization r)
  set A₁ := (p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ q < p ∧ q ^ 2 ∣ n ∧ ¬ q ^ 2 ∣ p + 1 ∧
    q ∣ 1 + 2 ^ n.factorization 2)
  set A₂ := (p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ q < p ∧ q ^ 2 ∣ n ∧ ¬ q ^ 2 ∣ p + 1 ∧
    ∃ r ∈ S, r ≠ p ∧ q < r ∧ q ∣ r + 1)
  set A₃ := (p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ q < p ∧ q ^ 2 ∣ n ∧ ¬ q ^ 2 ∣ p + 1 ∧
    ∃ r ∈ n.primeFactors.erase p, r ≠ 2 ∧ r ≠ q ∧ 2 ≤ n.factorization r ∧
      q ∣ 1 + r ^ n.factorization r)
  have hprod := prod_eq_two_mul hn
  have hsub : A ⊆ (A₁ ∪ A₂) ∪ A₃ := by
    intro q hqA
    obtain ⟨hq_pf, hq2, hqnsq, r, hr_er, hqr⟩ := Finset.mem_filter.mp hqA
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    have hqp_dvd : q ∣ p + 1 := Nat.dvd_of_mem_primeFactors hq_pf
    have hq_lt_p : q < p := lt_of_odd_prime_dvd_succ hq hq2 hp hp2 hqp_dvd
    have hq_sq_n : q ^ 2 ∣ n := by
      have hfactor : (1 + p ^ n.factorization p) * (1 + r ^ n.factorization r) ∣ 2 * n := by
        rw [← hprod, ← Finset.mul_prod_erase n.primeFactors (fun t => 1 + t ^ n.factorization t) hp_pf]
        exact Nat.mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _ hr_er)
      have hqp_pow : q ∣ 1 + p ^ n.factorization p := by
        rw [hpe1, pow_one, Nat.add_comm]
        exact hqp_dvd
      have hq2_2n : q ^ 2 ∣ 2 * n := by
        rw [pow_two]
        exact (Nat.mul_dvd_mul hqp_pow hqr).trans hfactor
      have hcop : Nat.Coprime (q ^ 2) 2 :=
        ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_left 2
      exact hcop.dvd_of_dvd_mul_left hq2_2n
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hr2 : r = 2
    · subst hr2
      left; left
      exact Finset.mem_filter.mpr ⟨hq_pf, hq2, hq_lt_p, hq_sq_n, hqnsq, hqr⟩
    · have hr_pf : r ∈ n.primeFactors := Finset.mem_of_mem_erase hr_er
      have hrp : r ≠ p := (Finset.mem_erase.mp hr_er).1
      have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_pf
      have hre_pos : 1 ≤ n.factorization r := by
        have hne0 : n.factorization r ≠ 0 :=
          Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
        omega
      by_cases hre1 : n.factorization r = 1
      · left; right
        have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hr_pf, hr2, hre1⟩
        have hqr_succ : q ∣ r + 1 := by
          rw [hre1, pow_one, Nat.add_comm] at hqr
          exact hqr
        have hq_lt_r : q < r := lt_of_odd_prime_dvd_succ hq hq2 hr hr2 hqr_succ
        exact Finset.mem_filter.mpr ⟨hq_pf, hq2, hq_lt_p, hq_sq_n, hqnsq, r, hrS, hrp, hq_lt_r, hqr_succ⟩
      · right
        have hre2 : 2 ≤ n.factorization r := by omega
        have hrq : r ≠ q := by
          rintro rfl
          have hpow : r ∣ r ^ n.factorization r := dvd_pow_self r (by omega)
          have h1 : r ∣ 1 := by
            have := Nat.dvd_sub hqr hpow
            rwa [Nat.add_sub_cancel] at this
          exact hr.not_dvd_one h1
        exact Finset.mem_filter.mpr ⟨hq_pf, hq2, hq_lt_p, hq_sq_n, hqnsq, r, hr_er, hr2, hrq, hre2, hqr⟩
  have h1 : A₁.card ≤ B₁ := by convert hB₁ n hn hS p hpS
  have h2 : A₂.card ≤ B₂ := by convert hB₂ n hn hS p hpS
  have h3 : A₃.card ≤ B₃ := by convert hB₃ n hn hS p hpS
  have hcard : A.card ≤ A₁.card + A₂.card + A₃.card := by
    calc
      A.card ≤ ((A₁ ∪ A₂) ∪ A₃).card := Finset.card_le_card hsub
      _ ≤ (A₁ ∪ A₂).card + A₃.card := Finset.card_union_le _ _
      _ ≤ A₁.card + A₂.card + A₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R2
