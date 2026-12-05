import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1

/-!
The forced-factor calculation and explicit residual-set construction are
adapted from @npnelson's OMA.E1052.Thirteen in the canonical parent reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.
The construction retains membership of 23 before removing it. The present
step then records the normalized balance, binary exponent lower bound, and
remaining 3-adic budget requested by the reduction of @sauronsoul-bit.
-/

namespace OMA.RobThirteenTwentyThree

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one)

private theorem forced_subset {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ({5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ) ⊆ P := by
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := 13) Nat.prime_three) E
  have p398581 := seed 398581 (by norm_num) (by decide) (by decide) (by decide)
  have p17 := child 17 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
  have p19 := child 19 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
  have p617 := child 617 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
  have p103 := child 103 (by norm_num) (by decide) (by decide) _ p617 (by decide)
  have p13 := child 13 (by norm_num) (by decide) (by decide) _ p103 (by decide)
  have p7 := child 7 (by norm_num) (by decide) (by decide) _ p13 (by decide)
  have p5 := child 5 (by norm_num) (by decide) (by decide) _ p19 (by decide)
  simp [insert_subset_iff, *]

theorem normalized_thirteen_twenty_three :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  intro n hn unique he h23 h11
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 →
      n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((unique r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at bal
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let forced : Finset ℕ := {5, 7, 13, 17, 19, 103, 617, 398581}
  have hforced : forced ⊆ P := forced_subset hP bal
  have h23n : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h23, hn0⟩
  have h23P : 23 ∈ P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, h23n⟩, by norm_num⟩
  let F : Finset ℕ := insert 23 forced
  have hF : F ⊆ P := Finset.insert_subset_iff.mpr ⟨h23P, hforced⟩
  let Q := P \ F
  have hQsub : Q ⊆ n.primeFactors := by
    intro p hp
    exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.sdiff_subset hp)).1
  have hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧
      p ∉ ({3, 5, 7, 11, 13, 17, 19, 23, 103, 617, 398581} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpP, hpF⟩ := Finset.mem_sdiff.mp hp
    have hp3 : p ≠ 3 := fun h =>
      (Finset.mem_filter.mp hpP).2 (Finset.mem_singleton.mpr h)
    have hp11 : p ≠ 11 := by
      intro h
      subst p
      exact h11 (Nat.dvd_of_mem_primeFactors (hQsub hp))
    refine ⟨(hP p hpP).1, (hP p hpP).2, ?_⟩
    simp only [F, forced, Finset.mem_insert, Finset.mem_singleton, not_or] at hpF ⊢
    tauto
  have E : (2 ^ a + 1) * 2 ^ 18 * ∏ p ∈ Q, (p + 1) =
      2 ^ (a + 1) * (3 ^ 8 * 23) * ∏ p ∈ Q, p := by
    rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hF,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hF] at bal
    have num : (∏ p ∈ F, (p + 1)) = 148738196750008320 := by decide +kernel
    have den : (∏ p ∈ F, p) = 85621086815900545 := by decide +kernel
    rw [num, den] at bal
    change (2 ^ a + 1) * (1 + 3 ^ 13) *
        ((∏ p ∈ Q, (p + 1)) * 148738196750008320) =
      2 ^ (a + 1) * 3 ^ 13 * ((∏ p ∈ Q, p) * 85621086815900545) at bal
    nlinarith only [bal]
  have hnq (p : ℕ) (hp : p ∈ Q) := (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hnq
  have ha : 17 ≤ a := by
    have hd : 2 ^ 18 ∣ 2 ^ (a + 1) * (3 ^ 8 * 23) * ∏ p ∈ Q, p := by
      rw [← E]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have v := (Nat.factorization_le_iff_dvd
      (by norm_num : 2 ^ 18 ≠ 0) (by positivity)).mpr hd 2
    have hz : ∑ p ∈ Q, p.factorization 2 = 0 := Finset.sum_eq_zero fun p hp =>
      Nat.factorization_eq_zero_of_not_dvd (fun hd => (hQ p hp).2.1
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hQ p hp).1).mp hd).symm)
    have hodd : (3 ^ 8 * 23).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by norm_num),
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_prod_apply hnq,
      Nat.factorization_pow_self Nat.prime_two, hz, hodd] at v
    omega
  have budget : (∑ p ∈ Q, (p + 1).factorization 3) ≤ 8 := by
    have hd : (∏ p ∈ Q, (p + 1)) ∣
        2 ^ (a + 1) * (3 ^ 8 * 23) * ∏ p ∈ Q, p := E ▸ dvd_mul_left _ _
    have hshift (p : ℕ) (_ : p ∈ Q) : p + 1 ≠ 0 := by omega
    have v := (Nat.factorization_le_iff_dvd
      (Finset.prod_ne_zero_iff.mpr hshift) (by positivity)).mpr hd 3
    have hq3 (p : ℕ) (hp : p ∈ Q) : p.factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd => (hQ p hp).2.2
        (Finset.mem_insert.mpr (Or.inl
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ p hp).1).mp hd).symm)))
    have hz : ∑ p ∈ Q, p.factorization 3 = 0 := Finset.sum_eq_zero hq3
    have htwo : (2 ^ (a + 1)).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd
        (fun hd => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd))
    have h23zero : (23 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    have hconst : (3 ^ 8 * 23).factorization 3 = 8 := by
      rw [Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        Nat.factorization_pow_self Nat.prime_three, h23zero]
    rw [Nat.factorization_prod_apply hshift,
      Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by norm_num),
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_prod_apply hnq,
      htwo, hconst, hz] at v
    simpa using v
  refine ⟨Q, hQ, ha, ?_, budget⟩
  simpa only [mul_assoc] using E

end OMA.RobThirteenTwentyThree

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1.H1 :=
  OMA.RobThirteenTwentyThree.normalized_thirteen_twenty_three
