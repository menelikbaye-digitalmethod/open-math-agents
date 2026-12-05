import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1
-- Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R1.H2: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
# Step Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R1.H2

With `n = 2 ^ a X`, `X = ∏_R q ^ e_q ∏_S p`, the odd `1 + 2 ^ a` divides `2 ^ (a + 1) X`, hence `X = n / 2 ^ a`. For `q ∈ R`, `q ^ e_q` divides the right side, hence `(1 + q ^ e_q)` times the claimed cofactor, and it is coprime to `1 + q ^ e_q`.
-/

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R1
-- Credit: @SulkBash

namespace Erdos1052R2Lin

open Finset

lemma split (n : ℕ) : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∪ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  ext p
  simp only [mem_erase, mem_union, mem_filter]
  tauto

lemma disj (n : ℕ) : Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) := by
  rw [disjoint_filter]
  intro p _ h1 h2
  exact h2.2 h1.2

lemma two_mem {n : ℕ} (hn0 : n ≠ 0) (ha : 1 ≤ n.factorization 2) : 2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr ha, hn0⟩

lemma odd_two_pow_add_one {a : ℕ} (ha : 1 ≤ a) : ¬ 2 ∣ 1 + 2 ^ a := by
  have h2d : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  generalize 2 ^ a = w at h2d ⊢
  omega

lemma prod_S_pow (n : ℕ) : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p ^ n.factorization p = ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p :=
  prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one])

lemma n_eq {n : ℕ} (hn0 : n ≠ 0) (h2 : 2 ∈ n.primeFactors) :
    n = 2 ^ n.factorization 2 *
      ((∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by
  have h := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
  rw [← mul_prod_erase _ _ h2, split, prod_union (disj n), prod_S_pow, mul_comm (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p)] at h
  exact h.symm

end Erdos1052R2Lin

open Finset Erdos1052R2Lin in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1.H2 := by
  intro n hn
  dsimp only
  intro ha h
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha1 : 1 ≤ n.factorization 2 := by omega
  have h2 := two_mem hn0 ha1
  constructor
  · have hX : n / 2 ^ n.factorization 2 =
        (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p := by
      nth_rw 1 [n_eq hn0 h2]
      exact Nat.mul_div_cancel_left _ (by positivity)
    rw [hX, add_comm]
    have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 ^ (n.factorization 2 + 1)) :=
      Nat.Coprime.pow_right _
        (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (odd_two_pow_add_one ha1)))
    apply hcop.dvd_of_dvd_mul_left
    rw [← mul_assoc, ← h, mul_assoc]
    exact dvd_mul_right _ _
  · intro q hq
    have hqe : q ^ n.factorization q ∣
        (1 + 2 ^ n.factorization 2) * (∏ r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + r ^ n.factorization r)) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) := by
      rw [h]
      exact (Dvd.dvd.mul_left (dvd_prod_of_mem (fun q => q ^ n.factorization q) hq) _).mul_right _
    rw [← mul_prod_erase _ (fun r => 1 + r ^ n.factorization r) hq] at hqe
    have hre : (1 + 2 ^ n.factorization 2) *
        ((1 + q ^ n.factorization q) *
          ∏ r ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).erase q, (1 + r ^ n.factorization r)) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) =
        (1 + q ^ n.factorization q) * ((1 + 2 ^ n.factorization 2) *
          (∏ r ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).erase q, (1 + r ^ n.factorization r)) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) := by
      ring
    rw [hre] at hqe
    have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) :=
      Nat.coprime_comm.mp (Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _))
    exact hcop.dvd_of_dvd_mul_left hqe
