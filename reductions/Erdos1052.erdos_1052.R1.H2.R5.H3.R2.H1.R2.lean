import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2

/-! Bound the contribution of repeated odd prime powers in the unitary divisor product. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H1_R2

open Finset

/-- The factor at three contributes at most 10/9. For the remaining primes,
bound each ratio by p² / (p² - 1) and telescope over the integers from five. -/
def H1 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ 2 ≤ e p) →
    18 * (∏ p ∈ P, (1 + p ^ e p)) ≤ 25 * ∏ p ∈ P, p ^ e p

/-- Bound the number of components when the odd primes occurring to exponent
one already supply a unitary abundancy factor of at least 32/25. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    32 * (∏ p ∈ S, p) ≤ 25 * (∏ p ∈ S, (1 + p)) → n.primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2.H1 := by
  intro hrep hcard
  obtain ⟨K, hK⟩ := hcard
  have hf := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨max 2 A, ?_⟩
  intro n hn
  dsimp only
  intro hthree hv ha hseed heven hexact
  by_cases hsmall : padicValNat 2 n ≤ 2
  · exact hsmall.trans (le_max_left _ _)
  have hn0 := hn.2.ne'
  have h9 : 3 ^ 2 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mpr hv
  let O := n.primeFactors.erase 2
  let S := O.filter (fun p => n.factorization p = 1)
  let R := O.filter (fun p => ¬ n.factorization p = 1)
  have hs : S = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := by
    ext p
    simp [S, O, and_assoc, and_comm, and_left_comm]
  have htwo : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, htwo]
    omega
  have split (f : ℕ → ℕ) : (∏ p ∈ n.primeFactors, f p) =
      f 2 * ((∏ p ∈ S, f p) * ∏ p ∈ R, f p) := by
    rw [show (∏ p ∈ S, f p) * ∏ p ∈ R, f p = ∏ p ∈ O, f p from
      Finset.prod_filter_mul_prod_filter_not O (fun p => n.factorization p = 1) f]
    exact (Finset.mul_prod_erase _ _ hm).symm
  have hone (p : ℕ) (hp : p ∈ S) : n.factorization p = 1 := (mem_filter.mp hp).2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  rw [split] at hself hbal
  conv_rhs at hbal => rw [← hself]
  have hS₁ : (∏ p ∈ S, (1 + p ^ n.factorization p)) = ∏ p ∈ S, (1 + p) :=
    prod_congr rfl fun p hp => by rw [hone p hp, pow_one]
  have hS₂ : (∏ p ∈ S, p ^ n.factorization p) = ∏ p ∈ S, p :=
    prod_congr rfl fun p hp => by rw [hone p hp, pow_one]
  rw [hS₁, hS₂, htwo] at hbal
  have hR := hrep R (fun p => n.factorization p) (by
    intro p hp
    obtain ⟨hmem, hne⟩ := mem_filter.mp hp
    obtain ⟨hne2, hpn⟩ := mem_erase.mp hmem
    have pr := Nat.prime_of_mem_primeFactors hpn
    have hpos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpn)
    have := pr.two_le
    exact ⟨pr, by omega, by omega⟩)
  let t := 2 ^ padicValNat 2 n
  let D := ∏ p ∈ R, p ^ n.factorization p
  let C := ∏ p ∈ R, (1 + p ^ n.factorization p)
  let L := ∏ p ∈ S, p
  let U := ∏ p ∈ S, (1 + p)
  change (1 + t) * (U * C) = 2 * (t * (L * D)) at hbal
  change 18 * C ≤ 25 * D at hR
  have ht : 8 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ padicValNat 2 n)
  have hd : 0 < D := Finset.prod_pos fun p hp => by
    have hp' := (mem_erase.mp (mem_filter.mp hp).1).2
    exact pow_pos (Nat.prime_of_mem_primeFactors hp').pos _
  have bound : 32 * L ≤ 25 * U := by
    apply Nat.le_of_mul_le_mul_right (c := (1 + t) * D) _ (by positivity)
    calc
      32 * L * ((1 + t) * D) ≤ 36 * t * L * D := by
        have h : 32 * (1 + t) ≤ 36 * t := by omega
        nlinarith only [Nat.mul_le_mul_right (L * D) h]
      _ = (1 + t) * U * (18 * C) := by linarith only [congrArg (fun x : ℕ => 18 * x) hbal]
      _ ≤ (1 + t) * U * (25 * D) := Nat.mul_le_mul_left _ hR
      _ = 25 * U * ((1 + t) * D) := by ring
  have hk := hK n hn h9 (by simpa only [← hs] using bound)
  apply le_trans (hA ?_) (le_max_right _ _)
  exact ⟨n, Set.mem_biUnion (x := n.primeFactors.card) hk ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H1_R2
