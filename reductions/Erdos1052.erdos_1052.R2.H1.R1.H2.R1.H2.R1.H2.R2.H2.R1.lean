import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R2

/-!
# Binary and simple prime factors of a mixed shift

If the binary exponent of a shift is at most B and its simple prime divisors
are at most C, the quotient by the repeated prime-power contribution is
bounded by 2^B times the product of 1 through C.

Credit: @wkangg
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1

open Finset

private theorem small_shift {n p B C : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hp1 : n.factorization p = 1)
    (hTwo : 2 ∈ n.primeFactors) (hBin : (p + 1).factorization 2 ≤ B)
    (hSmall : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q ∣ p + 1 → q ≤ C) :
    p + 1 ≤ (2 ^ B * ∏ q ∈ Icc 1 C, q) *
      ∏ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1),
        q ^ (p + 1).factorization q := by
  let U := n.primeFactors.erase 2
  let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
  let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
  let F := S.filter (fun q => q ∣ p + 1)
  let f : ℕ → ℕ := fun q => q ^ (p + 1).factorization q
  have hSigma : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n :=
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have hDvd : p + 1 ∣ 2 * n := by
    rw [← hSigma]
    simpa [hp1, Nat.add_comm] using
      (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp)
  have hNZ : 2 * n ≠ 0 := mul_ne_zero (by decide) hn.2.ne'
  have hVal := (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero p) hNZ).mpr hDvd
  have hSup : (p + 1).primeFactors ⊆ n.primeFactors := by
    intro q hq
    have hqPrime := Nat.prime_of_mem_primeFactors hq
    have hqDvd := (Nat.dvd_of_mem_primeFactors hq).trans hDvd
    rcases hqPrime.dvd_mul.mp hqDvd with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hqPrime Nat.prime_two).mp h
      exact he.symm ▸ hTwo
    · exact Nat.mem_primeFactors.mpr ⟨hqPrime, h, hn.2.ne'⟩
  have hProd : ∏ q ∈ n.primeFactors, f q = p + 1 := by
    rw [← Finset.prod_subset hSup]
    · change (p + 1).factorization.prod (· ^ ·) = p + 1
      exact Nat.prod_factorization_pow_eq_self (Nat.succ_ne_zero p)
    · intro q _ hq
      have hz : (p + 1).factorization q = 0 := by
        rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hq
      simp [f, hz]
  have hR : U.filter (fun q => n.factorization q ≠ 1) = R := by
    ext q
    simp [U, R, and_assoc, and_left_comm, and_comm]
  have hS : U.filter (fun q => ¬ n.factorization q ≠ 1) = S := by
    ext q
    simp [U, S, and_assoc, and_left_comm, and_comm]
  have hSplit : (∏ q ∈ U, f q) = (∏ q ∈ R, f q) * (∏ q ∈ S, f q) := by
    rw [← hR, ← hS, Finset.prod_filter_mul_prod_filter_not]
  have hSimple : ∏ q ∈ S, f q = ∏ q ∈ F, q := by
    calc
      _ = ∏ q ∈ F, f q := (Finset.prod_subset (Finset.filter_subset _ _) (by
        intro q hq hnot
        have hd : ¬ q ∣ p + 1 := fun hd => hnot (Finset.mem_filter.mpr ⟨hq, hd⟩)
        simp [f, Nat.factorization_eq_zero_of_not_dvd hd])).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro q hq
        obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqn, hq2, hq1⟩ := Finset.mem_filter.mp hs
        have hqPrime := Nat.prime_of_mem_primeFactors hqn
        have hn2 : ¬ q ∣ 2 := fun hd2 => hq2 ((Nat.prime_dvd_prime_iff_eq hqPrime Nat.prime_two).mp hd2)
        have hUpper : (p + 1).factorization q ≤ (2 * n).factorization q := hVal q
        rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hn2, zero_add, hq1] at hUpper
        have hLower : 1 ≤ (p + 1).factorization q :=
          hqPrime.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd
        simp [f, le_antisymm hUpper hLower]
  have hFSub : F ⊆ Icc 1 C := by
    intro q hq
    obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hm, hq2, hq1⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hm).pos, hSmall q hm hq2 hq1 hd⟩
  have hFLe : (∏ q ∈ F, q) ≤ ∏ q ∈ Icc 1 C, q := by
    apply Finset.prod_le_prod_of_subset_of_one_le' hFSub
    intro q hq _
    exact (Finset.mem_Icc.mp hq).1
  have hEq : p + 1 = (2 ^ (p + 1).factorization 2 * ∏ q ∈ F, q) * ∏ q ∈ R, f q := by
    calc
      p + 1 = ∏ q ∈ n.primeFactors, f q := hProd.symm
      _ = (∏ q ∈ U, f q) * f 2 := (Finset.prod_erase_mul _ f hTwo).symm
      _ = _ := by
        rw [hSplit, hSimple]
        dsimp [f]
        ac_rfl
  exact hEq.le.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hBin) hFLe))

/-- Bound the mixed shifts with a large binary exponent. -/
def H1 : Prop :=
  ∃ B L : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
      2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
      let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
      let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
      let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
      4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      (A.filter (fun p => B < (p + 1).factorization 2)).card ≤ L

/-- At each bounded binary exponent, bound the mixed shifts with a large simple divisor. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ C L : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
      2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
      let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
      let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
      let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
      4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      (A.filter (fun p => (p + 1).factorization 2 ≤ B ∧ ∃ r ∈ S, C < r ∧ r ∣ p + 1)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨B, L1, h1⟩ h2
  obtain ⟨C, L2, h2⟩ := h2 B
  let M := 2 ^ B * ∏ q ∈ Icc 1 C, q
  refine ⟨M, L1 + L2, ?_⟩
  intro n hn hEven hSeed
  dsimp only
  intro hS hR ha
  classical
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
  let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
  let w (p : ℕ) := ∏ q ∈ R, q ^ (p + 1).factorization q
  let X := A.filter (fun p => B < (p + 1).factorization 2)
  let Y := A.filter (fun p => (p + 1).factorization 2 ≤ B ∧ ∃ r ∈ S, C < r ∧ r ∣ p + 1)
  change (A.filter (fun p => M * w p < p + 1)).card ≤ L1 + L2
  have hTwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hCover : A.filter (fun p => M * w p < p + 1) ⊆ X ∪ Y := by
    intro p hp
    obtain ⟨hpA, hpBig⟩ := Finset.mem_filter.mp hp
    by_cases hBin : B < (p + 1).factorization 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpA, hBin⟩)
    · by_cases hLarge : ∃ r ∈ S, C < r ∧ r ∣ p + 1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpA, Nat.le_of_not_gt hBin, hLarge⟩)
      · obtain ⟨hpn, _, hp1⟩ := Finset.mem_filter.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hpA).1).1
        have hSmall : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
            q ∣ p + 1 → q ≤ C := by
          intro q hq hq2 hq1 hd
          exact Nat.le_of_not_gt (fun h => hLarge ⟨q, Finset.mem_filter.mpr ⟨hq, hq2, hq1⟩, h, hd⟩)
        exact (not_lt_of_ge (small_shift hn hpn hp1 hTwo (Nat.le_of_not_gt hBin) hSmall) hpBig).elim
  exact (Finset.card_le_card hCover).trans ((Finset.card_union_le X Y).trans
    (Nat.add_le_add (h1 n hn hEven hSeed hS hR ha) (h2 n hn hEven hSeed hS hR ha)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1
