import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1

-- Credit: @Rexarrior

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3

private theorem valProd (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q)
    (f : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ s, q ^ f q).factorization p = if p ∈ s then f p else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hs q hq).ne_zero)]
  trans ∑ q ∈ s, if q = p then f p else 0
  · apply Finset.sum_congr rfl
    intro q hq
    rw [(hs q hq).factorization_pow]
    by_cases h : q = p <;> simp [h]
  · simp

private theorem collision {n z Q : ℕ} (hn : n ≠ 0) (hz : z ≠ 0) (hQ : Q ≠ 0)
    (hbal : z * Q = 2 * n) :
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let C := ∏ p ∈ R, p ^ n.factorization p
    let T := z.primeFactors.filter (fun p => z.factorization p ≠ 1)
    let U := z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q)
    Nat.gcd C z ∣ (∏ p ∈ T, p ^ z.factorization p) * (∏ p ∈ U, p ^ 1) := by
  classical
  intro R C T U
  have hr : ∀ p ∈ R, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have ht : ∀ p ∈ T, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have hu : ∀ p ∈ U, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have hc : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hr p hp).ne_zero
  have htn : (∏ p ∈ T, p ^ z.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (ht p hp).ne_zero
  have hun : (∏ p ∈ U, p ^ 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hu p hp).ne_zero
  apply (Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left hc) (mul_ne_zero htn hun)).mp
  intro p
  rw [Nat.factorization_gcd hc hz, Nat.factorization_mul htn hun]
  change min (C.factorization p) (z.factorization p) ≤ _ + _
  rw [show C.factorization p = _ from valProd R hr (fun q => n.factorization q) p,
    valProd T ht (fun q => z.factorization q) p, valProd U hu (fun _ => 1) p]
  by_cases hpr : p ∈ R
  · simp only [if_pos hpr]
    obtain ⟨hp, hp2, hne⟩ := Finset.mem_filter.mp hpr
    have pp := Nat.prime_of_mem_primeFactors hp
    by_cases hpz : p ∈ z.primeFactors
    · by_cases e : z.factorization p = 1
      · have eqv := congrArg (fun x : ℕ => x.factorization p) hbal
        simp only [Nat.factorization_mul hz hQ, Nat.factorization_mul (by decide : 2 ≠ 0) hn,
          Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_apply, Ne.symm hp2,
          if_false, zero_add, e] at eqv
        have hd : p ∣ Q := pp.dvd_iff_one_le_factorization hQ |>.mpr (by omega)
        have hm : p ∈ U := Finset.mem_filter.mpr ⟨hpz,e,hd⟩
        simp [hm,e]
      · have hm : p ∈ T := Finset.mem_filter.mpr ⟨hpz,e⟩
        simp only [if_pos hm]
        omega
    · have he : z.factorization p = 0 := Finsupp.notMem_support_iff.mp hpz
      simp [he]
  · simp [hpr]

/-- Bound the product of full prime powers occurring at least twice in the seed. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let z := 2 ^ n.factorization 2 + 1
    4 ≤ S.card → (∏ p ∈ z.primeFactors.filter (fun p => z.factorization p ≠ 1),
      p ^ z.factorization p) ≤ A

/-- Bound the product of simple seed primes also supplied by an odd unitary factor. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let z := 2 ^ n.factorization 2 + 1
    let Q := ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)
    4 ≤ S.card → (∏ p ∈ z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q),
      p) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 2 (A * B), fun n hn hs => ?_⟩
  let z := 2 ^ n.factorization 2 + 1
  let Q := ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)
  by_cases he : 2 ∈ n.primeFactors
  · obtain ⟨hnpos, hsum⟩ :=
      OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
    rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
    have bal : z * Q = 2 * n := by
      simpa only [z, Q, add_comm (2 ^ n.factorization 2) 1,
        Finset.mul_prod_erase _ (fun q => 1 + q ^ n.factorization q) he] using hsum
    have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => by dsimp; positivity
    have hd := collision hnpos.ne' (show z ≠ 0 by dsimp [z]; positivity) hQ bal
    have hpos : 0 < (∏ p ∈ z.primeFactors.filter (fun p => z.factorization p ≠ 1),
        p ^ z.factorization p) *
        (∏ p ∈ z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q), p ^ 1) := by
      apply Nat.mul_pos <;> apply Finset.prod_pos <;> intro p hp <;>
        exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
    exact (Nat.le_of_dvd hpos hd).trans ((by
      simpa only [pow_one] using Nat.mul_le_mul (hA n hn hs) (hB n hn hs) : _ ≤ A * B).trans
        (Nat.le_max_right _ _))
  · have h0 : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp he
    simp only [h0, pow_zero]
    exact (Nat.gcd_le_right _ (by decide : 0 < 1 + 1)).trans (Nat.le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3
