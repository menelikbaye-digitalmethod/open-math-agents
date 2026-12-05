import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2

/-!
For a unitary perfect number with 2-part `q` and odd part `m`, the unitary
divisor sum `s` of `m` satisfies `(1 + q) * s = 2 * q * m`. Thus an upper
bound `8 * s ≤ 15 * m` forces `q ≤ 15`, bounding the exponent of 2 by 3.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2

/-- If at most one odd prime divides exactly once, the unitary divisor sum
of the odd part is at most 15/8 times the odd part. The single exponent-one
factor contributes a ratio at most 4/3. For the remaining factors, the prime
3 contributes at most 10/9, and the primes at least 5 contribute together
at most 5/4 by telescoping the product of k²/(k²-1) over integers k ≥ 5.
The resulting bound (4/3)(10/9)(5/4) = 50/27 is even smaller than 15/8. -/
def H1 : Prop :=
  ∀ n : ℕ, (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ 1 →
    8 * (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ≤
      15 * (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p)

/-- The remaining open case has at least two odd primes of exponent one. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
      padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2.H2 := by
  rintro hOdd ⟨A, hMany⟩
  refine ⟨max 3 A, fun n hn => ?_⟩
  by_cases h : 2 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card
  · exact (hMany n hn h).trans (le_max_right _ _)
  apply le_trans _ (le_max_left 3 A)
  rw [← Nat.factorization_def n Nat.prime_two]
  by_contra! ha
  have hmem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  let q := 2 ^ n.factorization 2
  let m := ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p
  let s := ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
  have hm : q * m = n :=
    (Finset.mul_prod_erase _ _ hmem).trans
      (OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq hn.2.ne')
  have hs : (1 + q) * s = 2 * n :=
    (Finset.mul_prod_erase _ _ hmem).trans
      (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
  have hratio : 8 * s ≤ 15 * m := hOdd n (by omega)
  have hscaled := Nat.mul_le_mul_left (1 + q) hratio
  rw [← hm] at hs
  have hqm : q * m ≤ 15 * m := by nlinarith only [hs, hscaled]
  have hmpos : 0 < m := by
    by_contra! hz
    have : m = 0 := by omega
    simp [this] at hm
    exact hn.2.ne' hm.symm
  have hq : q ≤ 15 := Nat.le_of_mul_le_mul_right hqm hmpos
  have hlarge : 2 ^ 4 ≤ q := Nat.pow_le_pow_right (by decide) ha
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2
