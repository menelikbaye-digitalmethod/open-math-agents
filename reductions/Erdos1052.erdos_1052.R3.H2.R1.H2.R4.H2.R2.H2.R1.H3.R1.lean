import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R1
import Mathlib.Tactic

/-!
For each odd prime p dividing a unitary perfect number, the exponent of p
is the sum of the multiplicities supplied by the blocks q^v_q(n) + 1.
Only blocks divisible by p contribute. A bound for the number of these
blocks and a bound for an individual multiplicity therefore suffice.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R1_H3_R1

/-- Bound the number of distinct prime-power blocks supplying an odd prime. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 12 ≤ n.primeFactors.card →
    Even (padicValNat 2 n) → ∀ p ∈ n.primeFactors, p ≠ 2 →
      (n.primeFactors.filter (fun q => p ∣ q ^ n.factorization q + 1)).card ≤ D

/-- Bound the multiplicity supplied by one prime-power block. -/
def H2 : Prop :=
  ∃ V : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 12 ≤ n.primeFactors.card →
    Even (padicValNat 2 n) → ∀ p ∈ n.primeFactors, p ≠ 2 →
      ∀ q ∈ n.primeFactors, p ∣ q ^ n.factorization q + 1 →
        (q ^ n.factorization q + 1).factorization p ≤ V

theorem supplier_sum {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ≠ 2) :
    n.factorization p =
      ∑ q ∈ n.primeFactors.filter (fun q => p ∣ q ^ n.factorization q + 1),
        (q ^ n.factorization q + 1).factorization p := by
  have prod := (OMA.Erdos1052CardinalityToolbox.sum_udiv_eq_prod hn.2.ne').symm.trans
    (OMA.Erdos1052CardinalityToolbox.sum_udiv_of_isUnitaryPerfect hn).2
  have balance := congrArg (fun z : ℕ => z.factorization p) prod
  have two : (2 : ℕ).factorization p = 0 := by
    rw [Nat.prime_two.factorization, Finsupp.single_eq_of_ne hp]
  have total : (∑ q ∈ n.primeFactors, (q ^ n.factorization q + 1).factorization p) =
      n.factorization p := by
    simpa only [Nat.add_comm 1, Nat.factorization_prod_apply
      (g := fun q : ℕ => q ^ n.factorization q + 1) (fun _ _ => Nat.succ_ne_zero _),
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
      two, zero_add] using balance
  rw [← total]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro q hq habsent
  exact Nat.factorization_eq_zero_of_not_dvd
    (fun hdiv => habsent (Finset.mem_filter.mpr ⟨hq, hdiv⟩))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R1.H3 := by
  rintro ⟨D, hD⟩ ⟨V, hV⟩
  refine ⟨D * V, fun n hn hc he p hp hodd => ?_⟩
  rw [supplier_sum hn hodd]
  calc
    _ ≤ ∑ q ∈ n.primeFactors.filter (fun q => p ∣ q ^ n.factorization q + 1), V := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hq, hdiv⟩ := Finset.mem_filter.mp hq
      exact hV n hn hc he p hp hodd q hq hdiv
    _ ≤ D * V := by
      simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using
        Nat.mul_le_mul_right V (hD n hn hc he p hp hodd)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R1_H3_R1
