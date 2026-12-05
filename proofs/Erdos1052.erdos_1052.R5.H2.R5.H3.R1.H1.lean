import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R5_H3_R1

open OMA.R_Erdos1052_erdos_1052_R5
open scoped BigOperators

private theorem cofactor (n q : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors) :
    let x := q ^ n.factorization q
    let m := n / x
    0 < m ∧ m.Coprime q ∧ x * m = n ∧
      (1 + x) * (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) = 2 * n ∧
      (q ≠ 2 → padicValNat 2 m = padicValNat 2 n) := by
  let S := n.primeFactors.erase q
  have hS : S ⊆ n.primeFactors := Finset.erase_subset _ _
  let y := ∏ p ∈ S, p ^ n.factorization p
  let x := q ^ n.factorization q
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hy0 : y ≠ 0 := ppart_ne_zero hS
  have hxy : x * y = n :=
    (Finset.mul_prod_erase _ _ hq).trans (prod_primeFactors_pow_self hn.2.ne')
  have hquot : n / x = y := calc
    n / x = (x * y) / x := congrArg (fun t => t / x) hxy.symm
    _ = y := Nat.mul_div_cancel_left _ (pow_pos hprime.pos _)
  have hyS : y.primeFactors = S := primeFactors_ppart hS
  have hyfac (p : ℕ) (hp : p ∈ S) : y.factorization p = n.factorization p := by
    rw [factorization_ppart hS, if_pos hp]
  have hcop : y.Coprime q := by
    apply Nat.Coprime.symm
    apply hprime.coprime_iff_not_dvd.mpr
    intro hd
    have hin := Nat.mem_primeFactors.mpr ⟨hprime, hd, hy0⟩
    rw [hyS] at hin
    exact (Finset.mem_erase.mp hin).1 rfl
  change 0 < n / x ∧ (n / x).Coprime q ∧ x * (n / x) = n ∧
    (1 + x) * (∏ p ∈ (n / x).primeFactors, (1 + p ^ (n / x).factorization p)) = 2 * n ∧
    (q ≠ 2 → padicValNat 2 (n / x) = padicValNat 2 n)
  rw [hquot]
  refine ⟨Nat.pos_of_ne_zero hy0, hcop, hxy, ?_, ?_⟩
  · rw [hyS, Finset.prod_congr rfl (fun p hp => by rw [hyfac p hp])]
    exact (Finset.mul_prod_erase _ _ hq).trans (prod_eq_two_mul hn)
  · intro hq2
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2 : 2 ∈ n.primeFactors := by
      apply Nat.mem_primeFactors.mpr
      exact ⟨Nat.prime_two, (padicValNat_dvd_iff_le hn.2.ne').2 (one_le_padicValNat_two hn), hn.2.ne'⟩
    simpa only [Nat.factorization_def _ Nat.prime_two] using
      hyfac 2 (Finset.mem_erase.mpr ⟨hq2.symm, h2⟩)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R5_H3_R1.H1 := by
  intro n q hn hq
  exact (cofactor n q hn hq).2.2.2.1
