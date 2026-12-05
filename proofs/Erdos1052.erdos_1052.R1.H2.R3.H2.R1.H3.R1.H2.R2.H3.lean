import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R2
import Mathlib

/-!
The unitary-product formula counts at least one factor of 2 per odd prime,
plus one for each simple prime in each indicated residue class. Omitting
the prime 2 strictly decreases abundancy. Compare the restricted sibling
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R2.H3 for the case when
the odd part is not squarefree. Neither estimate depends on this condition.
-/

private theorem simple_weight {p : ℕ} (hp : p.Prime) (h : p ≠ 2) :
    (if p % 8 = 7 then 1 else 0) + (if p % 4 = 3 then 1 else 0) + 1 ≤ (1+p).factorization 2 := by
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two h)
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (n := 1 + p) (by omega)).mp
  by_cases h8 : p % 8 = 7 <;> by_cases h4 : p % 4 = 3 <;>
    simp only [h8,h4,ite_true,ite_false] <;> apply Nat.dvd_of_mod_eq_zero <;> norm_num <;> omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R2.H3 := by
  intro n hn
  dsimp only
  set P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hv := Nat.factorization_def n Nat.prime_two
  have ha := OMA.R_Erdos1052_erdos_1052_R1_H2_R3.one_le_padicValNat_two hn
  have ht : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn.2.ne'⟩
  have hsplit : n.primeFactors.erase 2 = P ∪ Q := by
    ext i
    simp only [P, Q, Finset.mem_filter, Finset.mem_erase, Finset.mem_union]
    tauto
  have hd : Disjoint P Q := Finset.disjoint_left.mpr fun i hP hQ =>
    (Finset.mem_filter.mp hQ).2.2 (Finset.mem_filter.mp hP).2.2
  constructor
  · have h := congrArg (fun m : ℕ => m.factorization 2) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by norm_num) hn.2.ne', Finsupp.add_apply, Nat.prime_two.factorization_self,
      ← Finset.add_sum_erase _ _ ht, hsplit, Finset.sum_union hd] at h
    have hp : (P.filter (fun p => p % 8 = 7)).card + (P.filter (fun p => p % 4 = 3)).card + P.card ≤
        ∑ p ∈ P, (1+p^n.factorization p).factorization 2 := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hm, h2, he⟩ := Finset.mem_filter.mp hi
      rw [he, pow_one]
      exact simple_weight (Nat.prime_of_mem_primeFactors hm) h2
    have hq : Q.card ≤ ∑ q ∈ Q, (1+q^n.factorization q).factorization 2 := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hm,h2,_⟩ := Finset.mem_filter.mp hi
      obtain ⟨j,hj⟩ := ((Nat.prime_of_mem_primeFactors hm).odd_of_ne_two h2).pow (n := n.factorization i)
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨j+1,by omega⟩
    omega
  · have eq := OMA.R_Erdos1052_erdos_1052_R1_H2_R3.odd_balance_eq hn ha
    rw [hsplit, Finset.prod_union hd, Finset.prod_union hd, pow_succ] at eq
    have hp1 : ∏ p ∈ P, (1 + p^n.factorization p) = ∏ p ∈ P, (p+1) :=
      Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2.2, pow_one, add_comm]
    have hp2 : ∏ p ∈ P, p^n.factorization p = ∏ p ∈ P, p :=
      Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2.2, pow_one]
    rw [hp1,hp2] at eq
    have hq : ∏ q ∈ Q, q^n.factorization q ≤ ∏ q ∈ Q, (1+q^n.factorization q) := Finset.prod_le_prod' fun i _ => by omega
    have hqp : 0 < ∏ q ∈ Q, q^n.factorization q := Finset.prod_pos fun i hi =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hi).1).pos _
    have hpp : 0 < ∏ p ∈ P, p := Finset.prod_pos fun i hi => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hi).1).pos
    by_contra! hge
    let Y := (∏ p ∈ P, p) * (∏ q ∈ Q, q^n.factorization q)
    let t := 2 ^ padicValNat 2 n
    have hY : 0 < Y := Nat.mul_pos hpp hqp
    have hmul := Nat.mul_le_mul_left (1+t) (Nat.mul_le_mul hge hq)
    have hh : (1+t) * (2*Y) ≤ t*2*Y := by
      dsimp only [Y]
      rw [← mul_assoc 2, ← eq]
      exact hmul
    nlinarith only [hh,hY]
