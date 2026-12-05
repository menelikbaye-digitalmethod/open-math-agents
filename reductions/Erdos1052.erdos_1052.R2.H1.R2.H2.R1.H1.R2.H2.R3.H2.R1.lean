import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R3

-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R3.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R3.H2
-- Credit: @eilamc14

/-! Reduce the order-count bound to sources of repeated target primes.
Separate their simple sources from the remaining sources. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R3_H2_R1

open scoped Classical
open Finset
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

private theorem supplier_of_order {p q e : ℕ} (hp : p.Prime) (hqp : ¬ p ∣ q)
    (hD : orderOf (q : ZMod p) ∣ 2*(e%(p-1)))
    (hnD : ¬ orderOf (q : ZMod p) ∣ e%(p-1)) : p ∣ 1 + q^e := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hq : (q : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hqp
  have hpow : (q : ZMod p) ^ (p-1) = 1 := ZMod.pow_card_sub_one_eq_one hq
  have hmod : (q : ZMod p) ^ e = (q : ZMod p) ^ (e % (p-1)) := by
    conv_lhs => rw [← Nat.mod_add_div e (p-1), pow_add, pow_mul, hpow]
    simp
  have hsquare : ((q : ZMod p) ^ (e % (p-1))) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm]
    exact orderOf_dvd_iff_pow_eq_one.mp hD
  have hne : (q : ZMod p) ^ (e % (p-1)) ≠ 1 := by
    intro h
    exact hnD (orderOf_dvd_iff_pow_eq_one.mpr h)
  have hneg : (q : ZMod p) ^ (e % (p-1)) = -1 := by
    rcases (sq_eq_one_iff).mp hsquare with h | h
    · exact (hne h).elim
    · exact h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hmod, hneg]
  ring

private theorem supplier_count {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) :
    (n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q)).card ≤ n.factorization p := by
  classical
  let F := n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q)
  obtain ⟨pos, bal⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod pos.ne'] at bal
  have hpow : p ^ F.card ∣ 2 * n := by
    rw [← bal, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have hle := (hp.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp hpow
  have hnot : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) pos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnot, zero_add] at hle
  exact hle

def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n →
      ((n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q)).filter
        (fun q => n.factorization q = 1)).card ≤ K

def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n →
      ((n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q)).filter
        (fun q => n.factorization q ≠ 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R3.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 1 (A + B), ?_⟩
  intro n hn hcard p hp hp2
  let F := n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q)
  let good (q : ℕ) := orderOf (q : ZMod p) ≠ 0 ∧
    orderOf (q : ZMod p) ∣ 2 * (n.factorization q % (p - 1)) ∧
    ¬ orderOf (q : ZMod p) ∣ (n.factorization q % (p - 1))
  let O := n.primeFactors.filter (fun q => q ≠ p ∧ Odd (n.factorization q % (p - 1)) ∧ good q)
  let E := n.primeFactors.filter (fun q => q ≠ p ∧ Even (n.factorization q % (p - 1)) ∧ good q)
  have intoF {q : ℕ} (hq : q ∈ n.primeFactors) (hne : q ≠ p) (hg : good q) : q ∈ F := by
    have qp := (Nat.mem_primeFactors.mp hq).1
    have hnd : ¬ p ∣ q := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp qp).mp hd).symm
    exact Finset.mem_filter.mpr ⟨hq, supplier_of_order hp hnd hg.2.1 hg.2.2⟩
  have hsub : O ∪ E ⊆ F := by
    intro q hq
    rcases Finset.mem_union.mp hq with ho | he
    · obtain ⟨hm, hne, _, hg⟩ := Finset.mem_filter.mp ho
      exact intoF hm hne hg
    · obtain ⟨hm, hne, _, hg⟩ := Finset.mem_filter.mp he
      exact intoF hm hne hg
  have hdis : Disjoint O E := by
    apply Finset.disjoint_left.mpr
    intro q ho he
    have h₁ := (Finset.mem_filter.mp ho).2.2.1
    have h₂ := (Finset.mem_filter.mp he).2.2.1
    have ho := Nat.odd_iff.mp h₁
    have he := Nat.even_iff.mp h₂
    omega
  change O.card + (if p % 4 = 1 then E.card else 0) ≤ max 1 (A + B)
  have hcount : O.card + E.card ≤ F.card := by
    rw [← Finset.card_union_of_disjoint hdis]
    exact Finset.card_le_card hsub
  have hchoose : (if p % 4 = 1 then E.card else 0) ≤ E.card := by split <;> simp
  apply (Nat.add_le_add_left hchoose _).trans (hcount.trans ?_)
  by_cases hrep : p ^ 2 ∣ n
  · have ha := hA n hn hcard p hp hp2 hrep
    have hb := hB n hn hcard p hp hp2 hrep
    have hpart := Finset.card_filter_add_card_filter_not (s := F) (fun q => n.factorization q = 1)
    rw [← hpart]
    exact (Nat.add_le_add ha hb).trans (le_max_right _ _)
  · have hv : n.factorization p ≤ 1 := by
      have := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hrep
      omega
    exact (supplier_count hn hp hp2).trans (hv.trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R3_H2_R1
