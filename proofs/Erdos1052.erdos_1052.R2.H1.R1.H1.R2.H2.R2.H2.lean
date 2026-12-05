import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2

/-!
# Scratch proofs for Erdos1052.R2.H1.R1.H1.R2.H2.{R2, R3} H1 and H2
-/

namespace Scratch1052R2H1R1H1R2H2

open scoped BigOperators

private lemma prod_odd_of_forall_odd_fn {S : Finset ℕ} {f : ℕ → ℕ} (h : ∀ q ∈ S, Odd (f q)) :
    Odd (∏ q ∈ S, f q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self _ _)).mul
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem r2_h2 :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
      let c := ∏ p ∈ R, p ^ n.factorization p
      Odd c ∧ ∀ p ∈ R, p.Prime ∧ 3 ≤ p ∧ 2 ≤ n.factorization p := by
  intro n _ R c
  have hR : ∀ p ∈ R, p.Prime ∧ 3 ≤ p ∧ 2 ≤ n.factorization p := by
    intro p hp
    obtain ⟨hpf, hp2, hne1⟩ := Finset.mem_filter.mp hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have hp3 : 3 ≤ p := by have := hpP.two_le; omega
    have hfac1 : 1 ≤ n.factorization p := by
      have hne0 : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hpf)
      omega
    exact ⟨hpP, hp3, by omega⟩
  have hcodd : Odd c := prod_odd_of_forall_odd_fn (f := fun p => p ^ n.factorization p) fun p hp => by
    obtain ⟨hpP, hp3, _⟩ := hR p hp
    exact (hpP.odd_of_ne_two (by omega)).pow
  exact ⟨hcodd, hR⟩

end Scratch1052R2H1R1H1R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2.H2 := Scratch1052R2H1R1H1R2H2.r2_h2
