import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H1.R3
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical

private lemma od_m3 (p e : ℕ) (h : p % 3 = 2 ∧ Odd e) : 3 ∣ 1 + p ^ e := by
  obtain ⟨h2, s, rfl⟩ := h
  have h4 : 4 ^ s % 3 = 1 := by (rw [Nat.pow_mod]) <;> norm_num
  have hm : p ^ (2 * s + 1) % 3 = 2 := by
    rw [Nat.pow_mod, h2, pow_succ, pow_mul]
    norm_num
    omega
  exact Nat.dvd_of_mod_eq_zero (by omega)

private lemma od_card_fact (P : Finset ℕ) (f : ℕ → ℕ) (Q : ℕ → Prop) [DecidablePred Q] (q : ℕ)
    (hq : q.Prime) (hf : ∀ p ∈ P, f p ≠ 0) (hQ : ∀ p ∈ P, Q p → q ∣ f p) :
    (P.filter Q).card ≤ (∏ p ∈ P, f p).factorization q := by
  rw [Nat.factorization_prod hf, Finsupp.finset_sum_apply, Finset.card_filter]
  apply Finset.sum_le_sum
  intro p hp
  split_ifs with h
  · exact hq.factorization_pos_of_dvd (hf p hp) (hQ p hp h)
  · exact Nat.zero_le _

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R3.H1
  intro P e
  exact od_card_fact P (fun p => 1 + p ^ e p) _ 3 Nat.prime_three (fun p _ => by positivity)
    (fun p _ h => od_m3 p (e p) h)

end ODStep_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R3_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R3.H1 := ODStep_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R3_H1.leaf
