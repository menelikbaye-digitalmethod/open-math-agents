import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H1_R2

/-! A telescoping bound for the product over repeated odd prime powers. -/

open Finset

private lemma tail_bound (S : Finset ℕ) (e : ℕ → ℕ) (m : ℕ)
    (h : ∀ p ∈ S, m < p ∧ 2 ≤ e p) :
    m * (∏ p ∈ S, (1 + p ^ e p)) ≤ (m + 1) * ∏ p ∈ S, p ^ e p := by
  induction S using Finset.induction_on_min generalizing m with
  | empty => simp
  | insert p S hmin ih =>
    obtain ⟨hmp, he⟩ := h p (mem_insert_self ..)
    have hp : p ∉ S := fun hs => (lt_irrefl p) (hmin p hs)
    have ht := ih p (fun q hq => ⟨hmin q hq, (h q (mem_insert_of_mem hq)).2⟩)
    have hx := Nat.pow_le_pow_right (by omega : 0 < p) he
    have localBound : m * (1 + p ^ e p) * (p + 1) ≤ (m + 1) * p ^ e p * p := by
      nlinarith only [hx, Nat.mul_le_mul_right (p + 1) (show m + 1 ≤ p by omega),
        Nat.mul_le_mul_right (p ^ e p) (show m + 1 ≤ p by omega)]
    rw [prod_insert hp, prod_insert hp]
    apply Nat.le_of_mul_le_mul_right (c := p) _ (by omega)
    calc
      _ = (m * (1 + p ^ e p)) * (p * ∏ q ∈ S, (1 + q ^ e q)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
      _ = (m * (1 + p ^ e p) * (p + 1)) * ∏ q ∈ S, q ^ e q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ localBound
      _ = _ := by ring

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H1_R2.H1 := by
  intro P e h
  have tail (S : Finset ℕ) (hs : S ⊆ P) (hn : 3 ∉ S) :=
    tail_bound S e 4 (by
      intro p hp
      obtain ⟨pr, lo, he⟩ := h p (hs hp)
      have h3 : p ≠ 3 := fun eq => hn (eq ▸ hp)
      have h4 : p ≠ 4 := fun eq => (by decide : ¬ Nat.Prime 4) (eq ▸ pr)
      exact ⟨by omega, he⟩)
  by_cases hm : 3 ∈ P
  · have ht := tail (P.erase 3) (erase_subset ..) (by simp)
    have hx := Nat.pow_le_pow_right (by decide : 0 < 3) (h 3 hm).2.2
    have hf : 9 * (1 + 3 ^ e 3) ≤ 10 * 3 ^ e 3 := by omega
    rw [← mul_prod_erase P (fun p => 1 + p ^ e p) hm,
      ← mul_prod_erase P (fun p => p ^ e p) hm]
    nlinarith only [Nat.mul_le_mul hf ht]
  · have ht := tail P (fun _ hp => hp) hm
    omega
