import OMAStatements.S_mo_196106
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_196106.main := by
  classical
  intro s hs P N
  have hd : P.natDegree = s.card := by
    dsimp [P]
    rw [natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero i)]
    simp
  have hm : P.Monic := monic_prod_X_sub_C _ _
  have hl : N.leadingCoeff = (s.card : ℂ) := by
    dsimp [N]
    rw [leadingCoeff_derivative, hm.leadingCoeff, hd, one_mul]
  have hn : N ≠ 0 := derivative_ne_zero.mpr (hd.symm ▸ hs.card_ne_zero)
  have hsum (z : ℂ) (hz : z ∉ s) : N.eval z / P.eval z = ∑ a ∈ s, 1 / (z - a) := by
    change (derivative (∏ a ∈ s, (X - C a))).eval z /
      (∏ a ∈ s, (X - C a)).eval z = _
    clear hn hl hm hd N P hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hza : z - a ≠ 0 := sub_ne_zero.mpr (fun h => hz (h ▸ Finset.mem_insert_self _ _))
      have hzs : z ∉ s := fun h => hz (Finset.mem_insert_of_mem h)
      have hq : (∏ b ∈ s, (X - C b)).eval z ≠ 0 := by
        rw [eval_prod]
        exact Finset.prod_ne_zero_iff.mpr fun b hb => by
          simpa using (sub_ne_zero.mpr (fun h : z = b => hzs (h ▸ hb)))
      rw [Finset.prod_insert ha, derivative_mul, Finset.sum_insert ha, ← ih hzs]
      simp only [map_sub, derivative_X, derivative_C, sub_zero, one_mul,
        eval_add, eval_mul, eval_sub, eval_X, eval_C]
      field_simp
  refine ⟨hsum, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    let Q : ℂ[X] := ∏ b ∈ s.erase a, (X - C b)
    have hP : P = (X - C a) * Q := (Finset.mul_prod_erase _ _ ha).symm
    have hQ : Q.eval a ≠ 0 := by
      dsimp [Q]
      rw [eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun b hb => by
        simpa using sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hb))
    refine ⟨Q, hP, hQ, ?_⟩
    change (derivative P).eval a / Q.eval a = 1
    rw [hP, derivative_mul]
    simp [eval_add, eval_mul, eval_sub, hQ]
  · let F : ℂ → ℂ[X] := fun a => 1 - C a * X
    let B := ∏ a ∈ s, F a
    let A := -∑ a ∈ s, ∏ b ∈ s.erase a, F b
    have hf (t a : ℂ) : (F a).eval t = 1 - a * t := by simp [F, eval_sub, eval_mul]
    refine ⟨A, B, ?_, ?_, ?_⟩
    · simp [B, eval_prod, hf]
    · simp [A, eval_neg, eval_finsetSum, eval_prod, hf]
    · intro t ht hts
      rw [hsum _ hts, mul_comm, Finset.sum_mul]
      dsimp [A]
      rw [eval_neg, eval_finsetSum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      have hz : t⁻¹ - a ≠ 0 := sub_ne_zero.mpr (fun h => hts (h ▸ ha))
      have hf' (b : ℂ) (hb : b ∈ s) : (F b).eval t ≠ 0 := by
        rw [hf]
        intro h
        apply hts
        have h' : t⁻¹ = b := by
          apply mul_right_cancel₀ ht
          rw [inv_mul_cancel₀ ht]
          exact sub_eq_zero.mp h
        exact h' ▸ hb
      have hq : (∏ b ∈ s.erase a, F b).eval t ≠ 0 := by
        rw [eval_prod]
        exact Finset.prod_ne_zero_iff.mpr fun b hb => hf' b (Finset.mem_of_mem_erase hb)
      have hB : B = F a * ∏ b ∈ s.erase a, F b := (Finset.mul_prod_erase _ _ ha).symm
      rw [hB, eval_mul, hf]
      field_simp
      <;> ring
  · simpa only [hl] using (IsAlgClosed.splits N).eq_prod_roots
  · intro z
    exact (count_roots N).symm
  · rw [← (IsAlgClosed.splits N).natDegree_eq_card_roots, show N.natDegree = s.card - 1 by rw [show N = derivative P by rfl, natDegree_derivative, hd]]
    have := hs.card_pos
    omega
