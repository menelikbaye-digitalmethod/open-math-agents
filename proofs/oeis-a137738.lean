import OMAStatements.S_oeis_a137738

namespace OMA.S_oeis_a137738

private theorem unary_reach (n : ℕ) : Reach 1 (List.replicate (n + 1) 0) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    exact ih.tail ⟨[], [0], List.replicate n 0, rfl, rfl⟩

private theorem unary_count (n : ℕ) : T 1 (n + 1) = 1 := by
  classical
  unfold T
  apply Finset.card_eq_one.mpr
  use fun _ => 0
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro _
    exact Subsingleton.elim _ _
  · rintro rfl
    rw [List.ofFn_const]
    exact unary_reach n

private theorem two_words : 1 < T 5 8 := by
  classical
  unfold T
  apply Finset.one_lt_card.mpr
  let left : Fin 8 → Fin 5 := ![0, 0, 0, 0, 1, 2, 3, 4]
  let right : Fin 8 → Fin 5 := ![0, 1, 2, 3, 4, 4, 4, 4]
  refine ⟨left, ?_, right, ?_, ?_⟩
  · apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change Reach 5 [0, 0, 0, 0, 1, 2, 3, 4]
    have h : Reach 5 [0, 0, 1, 2, 3, 4] :=
      Relation.ReflTransGen.single ⟨[], [0], [1, 2, 3, 4], rfl, rfl⟩
    exact h.tail ⟨[], [0, 0], [1, 2, 3, 4], rfl, rfl⟩
  · apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change Reach 5 [0, 1, 2, 3, 4, 4, 4, 4]
    have h : Reach 5 [0, 1, 2, 3, 4, 4] :=
      Relation.ReflTransGen.single ⟨[0, 1, 2, 3], [4], [], rfl, rfl⟩
    exact h.tail ⟨[0, 1, 2, 3], [4, 4], [], rfl, rfl⟩
  · intro h
    have h' : (0 : Fin 5) = 1 := congrFun h (1 : Fin 8)
    exact (by decide : (0 : Fin 5) ≠ 1) h'

private theorem eval_difference_le_one (Q : Polynomial ℤ) (hMonic : Q.Monic)
    (hDegree : Q.natDegree ≤ 1) : Q.eval 4 - Q.eval 3 ≤ 1 := by
  by_cases h : Q.natDegree = 1
  · rw [hMonic.eq_X_add_C h]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  · have hZero : Q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hZero]
    simp

end OMA.S_oeis_a137738

open OMA.S_oeis_a137738 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a137738.main) := by
  intro conjecture
  obtain ⟨Q, hMonic, hDegree, hQ⟩ := conjecture 1 le_rfl
  have hThree := hQ 3 (by decide)
  have hFour := hQ 4 (by decide)
  change (1 : ℤ) * (T 1 7 : ℤ) =
    1 * (∑ k ∈ Finset.Icc 2 4, (T k (k + 3) : ℤ)) - Q.eval 3 at hThree
  change (1 : ℤ) * (T 1 8 : ℤ) =
    1 * (∑ k ∈ Finset.Icc 2 5, (T k (k + 3) : ℤ)) - Q.eval 4 at hFour
  simp only [one_mul, unary_count 6, unary_count 7, Nat.cast_one] at hThree hFour
  rw [Finset.sum_Icc_succ_top (by decide : 2 ≤ 4 + 1)] at hFour
  norm_num only [Nat.reduceAdd] at hFour
  have hCount : 1 < (T 5 8 : ℤ) := by exact_mod_cast two_words
  have hEval := eval_difference_le_one Q hMonic hDegree
  omega
