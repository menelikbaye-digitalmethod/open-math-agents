import OMAStatements.S_mo_247038

namespace OMA

open scoped BigOperators

lemma catalan_ge_index (n : ℕ) : n ≤ catalan n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n hn hn1 =>
      by_cases hn0 : n = 0
      · subst n
        norm_num [catalan_two]
      rw [catalan_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, catalan_zero, catalan_one, one_mul,
        Nat.sub_zero, Nat.zero_add, Nat.add_sub_cancel]
      omega

lemma orbit_neg_one (n : ℕ) :
    (fun z : ℂ => z ^ 2 - 1)^[n] 0 = 0 ∨ (fun z : ℂ => z ^ 2 - 1)^[n] 0 = -1 := by
  induction n with
  | zero => simp
  | succ n hn =>
      rw [Function.iterate_succ_apply']
      rcases hn with h | h <;> rw [h] <;> norm_num

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247038.main) := by
  intro h
  have horbit : BddAbove (Set.range fun n : ℕ =>
      ‖(fun z : ℂ => z ^ 2 + (-1 : ℂ))^[n] 0‖) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn := orbit_neg_one n
    have hf : (fun z : ℂ => z ^ 2 + -1) = (fun z : ℂ => z ^ 2 - 1) := by
      funext z
      ring
    rw [hf]
    change ‖(fun z : ℂ => z ^ 2 - 1)^[n] 0‖ ≤ 1
    rcases hn with hn | hn <;> rw [hn] <;> norm_num
  have hs := (h (-1)).mpr horbit
  rcases hs with ⟨M, hM⟩
  have hbound (N : ℕ) :
      ‖∑ n ∈ Finset.range N, (catalan n : ℂ) * (-1 : ℂ) ^ n‖ ≤ M :=
    hM ⟨N, rfl⟩
  have hcat (N : ℕ) : (catalan N : ℝ) ≤ 2 * M := by
    let S : ℕ → ℂ := fun k => ∑ n ∈ Finset.range k, (catalan n : ℂ) * (-1 : ℂ) ^ n
    have hd : ‖(catalan N : ℂ) * (-1 : ℂ) ^ N‖ ≤ ‖S (N + 1)‖ + ‖S N‖ := by
      have heq : (catalan N : ℂ) * (-1 : ℂ) ^ N = S (N + 1) - S N := by
        simp [S, Finset.sum_range_succ]
      rw [heq]
      exact norm_sub_le _ _
    have hb1 : ‖S (N + 1)‖ ≤ M := hbound (N + 1)
    have hb2 : ‖S N‖ ≤ M := hbound N
    norm_num at hd
    exact le_trans hd (by linarith)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * M < N := exists_nat_gt (2 * M)
  have := hcat N
  have hc := catalan_ge_index N
  exact (not_le_of_gt hN) (le_trans (by exact_mod_cast hc) this)

