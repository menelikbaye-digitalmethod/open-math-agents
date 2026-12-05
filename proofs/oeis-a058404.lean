import OMAStatements.S_oeis_a058404

namespace A058404

open Polynomial OMA.S_oeis_a058404

private lemma shift_degree_le (p : ℤ[X]) (c : ℤ) :
    (p.comp (X + C c)).natDegree ≤ p.natDegree := by
  have h := natDegree_comp_le (p := p) (q := X + C c)
  rw [natDegree_X_add_C c, mul_one] at h
  exact h

private lemma shift_top (p : ℤ[X]) (c : ℤ) {n : ℕ} (hp : p.natDegree ≤ n) :
    (p.comp (X + C c)).coeff n = p.coeff n := by
  rcases lt_or_eq_of_le hp with h | rfl
  · rw [coeff_eq_zero_of_natDegree_lt ((shift_degree_le p c).trans_lt h),
      coeff_eq_zero_of_natDegree_lt h]
  · have h := coeff_comp_degree_mul_degree (p := p) (q := X + C c)
        (by rw [natDegree_X_add_C c]; decide)
    rw [natDegree_X_add_C c, mul_one, leadingCoeff_X_add_C c, one_pow, mul_one,
      ← coeff_natDegree] at h
    exact h

private lemma affine_degree (p : ℤ[X]) (c : ℤ) {n : ℕ} (hp : p.natDegree ≤ n) :
    ((X + C c) * p).natDegree ≤ n + 1 := by
  have h := natDegree_mul_le_of_le (p := X + C c) (q := p)
      (natDegree_X_add_C c).le hp
  simpa only [Nat.add_comm 1 n] using h

private lemma affine_top (p : ℤ[X]) (c : ℤ) {n : ℕ} (hp : p.natDegree ≤ n) :
    ((X + C c) * p).coeff (n + 1) = p.coeff n := by
  rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (hp.trans_lt (Nat.lt_succ_self n)), mul_zero, add_zero]

private theorem degrees (n : ℕ) : (pq n).1.natDegree ≤ n ∧ (pq n).2.natDegree ≤ n := by
  induction n with
  | zero => simp [pq]
  | succ n ih =>
    simp only [pq]
    have hp := (shift_degree_le (pq n).1 1).trans ih.1
    have hq := (shift_degree_le (pq n).2 1).trans ih.2
    exact ⟨natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le
        ((natDegree_C_mul_le _ _).trans (affine_degree _ _ hp))
        ((natDegree_C_mul_le _ _).trans (affine_degree _ _ ih.1)))
      (affine_degree _ _ hq),
      natDegree_add_le_of_degree_le
        ((natDegree_C_mul_le _ _).trans (affine_degree _ _ hp))
        ((natDegree_C_mul_le _ _).trans (affine_degree _ _ ih.2))⟩

private noncomputable def pTop (n : ℕ) : ℤ := (pq n).1.coeff n
private noncomputable def qTop (n : ℕ) : ℤ := (pq n).2.coeff n

private lemma top_step (n : ℕ) :
    pTop (n + 1) = 6 * pTop n + qTop n ∧
      qTop (n + 1) = 4 * pTop n + 2 * qTop n := by
  have hp := (degrees n).1
  have hq := (degrees n).2
  have hsp := (shift_degree_le (pq n).1 1).trans hp
  have hsq := (shift_degree_le (pq n).2 1).trans hq
  constructor <;>
    simp only [pTop, qTop, pq, coeff_add, coeff_C_mul,
      affine_top _ _ hsp, affine_top _ _ hsq, affine_top _ _ hp, affine_top _ _ hq,
      shift_top _ _ hp, shift_top _ _ hq]
  ring

private lemma p_recurrence (n : ℕ) :
    pTop (n + 2) = 8 * pTop (n + 1) - 8 * pTop n := by
  linear_combination (top_step (n + 1)).1 + (top_step n).2 - 2 * (top_step n).1

private lemma p_initial : pTop 0 = 1 ∧ pTop 1 = 8 := by
  have hq : qTop 0 = 2 := by norm_num [qTop, pq]
  have hp : pTop 0 = 1 := by simp [pTop, pq]
  refine ⟨hp, ?_⟩
  have h := (top_step 0).1
  norm_num [hp, hq] at h
  exact h

private theorem coefficients (n : ℕ) :
    pTop n = A057084 n ∧ pTop (n + 1) = A057084 (n + 1) := by
  induction n with
  | zero => exact p_initial
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change pTop (n + 2) = A057084 (n + 2)
    rw [p_recurrence, ih.1, ih.2, A057084]

theorem result (k : ℕ) : T k 0 = A057084 k := by
  simpa only [T, Nat.sub_zero, pTop] using (coefficients k).1

end A058404

theorem OMA.solution : type_of% @OMA.S_oeis_a058404.main := A058404.result
