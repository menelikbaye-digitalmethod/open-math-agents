import OMAStatements.S_arxiv_2507_10144

open Matrix OMA.S_arxiv_2507_10144

private def stack {b d : ℕ} (C : Fin d → Mat b) :
    Matrix (Fin d × Fin b) (Fin b) ℝ :=
  fun ⟨k, i⟩ j => C k i j

private theorem stack_mul {b d : ℕ} (B C : Fin d → Mat b) :
    vandermonde B * stack C = stack (fun j => eval C (B j)) := by
  ext ⟨k, i⟩ j
  simp [OMA.S_arxiv_2507_10144.vandermonde, stack, eval, Matrix.mul_apply,
    Matrix.sum_apply, Fintype.sum_prod_type]

private theorem stack_inj {b d : ℕ} :
    Function.Injective (stack : (Fin d → Mat b) → _) := by
  intro C D h
  funext k i j
  exact congrFun (congrFun h (k, i)) j

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_10144.main := by
  intro b d B h
  classical
  let V := vandermonde B
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr h
  let E : Fin d → Fin d → Mat b := fun k j => if j = k then 1 else 0
  let F : Fin d → Fin d → Mat b := fun k l i j => (V⁻¹ * stack (E k)) (l, i) j
  have hF (k : Fin d) : stack (F k) = V⁻¹ * stack (E k) := rfl
  have heval (k j : Fin d) : eval (F k) (B j) = E k j := by
    have eq : stack (fun l => eval (F k) (B l)) = stack (E k) := by
      rw [← stack_mul, hF]
      exact V.mul_nonsing_inv_cancel_left _ hV
    exact congrFun (stack_inj eq) j
  refine ⟨F, ⟨heval, ?_⟩, ?_⟩
  · intro C t
    let D : Fin d → Mat b := fun l => ∑ k, F k l * eval C (B k)
    have expand (X : Mat b) : eval D X = ∑ k, eval (F k) X * eval C (B k) := by
      change (∑ l : Fin d, X ^ l.val * (∑ k, F k l * eval C (B k))) =
        ∑ k : Fin d, (∑ l : Fin d, X ^ l.val * F k l) * eval C (B k)
      simp_rw [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
      exact Finset.sum_comm
    have hD (j : Fin d) : eval D (B j) = eval C (B j) := by
      rw [expand]
      simp [heval, E, ite_mul]
    have hDC : D = C := by
      apply stack_inj
      have eq : V * stack D = V * stack C := by
        rw [stack_mul, stack_mul]
        simp only [hD]
      have eq' := congrArg (fun A => V⁻¹ * A) eq
      simpa only [← Matrix.mul_assoc, V.nonsing_inv_mul hV, Matrix.one_mul] using eq'
    rw [← expand, hDC]
  · intro G hG
    funext k
    apply stack_inj
    rw [hF, ← V.nonsing_inv_mul_cancel_left (stack (G k)) hV, stack_mul]
    simp only [hG.1, E]
