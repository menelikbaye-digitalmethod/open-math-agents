import OMAStatements.S_mo_346454
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346454.main) := by
  rintro ⟨B, hB⟩
  set p : Polynomial ℤ := 3 * Polynomial.X ^ 2 - 4 * Polynomial.X + 1 with hp
  have hpe : ∀ x : ℝ, p.eval₂ (Int.castRingHom ℝ) x = 3 * x ^ 2 - 4 * x + 1 := by
    intro x; simp [hp]
  have h := hB p 1 (by intro x _; simp)
    (fun n x => (1/3 : ℝ) ^ n * (3 * x ^ 2 - 4 * x + 1))
    (by intro x _; simp [hpe])
    (by
      intro n
      right
      refine ⟨[1/3], ?_, ?_, ?_⟩
      · simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
          IsEmpty.forall_iff, implies_true]
        norm_num
      · intro x
        simp only [List.mem_singleton, Set.mem_Ioo]
        constructor
        · rintro rfl; norm_num
        · rintro ⟨⟨h0, h1⟩, hx⟩
          have hc : (0:ℝ) < (1/3) ^ n := by positivity
          have : (3 * x ^ 2 - 4 * x + 1) = 0 := by
            rcases mul_eq_zero.mp hx with h | h
            · exact absurd h hc.ne'
            · exact h
          have hf : (3 * x - 1) * (x - 1) = 0 := by linarith [this]
          rcases mul_eq_zero.mp hf with h | h
          · linarith
          · exact absurd h (by linarith)
      · intro x _
        simp only [List.singleton_append, OMA.S_mo_346454.stack, Bool.false_eq_true,
          if_false, if_true, Bool.not_false]
        rw [pow_succ]
        ring)
    (B (max p.natDegree (1 : Polynomial ℤ).natDegree) (max (OMA.S_mo_346454.height p)
      (OMA.S_mo_346454.height 1))) le_rfl
  have hc : (0:ℝ) < (1/3) ^ (B (max p.natDegree (1 : Polynomial ℤ).natDegree)
      (max (OMA.S_mo_346454.height p) (OMA.S_mo_346454.height 1))) := by positivity
  rcases h with h | h
  · have := h (1/2) (by constructor <;> norm_num)
    nlinarith
  · have := h 0 (by constructor <;> norm_num)
    nlinarith

