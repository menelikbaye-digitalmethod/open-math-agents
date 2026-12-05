import OMAStatements.S_mo_179549

namespace OMA.P_mo_179549

open OMA.S_mo_179549

/-- The four cross edges, plus optional edges inside each pair. -/
abbrev graph (u v : Bool) : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j =>
    (i.val < 2 ∧ 2 ≤ j.val) ∨ (u = true ∧ i.val < 2 ∧ j.val < 2) ∨
      (v = true ∧ 2 ≤ i.val ∧ 2 ≤ j.val)

lemma adjEnergy (u v : Bool) (x : Fin 4 → ℝ) :
    energy (graph u v) x =
    2 * ((x 0 - x 2)^2 + (x 0 - x 3)^2 + (x 1 - x 2)^2 + (x 1 - x 3)^2 +
      (if u then (x 0 - x 1)^2 else 0) + (if v then (x 2 - x 3)^2 else 0)) := by
  cases u <;> cases v <;>
    simp +decide [energy, graph, SimpleGraph.fromRel_adj, Fin.sum_univ_four] <;> ring

lemma gap (u v : Bool) : IsGap (graph u v) (if u && v then 4 else 2) := by
  constructor
  · intro x hx
    rw [adjEnergy]
    simp only [Fin.sum_univ_four] at hx ⊢
    have e : x 3 = -(x 0 + x 1 + x 2) := by linarith
    rw [e]
    cases u <;> cases v <;> simp <;>
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1),
        sq_nonneg (x 0 + x 1 + 2 * x 2)]
  · cases u <;> cases v
    · refine ⟨(fun i : Fin 4 => if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 0), ?_, ?_, ?_⟩
      · intro h
        have := congrFun h 0
        norm_num at this
      · norm_num [Fin.sum_univ_four] <;> simp +decide <;> norm_num
      · rw [adjEnergy]
        norm_num [Fin.sum_univ_four] <;> simp +decide <;> norm_num
    · refine ⟨(fun i : Fin 4 => if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 0), ?_, ?_, ?_⟩
      · intro h
        have := congrFun h 0
        norm_num at this
      · norm_num [Fin.sum_univ_four] <;> simp +decide <;> norm_num
      · rw [adjEnergy]
        norm_num [Fin.sum_univ_four] <;> simp +decide <;> norm_num
    · refine ⟨(fun i : Fin 4 => if i.val = 2 then (1 : ℝ) else if i.val = 3 then -1 else 0), ?_, ?_, ?_⟩
      · intro h
        have := congrFun h 2
        norm_num at this
      · norm_num [Fin.sum_univ_four] <;> simp +decide <;> norm_num
      · rw [adjEnergy]
        norm_num [Fin.sum_univ_four] <;> simp +decide <;> norm_num
    · refine ⟨(fun i : Fin 4 => if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 0), ?_, ?_, ?_⟩
      · intro h
        have := congrFun h 0
        norm_num at this
      · norm_num [Fin.sum_univ_four] <;> simp +decide <;> norm_num
      · rw [adjEnergy]
        norm_num [Fin.sum_univ_four] <;> simp +decide <;> norm_num

theorem main :
    ¬ ∀ (n : ℕ), 2 ≤ n → ∀ (G H : SimpleGraph (Fin n)), (G ⊓ H).Connected →
      ∀ a b c d : ℝ, IsGap G a → IsGap H b → IsGap (G ⊓ H) c → IsGap (G ⊔ H) d →
        c + d ≤ a + b := by
  intro h
  have hi : graph false true ⊓ graph true false = graph false false := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hu : graph false true ⊔ graph true false = graph true true := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hc : (graph false false).Connected := by
    unfold graph
    decide
  have bad := h 4 (by decide) (graph false true) (graph true false) (hi ▸ hc)
    2 2 2 4 (gap false true) (gap true false) (hi ▸ gap false false) (hu ▸ gap true true)
  norm_num at bad

end OMA.P_mo_179549

theorem OMA.solution : type_of% @OMA.S_mo_179549.main := OMA.P_mo_179549.main
