import OMAStatements.S_mo_320145

open OMA.S_mo_320145

namespace OMA.Am25_320145

lemma sq_ok : ∃ P : Polynomial ℤ, P.natDegree = 2 ∧
    ∃ S : Finset ℤ, S.card = 3 ∧ ∀ x ∈ S, 0 ≤ P.eval x ∧ P.eval x ≤ ((1 : ℕ) : ℤ) := by
  refine ⟨Polynomial.X ^ 2, by simp, {-1, 0, 1}, by decide, ?_⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> simp

lemma no_zero (P : Polynomial ℤ) (hP : P.natDegree = 2) (S : Finset ℤ) (hS : S.card = 3)
    (h : ∀ x ∈ S, 0 ≤ P.eval x ∧ P.eval x ≤ ((0 : ℕ) : ℤ)) : False := by
  have h0 : P = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S
    · intro x hx
      have := h x hx
      simp at this
      omega
    · omega
  simp [h0] at hP

end OMA.Am25_320145

open OMA.Am25_320145 in
theorem OMA.solution : type_of% @OMA.S_mo_320145.main := by
  refine ⟨sq_ok, ?_⟩
  rintro d ⟨P, hP, S, hS, h⟩
  by_contra hd
  have : d = 0 := by omega
  subst this
  exact no_zero P hP S hS h
