import OMAStatements.S_mo_277808
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open SimpleGraph OMA.S_mo_277808

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277808.main) := by
  intro h
  obtain ⟨ε, hε, h⟩ := h 0
  have h2 := h 2 ⊤ ⟨Equiv.refl _, fun _ _ _ _ _ hjk _ _ => hjk⟩
  have hg : goodCount (⊤ : SimpleGraph (Fin 2)) 0 = 0 := by
    classical
    unfold goodCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _; rw [zero_mul, not_le]
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨v + 1, show (⊤ : SimpleGraph (Fin 2)).Adj v (v + 1) from by fin_cases v <;> decide⟩
  rw [hg] at h2; push_cast at h2; linarith
