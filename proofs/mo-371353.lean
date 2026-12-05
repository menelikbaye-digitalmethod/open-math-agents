import OMAStatements.S_mo_371353
import Mathlib

theorem OMA.aux371353_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {k : ℕ}
    (W : Fin k → Submodule F V) (P : Fin k → V → Bool) (hP : ∀ i v, v ∈ W i ↔ P i v = true) :
    OMA.S_mo_371353.IsIrredundantCover W ↔
      ((∀ i, ∃ v, ¬ P i v = true) ∧ (∀ v, ∃ i, P i v = true) ∧
        (∀ i, ∃ v, P i v = true ∧ ∀ j, j ≠ i → ¬ P j v = true) ∧
        (∀ v, (∀ i, P i v = true) → v = 0)) := by
  unfold OMA.S_mo_371353.IsIrredundantCover
  simp only [ne_eq, Submodule.eq_top_iff', not_forall, Submodule.eq_bot_iff,
    Submodule.mem_iInf, hP]

abbrev OMA.aux371353_P1 : Fin 4 → (Fin 3 → ZMod 2) → Bool :=
  ![fun v => decide (∃ c d : ZMod 2, c • OMA.S_mo_371353.x + d • OMA.S_mo_371353.y = v),
    fun v => decide (∃ c d : ZMod 2, c • OMA.S_mo_371353.x + d • OMA.S_mo_371353.z = v),
    fun v => decide (∃ c d : ZMod 2, c • OMA.S_mo_371353.y + d • OMA.S_mo_371353.z = v),
    fun v => decide (∃ c : ZMod 2, c • (OMA.S_mo_371353.x + OMA.S_mo_371353.y + OMA.S_mo_371353.z) = v)]

abbrev OMA.aux371353_P2 : Fin 4 → (Fin 3 → ZMod 2) → Bool :=
  ![fun v => decide (∃ c d : ZMod 2, c • OMA.S_mo_371353.x + d • OMA.S_mo_371353.y = v),
    fun v => decide (∃ c d : ZMod 2, c • OMA.S_mo_371353.x + d • OMA.S_mo_371353.z = v),
    fun v => decide (∃ c : ZMod 2, c • (OMA.S_mo_371353.y + OMA.S_mo_371353.z) = v),
    fun v => decide (∃ c : ZMod 2, c • (OMA.S_mo_371353.x + OMA.S_mo_371353.y + OMA.S_mo_371353.z) = v)]

theorem OMA.solution : type_of% @OMA.S_mo_371353.main := by
  constructor
  · rw [OMA.aux371353_iff _ OMA.aux371353_P1]
    · decide
    · intro i v
      fin_cases i
      · exact Submodule.mem_span_pair.trans decide_eq_true_iff.symm
      · exact Submodule.mem_span_pair.trans decide_eq_true_iff.symm
      · exact Submodule.mem_span_pair.trans decide_eq_true_iff.symm
      · exact Submodule.mem_span_singleton.trans decide_eq_true_iff.symm
  · rw [OMA.aux371353_iff _ OMA.aux371353_P2]
    · decide
    · intro i v
      fin_cases i
      · exact Submodule.mem_span_pair.trans decide_eq_true_iff.symm
      · exact Submodule.mem_span_pair.trans decide_eq_true_iff.symm
      · exact Submodule.mem_span_singleton.trans decide_eq_true_iff.symm
      · exact Submodule.mem_span_singleton.trans decide_eq_true_iff.symm
