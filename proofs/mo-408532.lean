import OMAStatements.S_mo_408532

open OMA.S_mo_408532 Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408532.main) := by
  intro h
  have hcont : ∀ a : PUnit, Continuous (fun b : PUnit => a * b) ∧ Continuous (fun b : PUnit => b * a) :=
    fun _ => ⟨continuous_const, continuous_const⟩
  have hcard : ∀ I : Set PUnit,
      ((∀ a b : PUnit, b ∈ I → a * b ∈ I) ∨ (∀ a b : PUnit, a ∈ I → a * b ∈ I)) →
      image2 (· * ·) I I = {0} → I.encard ≤ 2 := by
    intro I _ _
    calc I.encard ≤ (Set.univ : Set PUnit).encard := encard_le_encard (subset_univ I)
      _ = 1 := by simp
      _ ≤ 2 := by norm_num
  obtain ⟨e, he0, _, _⟩ := h PUnit hcont hcard
  exact he0 (Subsingleton.elim e 0)
