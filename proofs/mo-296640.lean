import OMAStatements.S_mo_296640
import Mathlib

open OMA.S_mo_296640 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296640.main) := by
  intro h
  classical
  have hd : IsDistribution 1 (fun I => if I = ∅ then 1 else 0) := by
    constructor
    · intro I; show (0:ℝ) ≤ if I = ∅ then 1 else 0
      split_ifs <;> norm_num
    · rw [Finset.sum_eq_single (∅ : Finset (Fin 1))]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨g, _, _, hint, hc⟩ := h 1 one_pos _ hd
  have hne : (({0} : Finset (Fin 1))).Nonempty := Finset.singleton_nonempty _
  have hg0 : g (center 1 {0} hne) = 0 := by
    rw [hc]; simp
  have hsub : ∀ x : Δ 1, x = center 1 {0} hne := by
    intro x
    apply Subtype.ext
    funext i
    have h1 : ∀ y : Δ 1, y.1 i = 1 := by
      intro y
      have := y.2.2
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simpa using this
    rw [h1 x, h1 (center 1 {0} hne)]
  have : g = fun _ => 0 := by
    funext x; rw [hsub x]; exact hg0
  rw [this] at hint
  simp at hint
