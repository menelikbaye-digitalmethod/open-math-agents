import OMAStatements.S_oeis_a236691
import Mathlib

open OMA.S_oeis_a236691

/-- Number of coordinates equal to `1`. -/
def OMA.a236691_w (x : Fin 4 → Fin 2) : ℕ := (Finset.univ.filter fun i => x i = 1).card

/-- The level set `{x | w x ≤ k}`. -/
def OMA.a236691_L (k : ℕ) : Finset (Fin 4 → Fin 2) := Finset.univ.filter fun x => OMA.a236691_w x ≤ k

theorem OMA.a236691_perm : ∀ x y : Fin 4 → Fin 2, OMA.a236691_w y ≤ OMA.a236691_w x →
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, y i ≤ x (σ i) := by decide

theorem OMA.a236691_mono : ∀ x y : Fin 4 → Fin 2, (∀ i, y i ≤ x i) →
    OMA.a236691_w y ≤ OMA.a236691_w x := by decide

theorem OMA.a236691_sym : ∀ (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → Fin 2),
    OMA.a236691_w (fun i => x (σ i)) = OMA.a236691_w x := by decide

theorem OMA.a236691_two : a 2 = 6 := by
  unfold a
  have key : (Finset.univ.filter (fun S : Finset (Fin 4 → Fin 2) =>
      (∀ x ∈ S, ∀ y : Fin 4 → Fin 2, (∀ i, y i ≤ x i) → y ∈ S) ∧
      (∀ σ : Equiv.Perm (Fin 4), ∀ x ∈ S, (fun i => x (σ i)) ∈ S))) =
      {∅, OMA.a236691_L 0, OMA.a236691_L 1, OMA.a236691_L 2, OMA.a236691_L 3, OMA.a236691_L 4} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hs⟩
      rcases S.eq_empty_or_nonempty with h | hne
      · exact Or.inl h
      · right
        obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup S hne OMA.a236691_w
        have hS : S = OMA.a236691_L (OMA.a236691_w x) := by
          ext y
          unfold OMA.a236691_L
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hy
            rw [← hmax]
            exact Finset.le_sup (f := OMA.a236691_w) hy
          · intro hy
            obtain ⟨σ, hσ⟩ := OMA.a236691_perm x y hy
            exact hd _ (hs σ x hx) y hσ
        have hw : OMA.a236691_w x ≤ 4 := by
          unfold OMA.a236691_w
          exact le_trans (Finset.card_filter_le _ _) (by simp)
        rw [hS]
        interval_cases (OMA.a236691_w x) <;> simp
    · have hv : ∀ k, (∀ x ∈ OMA.a236691_L k, ∀ y : Fin 4 → Fin 2, (∀ i, y i ≤ x i) →
          y ∈ OMA.a236691_L k) ∧
          (∀ σ : Equiv.Perm (Fin 4), ∀ x ∈ OMA.a236691_L k, (fun i => x (σ i)) ∈ OMA.a236691_L k) := by
        intro k
        unfold OMA.a236691_L
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun x hx y hy => le_trans (OMA.a236691_mono x y hy) hx, fun σ x hx => ?_⟩
        rw [OMA.a236691_sym]
        exact hx
      rintro (h | h | h | h | h | h)
      · subst h
        simp
      all_goals (subst h; exact hv _)
  rw [key]
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a236691.main := by
  refine ⟨by decide, by decide, OMA.a236691_two⟩
