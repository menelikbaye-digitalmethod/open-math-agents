import OMAStatements.S_mo_83714
import Mathlib

theorem OMA.inner (m₃ a b : ℕ) (ha : a ≤ m₃) (hb : b ≤ m₃) (hab : a ≠ b) :
    ((Finset.range (m₃ + 1)).filter (fun c => a ≠ c ∧ b ≠ c)).card = m₃ - 1 := by
  have h : (Finset.range (m₃ + 1)).filter (fun c => a ≠ c ∧ b ≠ c)
      = ((Finset.range (m₃ + 1)).erase a).erase b := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun h => h3 h.symm, fun h => h2 h.symm, h1⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3, fun h => h2 h.symm, fun h => h1 h.symm⟩
  rw [h, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_range]
  · omega
  · rw [Finset.mem_range]; omega
  · rw [Finset.mem_erase, Finset.mem_range]; exact ⟨fun h => hab h.symm, by omega⟩

theorem OMA.mid (m₃ a b : ℕ) (ha : a ≤ m₃) (hb : b ≤ m₃) :
    (∑ c ∈ Finset.range (m₃ + 1), if (a ≠ b ∧ a ≠ c ∧ b ≠ c) then 1 else 0)
      = if a ≠ b then m₃ - 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp
  · rw [if_pos hab, ← OMA.inner m₃ a b ha hb hab, Finset.card_filter]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp [hab]

theorem OMA.outer (m₂ k a : ℕ) (ha : a ≤ m₂) :
    (∑ b ∈ Finset.range (m₂ + 1), if a ≠ b then k else 0) = m₂ * k := by
  have h : (Finset.range (m₂ + 1)).filter (fun b => a ≠ b) = (Finset.range (m₂ + 1)).erase a := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 h.symm, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun h => h1 h.symm⟩
  rw [← Finset.sum_filter, h, Finset.sum_const, Finset.card_erase_of_mem, Finset.card_range,
    smul_eq_mul]
  · simp
  · rw [Finset.mem_range]; omega

theorem OMA.solution : type_of% @OMA.S_mo_83714.main := by
  intro m₁ m₂ m₃ h12 h23
  have e : ((Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1) ×ˢ Finset.range (m₃ + 1)).filter
      (fun t : ℕ × ℕ × ℕ => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).card
      = ∑ a ∈ Finset.range (m₁ + 1), ∑ b ∈ Finset.range (m₂ + 1),
          ∑ c ∈ Finset.range (m₃ + 1), if (a ≠ b ∧ a ≠ c ∧ b ≠ c) then 1 else 0 := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_product]
  have key : ∀ a ∈ Finset.range (m₁ + 1),
      (∑ b ∈ Finset.range (m₂ + 1), ∑ c ∈ Finset.range (m₃ + 1),
          if (a ≠ b ∧ a ≠ c ∧ b ≠ c) then 1 else 0) = m₂ * (m₃ - 1) := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [← OMA.outer m₂ (m₃ - 1) a (by omega)]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [Finset.mem_range] at hb
    exact OMA.mid m₃ a b (by omega) (by omega)
  rw [e, Finset.sum_congr rfl key, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring
