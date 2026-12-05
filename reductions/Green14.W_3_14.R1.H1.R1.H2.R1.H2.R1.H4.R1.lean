import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R1_H2_R1

/-! Colour decision tree for this step; its leaves are collected into kernel-sized proof groups. -/

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 96 = true →
    ((c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = false ∧ c 77 = true ∧ c 107 = false ∧ c 110 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = false ∧ c 77 = true ∧ c 107 = false ∧ c 110 = false ∧ c 113 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = false ∧ c 77 = true ∧ c 107 = false ∧ c 110 = false ∧ c 113 = false) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = false ∧ c 77 = false ∧ c 107 = true ∧ c 74 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = false ∧ c 77 = false ∧ c 107 = true ∧ c 74 = false)) →
    (∀ q : Nat, 91 < q → q < 96 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 96 = true →
    ((c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = false ∧ c 77 = false ∧ c 107 = false ∧ c 74 = true ∧ c 110 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = false ∧ c 77 = false ∧ c 107 = false ∧ c 74 = true ∧ c 110 = false) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = false ∧ c 77 = false ∧ c 107 = false ∧ c 74 = false ∧ c 110 = true) ∨ (c 89 = false ∧ c 98 = false ∧ c 83 = false ∧ c 80 = false ∧ c 104 = false ∧ c 77 = false ∧ c 107 = false ∧ c 74 = false ∧ c 110 = false)) →
    (∀ q : Nat, 91 < q → q < 96 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 c anchor red cond blue
  rcases cond with ⟨e0_0, e0_1, e0_2, e0_3, e0_4, e0_5, e0_6, e0_7⟩ | ⟨e1_0, e1_1, e1_2, e1_3, e1_4, e1_5, e1_6, e1_7⟩ | ⟨e2_0, e2_1, e2_2, e2_3, e2_4, e2_5, e2_6⟩ | ⟨e3_0, e3_1, e3_2, e3_3, e3_4, e3_5, e3_6, e3_7⟩ | ⟨e4_0, e4_1, e4_2, e4_3, e4_4, e4_5, e4_6, e4_7⟩
  · exact h1 c anchor red (Or.inl (⟨e0_0, e0_1, e0_2, e0_3, e0_4, e0_5, e0_6, e0_7⟩)) blue
  · cases col113_0 : c 113 with
    | false =>
      exact h1 c anchor red (Or.inr (Or.inr (Or.inl (⟨e1_0, e1_1, e1_2, e1_3, e1_4, e1_5, e1_6, e1_7, col113_0⟩)))) blue
    | true =>
      exact h1 c anchor red (Or.inr (Or.inl (⟨e1_0, e1_1, e1_2, e1_3, e1_4, e1_5, e1_6, e1_7, col113_0⟩))) blue
  · cases col74_1 : c 74 with
    | false =>
      exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (⟨e2_0, e2_1, e2_2, e2_3, e2_4, e2_5, e2_6, col74_1⟩))))) blue
    | true =>
      exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨e2_0, e2_1, e2_2, e2_3, e2_4, e2_5, e2_6, col74_1⟩))))) blue
  · cases col110_2 : c 110 with
    | false =>
      exact h2 c anchor red (Or.inr (Or.inl (⟨e3_0, e3_1, e3_2, e3_3, e3_4, e3_5, e3_6, e3_7, col110_2⟩))) blue
    | true =>
      exact h2 c anchor red (Or.inl (⟨e3_0, e3_1, e3_2, e3_3, e3_4, e3_5, e3_6, e3_7, col110_2⟩)) blue
  · cases col110_3 : c 110 with
    | false =>
      exact h2 c anchor red (Or.inr (Or.inr (Or.inr (⟨e4_0, e4_1, e4_2, e4_3, e4_4, e4_5, e4_6, e4_7, col110_3⟩)))) blue
    | true =>
      exact h2 c anchor red (Or.inr (Or.inr (Or.inl (⟨e4_0, e4_1, e4_2, e4_3, e4_4, e4_5, e4_6, e4_7, col110_3⟩)))) blue

end OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H2_R1_H4_R1
