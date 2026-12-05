import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R1_H1_R1

/-! Colour decision tree for this step; its leaves are collected into kernel-sized proof groups. -/

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 95 = true →
    ((c 81 = true ∧ c 90 = true ∧ c 97 = true) ∨ (c 81 = true ∧ c 90 = true ∧ c 97 = false) ∨ (c 81 = true ∧ c 90 = false ∧ c 96 = true ∧ c 84 = true) ∨ (c 81 = true ∧ c 90 = false ∧ c 96 = true ∧ c 84 = false) ∨ (c 81 = true ∧ c 90 = false ∧ c 96 = false ∧ c 98 = true) ∨ (c 81 = true ∧ c 90 = false ∧ c 96 = false ∧ c 98 = false ∧ c 84 = true) ∨ (c 81 = true ∧ c 90 = false ∧ c 96 = false ∧ c 98 = false ∧ c 84 = false ∧ c 100 = true)) →
    (∀ q : Nat, 91 < q → q < 95 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 95 = true →
    ((c 81 = true ∧ c 90 = false ∧ c 96 = false ∧ c 98 = false ∧ c 84 = false ∧ c 100 = false ∧ c 82 = true) ∨ (c 81 = true ∧ c 90 = false ∧ c 96 = false ∧ c 98 = false ∧ c 84 = false ∧ c 100 = false ∧ c 82 = false) ∨ (c 81 = false ∧ c 105 = true ∧ c 90 = true) ∨ (c 81 = false ∧ c 105 = true ∧ c 90 = false ∧ c 96 = true) ∨ (c 81 = false ∧ c 105 = true ∧ c 90 = false ∧ c 96 = false ∧ c 102 = true) ∨ (c 81 = false ∧ c 105 = true ∧ c 90 = false ∧ c 96 = false ∧ c 102 = false ∧ c 88 = true)) →
    (∀ q : Nat, 91 < q → q < 95 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 c anchor red cond blue
  rcases cond with ⟨e0_0, e0_1⟩ | ⟨e1_0, e1_1, e1_2⟩ | ⟨e2_0, e2_1, e2_2, e2_3⟩ | ⟨e3_0, e3_1, e3_2, e3_3, e3_4⟩ | ⟨e4_0, e4_1, e4_2, e4_3, e4_4⟩ | ⟨e5_0, e5_1, e5_2⟩ | ⟨e6_0, e6_1, e6_2, e6_3⟩ | ⟨e7_0, e7_1, e7_2, e7_3, e7_4⟩ | ⟨e8_0, e8_1, e8_2, e8_3, e8_4, e8_5⟩
  · cases col97_0 : c 97 with
    | false =>
      exact h1 c anchor red (Or.inr (Or.inl (⟨e0_0, e0_1, col97_0⟩))) blue
    | true =>
      exact h1 c anchor red (Or.inl (⟨e0_0, e0_1, col97_0⟩)) blue
  · cases col84_1 : c 84 with
    | false =>
      exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨e1_0, e1_1, e1_2, col84_1⟩))))) blue
    | true =>
      exact h1 c anchor red (Or.inr (Or.inr (Or.inl (⟨e1_0, e1_1, e1_2, col84_1⟩)))) blue
  · exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨e2_0, e2_1, e2_2, e2_3⟩)))))) blue
  · exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨e3_0, e3_1, e3_2, e3_3, e3_4⟩))))))) blue
  · cases col100_2 : c 100 with
    | false =>
      cases col82_3 : c 82 with
      | false =>
        exact h2 c anchor red (Or.inr (Or.inl (⟨e4_0, e4_1, e4_2, e4_3, e4_4, col100_2, col82_3⟩))) blue
      | true =>
        exact h2 c anchor red (Or.inl (⟨e4_0, e4_1, e4_2, e4_3, e4_4, col100_2, col82_3⟩)) blue
    | true =>
      exact h1 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨e4_0, e4_1, e4_2, e4_3, e4_4, col100_2⟩))))))) blue
  · exact h2 c anchor red (Or.inr (Or.inr (Or.inl (⟨e5_0, e5_1, e5_2⟩)))) blue
  · exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inl (⟨e6_0, e6_1, e6_2, e6_3⟩))))) blue
  · exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨e7_0, e7_1, e7_2, e7_3, e7_4⟩)))))) blue
  · exact h2 c anchor red (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨e8_0, e8_1, e8_2, e8_3, e8_4, e8_5⟩)))))) blue

end OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H1_R1_H1_R1
