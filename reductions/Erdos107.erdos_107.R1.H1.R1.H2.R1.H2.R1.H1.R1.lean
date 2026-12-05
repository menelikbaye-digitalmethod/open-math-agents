import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1

/-! Split the all-false central case by the labels next to it, `h 5 6 7` and `h 8 9 10`,
and then by `h 4 5 6` and `h 9 10 11`. Four false labels in a row are a 6-cup, so every
case with such a run is closed here. Three cases are left, and each is closed under the
reflection `a ↦ 15 - a`, which swaps `h i (i+1) (i+2)` with `h (13-i) (14-i) (15-i)`:
both outer labels positive (H1), and exactly one of them positive, with its outer
neighbour positive (H2) or with the outer neighbour of the other side positive (H3).
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-- Both labels next to the central false pair are positive. -/
def H1 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
    h 5 6 7 = true → h 8 9 10 = true → cupCap6 h

/-- Exactly one label next to the central pair is positive, and both labels one step
further out are positive. -/
def H2 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
    h 5 6 7 ≠ h 8 9 10 → h 4 5 6 = true → h 9 10 11 = true → cupCap6 h

/-- Exactly one label next to the central pair is positive; one step further out, the
label beyond the false side is false and the label beyond the positive side is positive
(in the orientation `h 5 6 7 = false`: `h 4 5 6 = true`, `h 9 10 11 = false`). -/
def H3 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
    h 5 6 7 ≠ h 8 9 10 → h 4 5 6 = h 8 9 10 → h 9 10 11 = h 5 6 7 → cupCap6 h

theorem main : H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro both inner outer h
  dsimp only
  intro hp e6 e7
  cases e5 : h 5 6 7 <;> cases e8 : h 8 9 10
  · -- 5..10 is a 6-cup
    right; left
    exact ⟨5, 6, 7, 8, 9, 10, by decide, by decide, by decide, by decide, by decide, e5, e6, e7, e8⟩
  · cases e4 : h 4 5 6
    · -- 4..9 is a 6-cup
      right; left
      exact ⟨4, 5, 6, 7, 8, 9, by decide, by decide, by decide, by decide, by decide, e4, e5, e6, e7⟩
    · cases e9 : h 9 10 11
      · exact outer h hp e6 e7 (by rw [e5, e8]; decide) (by rw [e4, e8]) (by rw [e9, e5])
      · exact inner h hp e6 e7 (by rw [e5, e8]; decide) e4 e9
  · cases e9 : h 9 10 11
    · -- 6..11 is a 6-cup
      right; left
      exact ⟨6, 7, 8, 9, 10, 11, by decide, by decide, by decide, by decide, by decide, e6, e7, e8, e9⟩
    · cases e4 : h 4 5 6
      · exact outer h hp e6 e7 (by rw [e5, e8]; decide) (by rw [e4, e8]) (by rw [e9, e5])
      · exact inner h hp e6 e7 (by rw [e5, e8]; decide) e4 e9
  · exact both h hp e6 e7 e5 e8

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1
