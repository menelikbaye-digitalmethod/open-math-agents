import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H4_R1

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H4_R1_H2_R1

/-- A seeded interior with no forbidden progressions has the blue step-14 tail. -/
def H1 : Prop := ∀ c : ℕ → Bool, c 92 = true → c 95 = true →
  (∀ q : ℕ, 92 < q → q < 95 → c q = false) →
  (∀ (b : Bool) (a d : ℕ), 0 < a → 0 < d → a + (if b then 2 else 13) * d < 186 →
    (∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a + t.val * d) = b) → False) →
  ∀ t : Fin 14, 0 < t.val → c (t.val * 14) = false

/-- A seeded interior with no forbidden progressions has the red doubled pair 40, 80. -/
def H2 : Prop := ∀ c : ℕ → Bool, c 92 = true → c 95 = true →
  (∀ q : ℕ, 92 < q → q < 95 → c q = false) →
  (∀ (b : Bool) (a d : ℕ), 0 < a → 0 < d → a + (if b then 2 else 13) * d < 186 →
    (∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a + t.val * d) = b) → False) →
  c 40 = true ∧ c 80 = true

theorem main : H1 → H2 → OMA.R_Green14_W_3_14_R1_H1_R1_H4_R1.H2 := by
  intro blueTail redPair c h92 h95 hmiddle
  by_contra hnone
  have interior (b : Bool) (a d : ℕ) (_ : 0 < a) (hd : 0 < d)
      (hlast : a + (if b then 2 else 13) * d < 186)
      (hmono : ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a + t.val * d) = b) :
      False := by
    exact hnone ⟨b, a, d, hd, hlast, hmono⟩
  cases hzero : c 0 with
  | false =>
    apply hnone
    refine ⟨false, 0, 14, by decide, by decide, fun t _ => ?_⟩
    by_cases hz : t.val = 0
    · simpa [hz] using hzero
    · simpa using blueTail c h92 h95 hmiddle interior t (Nat.pos_of_ne_zero hz)
  | true =>
    obtain ⟨h40, h80⟩ := redPair c h92 h95 hmiddle interior
    apply hnone
    refine ⟨true, 0, 40, by decide, by decide, fun t ht => ?_⟩
    simp only [if_true] at ht
    have hcases : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
    rcases hcases with h | h | h
    · simpa [h] using hzero
    · simpa [h] using h40
    · simpa [h] using h80

end OMA.R_Green14_W_3_14_R1_H1_R1_H4_R1_H2_R1
