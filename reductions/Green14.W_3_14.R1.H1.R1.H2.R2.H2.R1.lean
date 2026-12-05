import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R2

/-! The two centered anchor intervals are independent finite obstructions. -/

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 87 = true → c 93 = true →
    (∀ q, 87 < q → q < 93 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 181 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 86 = true → c 93 = true →
    (∀ q, 86 < q → q < 93 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 180 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2.H2 := by
  intro first second c p cases leftRed rightRed gap _
  rcases cases with rfl | rfl
  · exact first c leftRed rightRed gap
  · exact second c leftRed rightRed gap

end OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2_H2_R1
