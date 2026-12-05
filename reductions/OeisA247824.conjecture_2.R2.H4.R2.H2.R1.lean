import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R2

namespace OMA.R_OeisA247824_conjecture_2_R2_H4_R2_H2_R1


/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (Nat.primeCounting 11092009835083 % 9 = 7)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (Nat.primeCounting 30110134441897 % 5 = 3)

theorem main : H1 → H2 → OMA.R_OeisA247824_conjecture_2_R2_H4_R2.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_OeisA247824_conjecture_2_R2_H4_R2_H2_R1
