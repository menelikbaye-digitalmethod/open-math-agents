import OMAReductions.R_Erdos982_erdos_982_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos982_erdos_982_R1_H1_R1_H2_R1_H2_R1_H1_R1

private abbrev Tgt : Prop := OMA.R_Erdos982_erdos_982_R1_H1_R1_H2_R1_H2_R1.H1

private def C : Prop := OMA.R_Erdos982_erdos_982_R1_H1_R1_H2_R1_H2_R1.H2

def H1 : Prop := C → Tgt

def H2 : Prop := (¬ C) → Tgt

theorem main : H1 → H2 → OMA.R_Erdos982_erdos_982_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  by_cases hc : C
  · exact h1 hc
  · exact h2 hc

end OMA.R_Erdos982_erdos_982_R1_H1_R1_H2_R1_H2_R1_H1_R1
