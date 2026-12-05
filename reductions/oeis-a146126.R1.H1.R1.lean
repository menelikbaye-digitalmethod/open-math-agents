import OMAReductions.R_oeis_a146126_R1

/-!
Group widths 7 through 9 together and give each larger width its own
kernel check. The six values are those of @Mapika's reduction. The
grouping reflects the per-width range certificates in @galgantar's
direct proof in PR #139330.
-/

namespace OMA.R_oeis_a146126_R1_H1_R1

open OMA.S_oeis_a146126

def H1 : Prop := a 7 = 43201 ∧ a 8 = 125064 ∧ a 9 = 290427

def H2 : Prop := a 10 = 583948

def H3 : Prop := a 11 = 1060251

def H4 : Prop := a 12 = 1783944

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a146126_R1.H1 := by
  rintro ⟨h7, h8, h9⟩ h10 h11 h12 n hn hu
  interval_cases n
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12

end OMA.R_oeis_a146126_R1_H1_R1
