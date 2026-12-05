import OMAStatements.S_oeis_a015134

/-!
# The three conjectures collected in OEIS A015134

Stephen Bartell proposed two sets of exact evaluations, in 2023 and 2024.
Elliot Nutt proposed the separate uniform lower bound in 2025. This split
allows the verified proof of Nutt's bound to stand independently of the
prime-power evaluations.
-/

namespace OMA.R_oeis_a015134_R1

def H1 : Prop := OMA.S_oeis_a015134.Bartell2023

def H2 : Prop := OMA.S_oeis_a015134.Bartell2024

def H3 : Prop := OMA.S_oeis_a015134.Nutt

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a015134.main := by
  intro first second lower
  exact ⟨first,second,lower⟩

end OMA.R_oeis_a015134_R1
