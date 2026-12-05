import OMAStatements.S_oeis_a143727

open OMA.S_oeis_a143727

def L {p} (h : Nat.Prime p) := And.intro (h.eq_one_or_self_of_dvd 3) (h.eq_one_or_self_of_dvd 5)

theorem OMA.solution : type_of% @OMA.S_oeis_a143727.main := by
  rintro n ⟨a, b, c, d, e, -⟩
  have := L a
  have := L b
  have := L c
  have := L d
  have := e.two_le
  omega
