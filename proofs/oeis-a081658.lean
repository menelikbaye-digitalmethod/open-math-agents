import OMAStatements.S_oeis_a081658

open OMA.S_oeis_a081658 in
theorem OMA.solution : type_of% @OMA.S_oeis_a081658.main := by
  intro n k hn hk hk'
  exact (Int.natCast_dvd_natCast.mpr
    (hn.dvd_choose_self (by omega) (by omega))).mul_right (eulerE k)
