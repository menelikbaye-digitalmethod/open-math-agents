import OMAReductions.R_mse_1595838_R1

/-!
Original Fibonacci/totient argument: @grp06. The equality classification for totients
follows @marcusbuffett's pending proof (#28664); related work: @lettucrisp (#26074).
The index gap is obtained directly because n divides the positive difference m-n.
-/

theorem OMA.solution : OMA.R_mse_1595838_R1.H1 := by
  intro n m hn hnm hd he
  have hg := Nat.fib_mono (show n + 2 ≤ m by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hnm) (Nat.dvd_sub hd (dvd_refl n))
    omega)
  rw [Nat.fib_add_two] at hg
  have hs := Nat.fib_lt_fib_succ (n := n) (by omega)
  rcases Nat.eq_or_eq_of_totient_eq_totient (Nat.fib_dvd n m hd) he with h | h <;> omega
