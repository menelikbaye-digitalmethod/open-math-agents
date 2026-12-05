import OMAReductions.R_erdos_451_R1
theorem OMA.solution : OMA.R_erdos_451_R1.H1 := fun k hk => by
  classical
  have := Nat.self_le_factorial (2 * k)
  have h : ∃ n, OMA.S_erdos_451.good k n := ⟨2 * (2 * k).factorial, by omega, fun p hp a b d => by
    obtain ⟨i, hi, e⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 d
    rw [Finset.mem_Icc] at hi
    have := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos b.le) 2) e
    rw [Nat.sub_sub_self (by omega)] at this
    have := Nat.le_of_dvd (by omega) this
    omega⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun _ => Nat.find_min' h⟩
