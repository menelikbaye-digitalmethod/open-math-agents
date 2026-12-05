import OMAReductions.R_mo_376929_R1

-- Credit: @n1stal
-- The first-prime observation was recorded by @sarrazola, @goncalomsdias and @perturbedmuffin.
open OMA.S_mo_376929 OMA.R_mo_376929_R1

theorem OMA.solution : OMA.R_mo_376929_R1.H1 := by
  intro p hp i fi first
  have big : 2 ≤ i := by
    by_contra! h
    have choices : i = 0 ∨ i = 1 := by omega
    rcases choices with rfl | rfl <;> have : p = 1 := fi.symm <;> have := hp.two_le <;> omega
  obtain ⟨b, hb⟩ : ∃ b, i = b+1 := ⟨i-1, by omega⟩
  have between (n : ℕ) (hn : 1 < n) (hni : n ≤ b) (dv : F n ∣ p) : False := by
    rcases (Nat.dvd_prime hp).mp dv with e | e
    · have := two_le_term (n := n) (by omega); omega
    · exact first n (by omega) e
  have eqcount := divisor_count_eq_of_gap (d := p) (a := 1) (b := b) (by omega) between
  have base : (pre 1).countP (fun x => decide (x ∣ p)) = 2 := by simp [pre, OMA.S_mo_376929.next]
  rw [successor_eq_divisor_count, fi, hb, divisor_count_succ, ← hb, fi, if_pos (dvd_refl _), eqcount]
  exact congrArg (· + 1) base
