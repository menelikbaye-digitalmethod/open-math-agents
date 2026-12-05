import OMAStatements.S_oeis_a207820

/-! The original counterexample uses the first two eligible primes, 2 and 3.
Computing their counts identifies both terms directly. -/

open OMA.S_oeis_a207820

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a207820.main) := by
  let : DecidablePred P := fun q => by unfold P; infer_instance
  have p₂ : Nat.nth P 0 = 2 := Nat.nth_count (p := P) (n := 2) (by decide)
  have p₃ : Nat.nth P 1 = 3 := Nat.nth_count (p := P) (n := 3) (by decide)
  have b : a 3 ≤ 2 := by
    refine csInf_le' ⟨0, p₂.symm, ?_⟩
    intro q hq h
    change 2 * 3 < q ∧ q < Nat.nth P 1 * 3 at h
    rw [p₃] at h
    obtain rfl | rfl : q = 7 ∨ q = 8 := by omega
    all_goals exact (by decide : ¬ P _) hq
  intro h
  obtain ⟨hp, hq⟩ := h 3 (by decide)
  rw [le_antisymm b hp.two_le] at hq
  exact (by decide : ¬ Nat.Prime 6) hq
