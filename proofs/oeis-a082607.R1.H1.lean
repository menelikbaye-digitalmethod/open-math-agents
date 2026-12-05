import OMAReductions.R_oeis_a082607_R1

/-!
Proof of `oeis-a082607.R1.H1`:
Any sequence satisfying `IsA082607` is injective (each `a (m + 1)` avoids all `a i` for `i ≤ m`)
and takes values in `InA008784` (for `n = 0`, `a 0 = 1` satisfies `0^2 = -1` in `ZMod 1`; for
`n = m + 1`, `a (m + 1) * a m = s^2 + 1` gives `a (m + 1) > 0` and `(s : ZMod (a (m + 1)))^2 = -1`).
-/

open OMA.S_oeis_a082607

theorem OMA.solution : OMA.R_oeis_a082607_R1.H1 := by
  intro a ha
  refine ⟨?_, ?_⟩
  · intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact False.elim ((ha.2 m).1.1 i (by omega) hij)
    · rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact False.elim ((ha.2 m).1.1 j (by omega) hij.symm)
  · intro n
    cases n with
    | zero =>
      rw [ha.1]
      exact ⟨by decide, 0, Subsingleton.elim _ _⟩
    | succ m =>
      obtain ⟨s, hs⟩ := (ha.2 m).1.2
      refine ⟨by nlinarith, (s : ZMod (a (m + 1))), ?_⟩
      apply eq_neg_of_add_eq_zero_left
      have hcast : ((s ^ 2 + 1 : ℕ) : ZMod (a (m + 1))) = 0 := by
        rw [← hs]
        simp [Nat.cast_mul]
      simpa [Nat.cast_add, Nat.cast_pow] using hcast
