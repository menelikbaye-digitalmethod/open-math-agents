import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_R2

/-!
# Pollock's tetrahedral conjecture by counting four-term exceptions

A bitset certificate covers all integers through 343867. For larger targets,
count four-term exceptions and use consecutive tetrahedral numbers as shifts.
-/

-- Reduction PollocksConjecture.pollock_tetrahedral.R2.H2.R1 of step PollocksConjecture.pollock_tetrahedral.R2.H2
-- Credit: @alexbesp18

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1

open PollocksConjecture

/-
Shift-and-OR bitset construction adapted from Left to Solve (https://lefttosolve.com).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Original construction credited to GitHub @Genbox, using Claude Opus 5.5 in Claude Code.
https://github.com/lefttosolve2/open-math-agents/pull/275
https://github.com/lefttosolve2/open-math-agents/blob/a67f78214a5b7e2ae04f896a9794dafe8aa42944/proofs/PollocksConjecture.pollock_tetrahedral.ncard_exceptions.lean
Changes: use five rounds to decide five-term coverage directly, without enumerating
four-term exceptions, and use the current upstream definition of tetrahedral numbers.
The same finite range was certified independently by @ppleskov (Claude Opus 5.5, Claude Code)
at https://github.com/lefttosolve2/open-math-agents/pull/27912.
-/

set_option maxRecDepth 2048 in
private theorem pollock_initial : ∀ n : ℕ, n ≤ 343867 →
    ∃ f : Fin 5 → ℕ, n = ∑ i, tetrahedral (f i) := by
  let extend (bits bound : ℕ) : ℕ :=
    Nat.rec 0 (fun k acc => acc ||| (bits <<< tetrahedral k)) bound
  have extend_bit (bits bound n : ℕ) :
      (extend bits bound).testBit n = true ↔
        ∃ k < bound, tetrahedral k ≤ n ∧
          bits.testBit (n - tetrahedral k) = true := by
    induction bound with
    | zero => simp [extend]
    | succ bound ih =>
      change ((extend bits bound) ||| (bits <<< tetrahedral bound)).testBit n = true ↔ _
      simp only [Nat.testBit_lor, Bool.or_eq_true, ih,
        Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨k, hk, h⟩ | ⟨hle, hbit⟩)
        · exact ⟨k, by omega, h⟩
        · exact ⟨bound, by omega, hle, hbit⟩
      · rintro ⟨k, hk, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact Or.inl ⟨k, hk, h⟩
        · exact Or.inr h
  let mask (rounds : ℕ) : ℕ := Nat.rec 1 (fun _ acc => extend acc 127) rounds
  have mask_succ (r : ℕ) : mask (r + 1) = extend (mask r) 127 := rfl
  have mask_sound (r n : ℕ) (h : (mask r).testBit n = true) :
      ∃ f : Fin r → ℕ, n = ∑ i, tetrahedral (f i) := by
    induction r generalizing n with
    | zero =>
      refine ⟨Fin.elim0, ?_⟩
      change (1 : ℕ).testBit n = true at h
      rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq] at h
      simpa using h.symm
    | succ r ih =>
      rw [mask_succ, extend_bit] at h
      obtain ⟨k, _, hk, hrest⟩ := h
      obtain ⟨f, hf⟩ := ih _ hrest
      refine ⟨Fin.snoc f k, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
  have mask_initial : mask 5 &&& (2 ^ 343868 - 1) = 2 ^ 343868 - 1 := by
    decide +kernel
  intro n hn
  apply mask_sound 5 n
  have h := congrArg (fun m : ℕ => m.testBit n) mask_initial
  simpa only [Nat.testBit_land, Nat.testBit_two_pow_sub_one, show n < 343868 by omega,
    decide_true, Bool.and_true] using h

/-- A block of consecutive tetrahedral shifts gives a five-term representation
when more shifts land in the interval than there are four-term exceptions there. -/
def H1 : Prop :=
  ∀ n lo hi start : ℕ, lo ≤ hi → hi ≤ n → n ≤ hi + tetrahedral start →
    lo + tetrahedral (start + (Set.Icc lo hi ∩ NotSumOfFourTetrahedral).ncard) ≤ n →
    ∃ f : Fin 5 → ℕ, n = ∑ i, tetrahedral (f i)

/-- Above the checked range, enough shifts beginning at zero remain above
the cutoff to outnumber the four-term exceptions in that interval. -/
def H2 : Prop :=
  ∀ n ≥ 343868,
    343868 + tetrahedral ((Set.Icc 343868 n ∩ NotSumOfFourTetrahedral).ncard) ≤ n

theorem main : H1 → H2 → OMA.R_PollocksConjecture_pollock_tetrahedral_R2.H2 := by
  intro hblock hsparse n _
  by_cases hn : n ≤ 343867
  · exact pollock_initial n hn
  · have hcut : 343868 ≤ n := by omega
    exact hblock n 343868 n 0 hcut le_rfl
      (by simp [tetrahedral]) (by simpa using hsparse n hcut)

end OMA.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1
