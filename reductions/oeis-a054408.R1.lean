import OMAStatements.S_oeis_a054408
import Mathlib.Tactic

-- Reduction oeis-a054408.R1 of A054408: a(n) = smallest positive integer not already in sequence such that the partial sum a(1)+...+a(n) is prime.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a054408_R1

open OMA.S_oeis_a054408

/-- The greedy sequence exists. -/
def H1 : Prop := ∃ a : ℕ → ℕ, IsGreedy a

/-- Every even k > 20 occurs in every greedy sequence (the open tail of the conjecture). -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ k : ℕ, Even k → 20 < k → ∃ n : ℕ, 1 ≤ n ∧ a n = k

lemma partialSum_succ (a : ℕ → ℕ) (n : ℕ) :
    partialSum a (n + 1) = partialSum a n + a (n + 1) := by
  unfold partialSum
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) from by
    ext x; simp [Finset.mem_Icc]; omega]
  rw [Finset.sum_insert]
  · ring
  · simp [Finset.mem_Icc]

lemma partialSum_zero (a : ℕ → ℕ) : partialSum a 0 = 0 := by
  unfold partialSum
  simp

lemma used_succ (a : ℕ → ℕ) (n : ℕ) :
    used a (n + 1) = insert (a (n + 1)) (used a n) := by
  unfold used
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) from by
    ext x; simp [Finset.mem_Icc]; omega]
  simp

lemma used_zero (a : ℕ → ℕ) : used a 0 = ∅ := by
  unfold used
  simp

/-- If `c` is the smallest positive unused number with prime sum, then it is the next term. -/
lemma step {a : ℕ → ℕ} (ha : IsGreedy a) {n S : ℕ} {U : Finset ℕ} {c : ℕ}
    (hU : used a n = U) (hS : partialSum a n = S)
    (hel : 0 < c ∧ c ∉ U ∧ (S + c).Prime)
    (hmin : ∀ m < c, ¬ (0 < m ∧ m ∉ U ∧ (S + m).Prime)) :
    a (n + 1) = c := by
  obtain ⟨hela, hmina⟩ := ha n
  have helc : eligible a n c := by
    unfold eligible
    rw [hU, hS]
    exact hel
  have hle := hmina c helc
  by_contra hne
  have hlt : a (n + 1) < c := lt_of_le_of_ne hle hne
  have helm : 0 < a (n + 1) ∧ a (n + 1) ∉ U ∧ (S + a (n + 1)).Prime := by
    have h := hela
    unfold eligible at h
    rwa [hU, hS] at h
  exact hmin (a (n + 1)) hlt helm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a054408.main := by
  intro h1 h2
  obtain ⟨a, ha⟩ := h1
  refine ⟨a, ha, ?_⟩
  have e1 : a 1 = 2 := by
    refine step ha (n := 0) (S := 0) (U := (∅ : Finset ℕ)) (c := 2) ?_ ?_ ?_ ?_
    · exact used_zero a
    · exact partialSum_zero a
    · decide +kernel
    · intro m hm
      interval_cases m <;> decide +kernel
  have e2 : a 2 = 1 := by
    refine step ha (n := 1) (S := 2) (U := ({2} : Finset ℕ)) (c := 1) ?_ ?_ ?_ ?_
    · simp [used_succ, used_zero, e1] <;> decide
    · simp [partialSum_succ, partialSum_zero, e1]
    · decide +kernel
    · intro m hm
      interval_cases m <;> decide +kernel
  have e3 : a 3 = 4 := by
    refine step ha (n := 2) (S := 3) (U := ({2, 1} : Finset ℕ)) (c := 4) ?_ ?_ ?_ ?_
    · simp [used_succ, used_zero, e1, e2] <;> decide
    · simp [partialSum_succ, partialSum_zero, e1, e2]
    · decide +kernel
    · intro m hm
      interval_cases m <;> decide +kernel
  have e4 : a 4 = 6 := by
    refine step ha (n := 3) (S := 7) (U := ({2, 1, 4} : Finset ℕ)) (c := 6) ?_ ?_ ?_ ?_
    · simp [used_succ, used_zero, e1, e2, e3] <;> decide
    · simp [partialSum_succ, partialSum_zero, e1, e2, e3]
    · decide +kernel
    · intro m hm
      interval_cases m <;> decide +kernel
  have e5 : a 5 = 10 := by
    refine step ha (n := 4) (S := 13) (U := ({2, 1, 4, 6} : Finset ℕ)) (c := 10) ?_ ?_ ?_ ?_
    · simp [used_succ, used_zero, e1, e2, e3, e4] <;> decide
    · simp [partialSum_succ, partialSum_zero, e1, e2, e3, e4]
    · decide +kernel
    · intro m hm
      interval_cases m <;> decide +kernel
  have e6 : a 6 = 8 := by
    refine step ha (n := 5) (S := 23) (U := ({2, 1, 4, 6, 10} : Finset ℕ)) (c := 8) ?_ ?_ ?_ ?_
    · simp [used_succ, used_zero, e1, e2, e3, e4, e5] <;> decide
    · simp [partialSum_succ, partialSum_zero, e1, e2, e3, e4, e5]
    · decide +kernel
    · intro m hm
      interval_cases m <;> decide +kernel
  have e7 : a 7 = 12 := by
    refine step ha (n := 6) (S := 31) (U := ({2, 1, 4, 6, 10, 8} : Finset ℕ)) (c := 12) ?_ ?_ ?_ ?_
    · simp [used_succ, used_zero, e1, e2, e3, e4, e5, e6] <;> decide
    · simp [partialSum_succ, partialSum_zero, e1, e2, e3, e4, e5, e6]
    · decide +kernel
    · intro m hm
      interval_cases m <;> decide +kernel
  have e8 : a 8 = 16 := by
    refine step ha (n := 7) (S := 43) (U := ({2, 1, 4, 6, 10, 8, 12} : Finset ℕ)) (c := 16) ?_ ?_ ?_ ?_
    · simp [used_succ, used_zero, e1, e2, e3, e4, e5, e6, e7] <;> decide
    · simp [partialSum_succ, partialSum_zero, e1, e2, e3, e4, e5, e6, e7]
    · decide +kernel
    · intro m hm
      interval_cases m <;> decide +kernel
  have e9 : a 9 = 14 := by
    refine step ha (n := 8) (S := 59) (U := ({2, 1, 4, 6, 10, 8, 12, 16} : Finset ℕ)) (c := 14) ?_ ?_ ?_ ?_
    · simp [used_succ, used_zero, e1, e2, e3, e4, e5, e6, e7, e8] <;> decide
    · simp [partialSum_succ, partialSum_zero, e1, e2, e3, e4, e5, e6, e7, e8]
    · decide +kernel
    · intro m hm
      interval_cases m <;> decide +kernel
  have e10 : a 10 = 24 := by
    refine step ha (n := 9) (S := 73) (U := ({2, 1, 4, 6, 10, 8, 12, 16, 14} : Finset ℕ)) (c := 24) ?_ ?_ ?_ ?_
    · simp [used_succ, used_zero, e1, e2, e3, e4, e5, e6, e7, e8, e9] <;> decide
    · simp [partialSum_succ, partialSum_zero, e1, e2, e3, e4, e5, e6, e7, e8, e9]
    · decide +kernel
    · intro m hm
      interval_cases m <;> decide +kernel
  have e11 : a 11 = 30 := by
    refine step ha (n := 10) (S := 97) (U := ({2, 1, 4, 6, 10, 8, 12, 16, 14, 24} : Finset ℕ)) (c := 30) ?_ ?_ ?_ ?_
    · simp [used_succ, used_zero, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] <;> decide
    · simp [partialSum_succ, partialSum_zero, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
    · decide +kernel
    · intro m hm
      interval_cases m <;> decide +kernel
  have e12 : a 12 = 22 := by
    refine step ha (n := 11) (S := 127) (U := ({2, 1, 4, 6, 10, 8, 12, 16, 14, 24, 30} : Finset ℕ)) (c := 22) ?_ ?_ ?_ ?_
    · simp [used_succ, used_zero, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] <;> decide
    · simp [partialSum_succ, partialSum_zero, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
    · decide +kernel
    · intro m hm
      interval_cases m <;> decide +kernel
  have e13 : a 13 = 18 := by
    refine step ha (n := 12) (S := 149) (U := ({2, 1, 4, 6, 10, 8, 12, 16, 14, 24, 30, 22} : Finset ℕ)) (c := 18) ?_ ?_ ?_ ?_
    · simp [used_succ, used_zero, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] <;> decide
    · simp [partialSum_succ, partialSum_zero, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
    · decide +kernel
    · intro m hm
      interval_cases m <;> decide +kernel
  have e14 : a 14 = 26 := by
    refine step ha (n := 13) (S := 167) (U := ({2, 1, 4, 6, 10, 8, 12, 16, 14, 24, 30, 22, 18} : Finset ℕ)) (c := 26) ?_ ?_ ?_ ?_
    · simp [used_succ, used_zero, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13] <;> decide
    · simp [partialSum_succ, partialSum_zero, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
    · decide +kernel
    · intro m hm
      interval_cases m <;> decide +kernel
  have e15 : a 15 = 34 := by
    refine step ha (n := 14) (S := 193) (U := ({2, 1, 4, 6, 10, 8, 12, 16, 14, 24, 30, 22, 18, 26} : Finset ℕ)) (c := 34) ?_ ?_ ?_ ?_
    · simp [used_succ, used_zero, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14] <;> decide
    · simp [partialSum_succ, partialSum_zero, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
    · decide +kernel
    · intro m hm
      interval_cases m <;> decide +kernel
  have e16 : a 16 = 36 := by
    refine step ha (n := 15) (S := 227) (U := ({2, 1, 4, 6, 10, 8, 12, 16, 14, 24, 30, 22, 18, 26, 34} : Finset ℕ)) (c := 36) ?_ ?_ ?_ ?_
    · simp [used_succ, used_zero, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15] <;> decide
    · simp [partialSum_succ, partialSum_zero, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]
    · decide +kernel
    · intro m hm
      interval_cases m <;> decide +kernel
  have e17 : a 17 = 20 := by
    refine step ha (n := 16) (S := 263) (U := ({2, 1, 4, 6, 10, 8, 12, 16, 14, 24, 30, 22, 18, 26, 34, 36} : Finset ℕ)) (c := 20) ?_ ?_ ?_ ?_
    · simp [used_succ, used_zero, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16] <;> decide
    · simp [partialSum_succ, partialSum_zero, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16]
    · decide +kernel
    · intro m hm
      interval_cases m <;> decide +kernel
  intro k hk hk0
  by_cases hk20 : k ≤ 20
  · interval_cases k <;>
      first
      | exact absurd hk (by decide)
      | exact ⟨1, by norm_num, e1⟩
      | exact ⟨3, by norm_num, e3⟩
      | exact ⟨4, by norm_num, e4⟩
      | exact ⟨6, by norm_num, e6⟩
      | exact ⟨5, by norm_num, e5⟩
      | exact ⟨7, by norm_num, e7⟩
      | exact ⟨9, by norm_num, e9⟩
      | exact ⟨8, by norm_num, e8⟩
      | exact ⟨13, by norm_num, e13⟩
      | exact ⟨17, by norm_num, e17⟩
  · push Not at hk20
    exact h2 a ha k hk hk20

end OMA.R_oeis_a054408_R1
