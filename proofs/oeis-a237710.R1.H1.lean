import OMAReductions.R_oeis_a237710_R1

-- Step oeis-a237710.R1.H1: hypothesis H1 of reduction oeis-a237710.R1
-- H1 := ∀ n : ℕ, 2 < n → n ≤ 100 →     ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare (Nat.primeCounting (n - p))
-- Proof: explicit prime witnesses p with n - p in a small set where pi(n - p) is 0, 1, 4 or 9.

lemma sq_pc_1 : IsSquare (Nat.primeCounting 1) := ⟨0, by decide⟩
lemma sq_pc_2 : IsSquare (Nat.primeCounting 2) := ⟨1, by decide⟩
lemma sq_pc_7 : IsSquare (Nat.primeCounting 7) := ⟨2, by decide⟩
lemma sq_pc_8 : IsSquare (Nat.primeCounting 8) := ⟨2, by decide⟩
lemma sq_pc_9 : IsSquare (Nat.primeCounting 9) := ⟨2, by decide⟩
lemma sq_pc_10 : IsSquare (Nat.primeCounting 10) := ⟨2, by decide⟩
lemma sq_pc_23 : IsSquare (Nat.primeCounting 23) := ⟨3, by decide⟩
lemma sq_pc_24 : IsSquare (Nat.primeCounting 24) := ⟨3, by decide⟩
lemma sq_pc_27 : IsSquare (Nat.primeCounting 27) := ⟨3, by decide⟩
lemma sq_pc_28 : IsSquare (Nat.primeCounting 28) := ⟨3, by decide⟩

theorem OMA.solution : OMA.R_oeis_a237710_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨3, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨3, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨5, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨5, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨7, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨7, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨3, by norm_num, by norm_num, sq_pc_7⟩
  · exact ⟨3, by norm_num, by norm_num, sq_pc_8⟩
  · exact ⟨11, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨11, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨13, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨13, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨7, by norm_num, by norm_num, sq_pc_9⟩
  · exact ⟨7, by norm_num, by norm_num, sq_pc_10⟩
  · exact ⟨17, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨17, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨19, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨19, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨13, by norm_num, by norm_num, sq_pc_9⟩
  · exact ⟨13, by norm_num, by norm_num, sq_pc_10⟩
  · exact ⟨23, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨23, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨19, by norm_num, by norm_num, sq_pc_7⟩
  · exact ⟨19, by norm_num, by norm_num, sq_pc_8⟩
  · exact ⟨19, by norm_num, by norm_num, sq_pc_9⟩
  · exact ⟨19, by norm_num, by norm_num, sq_pc_10⟩
  · exact ⟨29, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨29, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨31, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨31, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨11, by norm_num, by norm_num, sq_pc_23⟩
  · exact ⟨11, by norm_num, by norm_num, sq_pc_24⟩
  · exact ⟨29, by norm_num, by norm_num, sq_pc_7⟩
  · exact ⟨29, by norm_num, by norm_num, sq_pc_8⟩
  · exact ⟨37, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨37, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨31, by norm_num, by norm_num, sq_pc_9⟩
  · exact ⟨31, by norm_num, by norm_num, sq_pc_10⟩
  · exact ⟨41, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨41, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨43, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨43, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨37, by norm_num, by norm_num, sq_pc_9⟩
  · exact ⟨37, by norm_num, by norm_num, sq_pc_10⟩
  · exact ⟨47, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨47, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨43, by norm_num, by norm_num, sq_pc_7⟩
  · exact ⟨43, by norm_num, by norm_num, sq_pc_8⟩
  · exact ⟨43, by norm_num, by norm_num, sq_pc_9⟩
  · exact ⟨43, by norm_num, by norm_num, sq_pc_10⟩
  · exact ⟨53, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨53, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨47, by norm_num, by norm_num, sq_pc_9⟩
  · exact ⟨47, by norm_num, by norm_num, sq_pc_10⟩
  · exact ⟨31, by norm_num, by norm_num, sq_pc_27⟩
  · exact ⟨31, by norm_num, by norm_num, sq_pc_28⟩
  · exact ⟨59, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨59, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨61, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨61, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨41, by norm_num, by norm_num, sq_pc_23⟩
  · exact ⟨41, by norm_num, by norm_num, sq_pc_24⟩
  · exact ⟨59, by norm_num, by norm_num, sq_pc_7⟩
  · exact ⟨59, by norm_num, by norm_num, sq_pc_8⟩
  · exact ⟨67, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨67, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨61, by norm_num, by norm_num, sq_pc_9⟩
  · exact ⟨61, by norm_num, by norm_num, sq_pc_10⟩
  · exact ⟨71, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨71, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨73, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨73, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨67, by norm_num, by norm_num, sq_pc_9⟩
  · exact ⟨67, by norm_num, by norm_num, sq_pc_10⟩
  · exact ⟨71, by norm_num, by norm_num, sq_pc_7⟩
  · exact ⟨71, by norm_num, by norm_num, sq_pc_8⟩
  · exact ⟨79, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨79, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨73, by norm_num, by norm_num, sq_pc_9⟩
  · exact ⟨73, by norm_num, by norm_num, sq_pc_10⟩
  · exact ⟨83, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨83, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨79, by norm_num, by norm_num, sq_pc_7⟩
  · exact ⟨79, by norm_num, by norm_num, sq_pc_8⟩
  · exact ⟨79, by norm_num, by norm_num, sq_pc_9⟩
  · exact ⟨79, by norm_num, by norm_num, sq_pc_10⟩
  · exact ⟨89, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨89, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨83, by norm_num, by norm_num, sq_pc_9⟩
  · exact ⟨83, by norm_num, by norm_num, sq_pc_10⟩
  · exact ⟨71, by norm_num, by norm_num, sq_pc_23⟩
  · exact ⟨71, by norm_num, by norm_num, sq_pc_24⟩
  · exact ⟨89, by norm_num, by norm_num, sq_pc_7⟩
  · exact ⟨89, by norm_num, by norm_num, sq_pc_8⟩
  · exact ⟨97, by norm_num, by norm_num, sq_pc_1⟩
  · exact ⟨97, by norm_num, by norm_num, sq_pc_2⟩
  · exact ⟨73, by norm_num, by norm_num, sq_pc_27⟩
