import OMAStatements.S_arxiv_1805_07329
-- Credit: @LordMike. Shortened from the proof by @marcusbuffett.

/-!
# arXiv 1805.07329: the Width Theorem for the N-Queens problem

Proof of the statement in `statements/arxiv-1805.07329.lean`, following Lemmas 1.6 to
1.10 of the paper: for each residue class of `N` an explicit Queen function of width at
most 3, with values `2 i + b` reduced modulo `N + 1`.
-/

namespace OMA.P_arxiv_1805_07329

open OMA.S_arxiv_1805_07329

lemma mod3 (x n : ℕ) (h : x < 3 * n) :
    x % n = if x < n then x else if x < 2 * n then x - n else x - 2 * n := by
  split_ifs with h1 h2
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- Turn the integer diagonal condition into two natural-number conditions. -/
lemma diag_iff (i j u v : ℕ) (hij : i < j) (h1 : u + (j - i) ≠ v) (h2 : v + (j - i) ≠ u) :
    ((j : ℤ) - i) ≠ |(u : ℤ) - v| := by
  intro h
  rcases abs_cases ((u : ℤ) - v) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] at h <;> omega

/-- Width 1, Lemma 1.7: `N ≡ 0, 4 (mod 6)`. -/
def A7 (N i : ℕ) : ℕ := (2 * i) % (N + 1)

/-- Width 2, Lemma 1.8: `N ≡ 1, 5 (mod 6)`. -/
def A8 (N i : ℕ) : ℕ := if 2 * i < N then (2 * i) % (N + 1) else (2 * i + 1) % (N + 1)

/-- Width 2, Lemma 1.6: `N ≡ 8 (mod 12)`. -/
def A6 (N i : ℕ) : ℕ :=
  if 2 * i ≤ N then (2 * i) % (N + 1)
  else if i % 2 = 1 then (2 * i + 2) % (N + 1) else (2 * i + (N - 1)) % (N + 1)

/-- Width 3, Lemma 1.9: `N ≡ 2 (mod 12)`. -/
def A9 (N i : ℕ) : ℕ :=
  if 2 * i < N then (if i % 2 = 1 then (2 * i + 4) % (N + 1) else (2 * i) % (N + 1))
  else if i < N then (2 * i + 2) % (N + 1) else (2 * i + 4) % (N + 1)

/-- Width 3, Lemma 1.10: `N ≡ 3 (mod 6)`. -/
def A10 (N i : ℕ) : ℕ :=
  if 2 * i + 1 < N then (2 * i + 2) % (N + 1)
  else if 2 * i + 1 = N then (2 * i + 4) % (N + 1) else (2 * i + 5) % (N + 1)

lemma spec6 (N : ℕ) (hN : N % 12 = 8) (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) :
      (2 * i ≤ N ∧ A6 N i = 2 * i) ∨
      (N < 2 * i ∧ i % 2 = 1 ∧ A6 N i + (N + 1) = 2 * i + 2) ∨
      (N < 2 * i ∧ i % 2 = 0 ∧ A6 N i + 2 * (N + 1) = 2 * i + (N - 1)) := by
  simp only [A6]; simp (disch := omega) only [mod3]; split_ifs <;> omega

theorem sol6 (N : ℕ) (hN : N % 12 = 8) : IsSolution N (A6 N) := by
  refine ⟨fun i hi hiN => ?_, fun i j hi hij hj => ?_⟩
  · rcases spec6 N hN i hi hiN with h|h|h <;> omega
  · rcases spec6 N hN i hi (by omega) with h|h|h <;>
    rcases spec6 N hN j (by omega) hj with h'|h'|h' <;>
    exact ⟨by omega, diag_iff _ _ _ _ hij (by omega) (by omega)⟩

lemma spec7 (N : ℕ) (hN : N % 6 = 0 ∨ N % 6 = 4) (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) :
      (2 * i ≤ N ∧ A7 N i = 2 * i) ∨
      (N < 2 * i ∧ A7 N i + (N + 1) = 2 * i) := by
  simp only [A7]; simp (disch := omega) only [mod3]; split_ifs <;> omega

theorem sol7 (N : ℕ) (hN : N % 6 = 0 ∨ N % 6 = 4) : IsSolution N (A7 N) := by
  refine ⟨fun i hi hiN => ?_, fun i j hi hij hj => ?_⟩
  · rcases spec7 N hN i hi hiN with h|h <;> omega
  · rcases spec7 N hN i hi (by omega) with h|h <;>
    rcases spec7 N hN j (by omega) hj with h'|h' <;>
    exact ⟨by omega, diag_iff _ _ _ _ hij (by omega) (by omega)⟩

lemma spec8 (N : ℕ) (hN : N % 6 = 1 ∨ N % 6 = 5) (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) :
      (2 * i < N ∧ A8 N i = 2 * i) ∨
      (N < 2 * i ∧ A8 N i + (N + 1) = 2 * i + 1) := by
  simp only [A8]; simp (disch := omega) only [mod3]; split_ifs <;> omega

theorem sol8 (N : ℕ) (hN : N % 6 = 1 ∨ N % 6 = 5) : IsSolution N (A8 N) := by
  refine ⟨fun i hi hiN => ?_, fun i j hi hij hj => ?_⟩
  · rcases spec8 N hN i hi hiN with h|h <;> omega
  · rcases spec8 N hN i hi (by omega) with h|h <;>
    rcases spec8 N hN j (by omega) hj with h'|h' <;>
    exact ⟨by omega, diag_iff _ _ _ _ hij (by omega) (by omega)⟩

lemma spec9 (N : ℕ) (hN : N % 12 = 2) (h4 : 3 < N) (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) :
      (2 * i < N ∧ i % 2 = 1 ∧ A9 N i = 2 * i + 4) ∨
      (2 * i < N ∧ i % 2 = 0 ∧ A9 N i = 2 * i) ∨
      (N ≤ 2 * i ∧ i < N ∧ A9 N i + (N + 1) = 2 * i + 2) ∨
      (i = N ∧ A9 N i = 2) := by
  simp only [A9]; simp (disch := omega) only [mod3]; split_ifs <;> omega

theorem sol9 (N : ℕ) (hN : N % 12 = 2) (h4 : 3 < N) : IsSolution N (A9 N) := by
  refine ⟨fun i hi hiN => ?_, fun i j hi hij hj => ?_⟩
  · rcases spec9 N hN h4 i hi hiN with h|h|h|h <;> omega
  · rcases spec9 N hN h4 i hi (by omega) with h|h|h|h <;>
    rcases spec9 N hN h4 j (by omega) hj with h'|h'|h'|h' <;>
    exact ⟨by omega, diag_iff _ _ _ _ hij (by omega) (by omega)⟩

lemma spec10 (N : ℕ) (hN : N % 6 = 3) (h4 : 3 < N) (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) :
      (2 * i + 1 < N ∧ A10 N i = 2 * i + 2) ∨
      (2 * i + 1 = N ∧ A10 N i = 2) ∨
      (N < 2 * i + 1 ∧ i + 1 < N ∧ A10 N i + (N + 1) = 2 * i + 5) ∨
      (N ≤ i + 1 ∧ A10 N i + 2 * (N + 1) = 2 * i + 5) := by
  simp only [A10]; simp (disch := omega) only [mod3]; split_ifs <;> omega

theorem sol10 (N : ℕ) (hN : N % 6 = 3) (h4 : 3 < N) : IsSolution N (A10 N) := by
  refine ⟨fun i hi hiN => ?_, fun i j hi hij hj => ?_⟩
  · rcases spec10 N hN h4 i hi hiN with h|h|h|h <;> omega
  · rcases spec10 N hN h4 i hi (by omega) with h|h|h|h <;>
    rcases spec10 N hN h4 j (by omega) hj with h'|h'|h'|h' <;>
    exact ⟨by omega, diag_iff _ _ _ _ hij (by omega) (by omega)⟩

theorem w7 (N : ℕ) (h4 : 3 < N) : IsQueenFunctionOfWidthLE N 3 (A7 N) := by
  refine ⟨1, by norm_num, fun t => if t = 0 then 1 else N + 1,
    by simp, by simp, ?_, ?_⟩
  · intro t ht; interval_cases t; simp; omega
  · intro t ht; interval_cases t
    refine ⟨⟨2, 0, by norm_num, by omega, by omega, ?_⟩, ⟨2, 0, by norm_num, by omega, by omega, ?_⟩⟩
    all_goals
      intro i hi
      simp only [Set.mem_setOf_eq, Nat.odd_iff, Nat.even_iff] at hi
      norm_num at hi
      try simp only [Nat.odd_iff, Nat.even_iff, ← Nat.not_even_iff_odd] at hi
      simp only [A7]
      (try split_ifs) <;> first | rfl | (simp; done) | omega

theorem w8 (N : ℕ) (hN : N % 6 = 1 ∨ N % 6 = 5) (h4 : 3 < N) : IsQueenFunctionOfWidthLE N 3 (A8 N) := by
  refine ⟨2, by norm_num, fun t => if t = 0 then 1 else if t = 1 then (N + 1) / 2 else N + 1,
    by simp, by simp, ?_, ?_⟩
  · intro t ht; interval_cases t <;> simp <;> omega
  · intro t ht; interval_cases t
    on_goal 2 => refine ⟨⟨2, 1, by norm_num, by omega, by omega, ?_⟩, ⟨2, 1, by norm_num, by omega, by omega, ?_⟩⟩
    refine ⟨⟨2, 0, by norm_num, by omega, by omega, ?_⟩, ⟨2, 0, by norm_num, by omega, by omega, ?_⟩⟩
    all_goals
      intro i hi
      simp only [Set.mem_setOf_eq, Nat.odd_iff, Nat.even_iff] at hi
      norm_num at hi
      try simp only [Nat.odd_iff, Nat.even_iff, ← Nat.not_even_iff_odd] at hi
      simp only [A8]
      (try split_ifs) <;> first | rfl | (simp; done) | omega

theorem w6 (N : ℕ) (hN : N % 12 = 8) : IsQueenFunctionOfWidthLE N 3 (A6 N) := by
  refine ⟨2, by norm_num, fun t => if t = 0 then 1 else if t = 1 then N / 2 + 1 else N + 1,
    by simp, by simp, ?_, ?_⟩
  · intro t ht; interval_cases t <;> simp <;> omega
  · intro t ht; interval_cases t
    on_goal 2 => refine ⟨⟨2, 2, by norm_num, by omega, by omega, ?_⟩, ⟨2, N - 1, by norm_num, by omega, by omega, ?_⟩⟩
    refine ⟨⟨2, 0, by norm_num, by omega, by omega, ?_⟩, ⟨2, 0, by norm_num, by omega, by omega, ?_⟩⟩
    all_goals
      intro i hi
      simp only [Set.mem_setOf_eq, Nat.odd_iff, Nat.even_iff] at hi
      norm_num at hi
      try simp only [Nat.odd_iff, Nat.even_iff, ← Nat.not_even_iff_odd] at hi
      simp only [A6]
      (try split_ifs) <;> first | rfl | (simp; done) | omega

theorem w9 (N : ℕ) (hN : N % 12 = 2) (h4 : 3 < N) : IsQueenFunctionOfWidthLE N 3 (A9 N) := by
  refine ⟨3, by norm_num, fun t => if t = 0 then 1 else if t = 1 then N / 2 else if t = 2 then N else N + 1,
    by simp, by simp, ?_, ?_⟩
  · intro t ht; interval_cases t <;> simp <;> omega
  · intro t ht; interval_cases t
    on_goal 3 => refine ⟨⟨2, 4, by norm_num, by omega, by omega, ?_⟩, ⟨2, 4, by norm_num, by omega, by omega, ?_⟩⟩
    on_goal 2 => refine ⟨⟨2, 2, by norm_num, by omega, by omega, ?_⟩, ⟨2, 2, by norm_num, by omega, by omega, ?_⟩⟩
    refine ⟨⟨2, 4, by norm_num, by omega, by omega, ?_⟩, ⟨2, 0, by norm_num, by omega, by omega, ?_⟩⟩
    all_goals
      intro i hi
      simp only [Set.mem_setOf_eq, Nat.odd_iff, Nat.even_iff] at hi
      norm_num at hi
      try simp only [Nat.odd_iff, Nat.even_iff, ← Nat.not_even_iff_odd] at hi
      simp only [A9]
      (try split_ifs) <;> first | rfl | (simp; done) | omega

theorem w10 (N : ℕ) (hN : N % 6 = 3) (h4 : 3 < N) : IsQueenFunctionOfWidthLE N 3 (A10 N) := by
  refine ⟨3, by norm_num, fun t => if t = 0 then 1 else if t = 1 then (N - 1) / 2 else if t = 2 then (N + 1) / 2 else N + 1,
    by simp, by simp, ?_, ?_⟩
  · intro t ht; interval_cases t <;> simp <;> omega
  · intro t ht; interval_cases t
    on_goal 3 => refine ⟨⟨2, 5, by norm_num, by omega, by omega, ?_⟩, ⟨2, 5, by norm_num, by omega, by omega, ?_⟩⟩
    on_goal 2 => refine ⟨⟨2, 4, by norm_num, by omega, by omega, ?_⟩, ⟨2, 4, by norm_num, by omega, by omega, ?_⟩⟩
    refine ⟨⟨2, 2, by norm_num, by omega, by omega, ?_⟩, ⟨2, 2, by norm_num, by omega, by omega, ?_⟩⟩
    all_goals
      intro i hi
      simp only [Set.mem_setOf_eq, Nat.odd_iff, Nat.even_iff] at hi
      norm_num at hi
      try simp only [Nat.odd_iff, Nat.even_iff, ← Nat.not_even_iff_odd] at hi
      simp only [A10]
      (try split_ifs) <;> first | rfl | (simp; done) | omega

theorem main_proof : type_of% @OMA.S_arxiv_1805_07329.main := by
  intro N h4
  by_cases h7 : N % 6 = 0 ∨ N % 6 = 4
  · exact ⟨A7 N, sol7 N h7, w7 N h4⟩
  by_cases h8 : N % 6 = 1 ∨ N % 6 = 5
  · exact ⟨A8 N, sol8 N h8, w8 N h8 h4⟩
  by_cases h10 : N % 6 = 3
  · exact ⟨A10 N, sol10 N h10 h4, w10 N h10 h4⟩
  by_cases h6 : N % 12 = 8
  · exact ⟨A6 N, sol6 N h6, w6 N h6⟩
  have h9 : N % 12 = 2 := by omega
  exact ⟨A9 N, sol9 N h9 h4, w9 N h9 h4⟩

end OMA.P_arxiv_1805_07329

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_07329.main :=
  OMA.P_arxiv_1805_07329.main_proof
