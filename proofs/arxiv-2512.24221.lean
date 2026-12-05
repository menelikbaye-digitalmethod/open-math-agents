import OMAStatements.S_arxiv_2512_24221

open OMA.S_arxiv_2512_24221

private theorem copies (n g : ℕ) :
    nimCopies n g = if n % 2 = 0 then 0 else g := by
  induction n with
  | zero => simp [nimCopies]
  | succ n ih =>
    rw [nimCopies, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have hn : n.succ % 2 = 1 := by omega
      simp [h, hn]
    · have hn : n.succ % 2 = 0 := by omega
      simp [h, hn]

private theorem star (n : ℕ) (hn : 0 < n) :
    starValue n = if n % 2 = 0 then 2 else 1 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [starValue, copies]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have hn' : n.succ % 2 = 1 := by omega
      simp [h, hn', mex]
    · have hn' : n.succ % 2 = 0 := by omega
      simp [h, hn', mex]

private theorem tree (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : 0 < n) :
    treeValue m n = if m % 2 = 0 then 1 else if n % 2 = 0 then 3 else 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [treeValue, copies, copies, copies, star m hm]
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one m with hₘ | hₘ
    · have hprev : (m - 1) % 2 = 1 := by omega
      have hval : treeValue m n = 1 := by
        by_cases h : n = 0
        · simp [h, treeValue]
        · simpa [hₘ] using ih (by omega)
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
        simp [hₘ, hprev, hval, h, mex]
    · have hprev : (m - 1) % 2 = 0 := by omega
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have hnext : n.succ % 2 = 1 := by omega
        by_cases hz : n = 0
        · simp [hₘ, hprev, hz, treeValue, mex]
        · have hval : treeValue m n = 3 := by simpa [hₘ, h] using ih (by omega)
          simp [hₘ, hprev, h, hnext, hval, mex]
      · have hnext : n.succ % 2 = 0 := by omega
        have hval : treeValue m n = 2 := by simpa [hₘ, h] using ih (by omega)
        simp [hₘ, hprev, h, hnext, hval, mex]

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24221.main := by
  exact ⟨star, fun n m hn hm => tree m hm n hn⟩
