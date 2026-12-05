import OMAStatements.S_oeis_a286048
import Mathlib

/-!
# A286048: the transform is a concatenation of the 2-blocks 01 and 10

Write `t` for the Thue-Morse word, so `t (2 q) = t q` and `t (2 q + 1) = 1 - t q`: the word `t`
is a concatenation of the blocks 01 and 10, and 011 can only start at an even position.

Suppose the scan stands at an even position `2 q` before output letter `k`.
* If `t q = 0` and `t (q + 1) = 1`, then 011 starts there: the output is 1, the scan moves to
  `2 q + 3`, where no 011 starts, the next output is `t (2 q + 3) = 0`, and the scan moves to
  `2 q + 4`.
* Otherwise the two letters `t (2 q)`, `t (2 q + 1)` are copied (no 011 starts at `2 q + 1`), and
  the scan moves to `2 q + 2`.
In both cases the two output letters are 1, 0 or 0, 1 and the scan is again at an even position.
So among the output letters `2 j` and `2 j + 1` exactly one is 1, the n-th 1 has 0-based index
`2 n - 2` or `2 n - 1`, and `2 n - a n` is 1 or 0.
-/

open OMA.S_oeis_a286048

theorem OMA.A286048_tm_odd (q : ℕ) : tm (2 * q + 1) = (tm q + 1) % 2 := by
  unfold tm
  have h1 : (2 * q + 1) % 2 = 1 := by omega
  have h2 : (2 * q + 1) / 2 = q := by omega
  rw [Nat.digits_def' (by norm_num) (by omega), h1, h2, List.count_cons_self]
  omega

theorem OMA.A286048_tm_even (q : ℕ) : tm (2 * q) = tm q := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h
    rfl
  · unfold tm
    have h1 : (2 * q) % 2 = 0 := by omega
    have h2 : (2 * q) / 2 = q := by omega
    rw [Nat.digits_def' (by norm_num) (by omega), h1, h2]
    simp

theorem OMA.A286048_tm_lt (q : ℕ) : tm q = 0 ∨ tm q = 1 := by
  have h : tm q < 2 := Nat.mod_lt _ (by norm_num)
  omega

/-- From an even scan position, the next two output letters are 1, 0 or 0, 1 and the scan is
again at an even position. -/
theorem OMA.A286048_block (k q : ℕ) (hq : pos k = 2 * q) :
    ((w k = 1 ∧ w (k + 1) = 0) ∨ (w k = 0 ∧ w (k + 1) = 1)) ∧ ∃ q' : ℕ, pos (k + 2) = 2 * q' := by
  have e0 : tm (2 * q) = tm q := OMA.A286048_tm_even q
  have e1 : tm (2 * q + 1) = (tm q + 1) % 2 := OMA.A286048_tm_odd q
  have e2 : tm (2 * q + 2) = tm (q + 1) := by
    rw [show 2 * q + 2 = 2 * (q + 1) by ring]
    exact OMA.A286048_tm_even _
  have e3 : tm (2 * q + 3) = (tm (q + 1) + 1) % 2 := by
    rw [show 2 * q + 3 = 2 * (q + 1) + 1 by ring]
    exact OMA.A286048_tm_odd _
  have e4 : tm (2 * q + 4) = tm (q + 2) := by
    rw [show 2 * q + 4 = 2 * (q + 2) by ring]
    exact OMA.A286048_tm_even _
  have e5 : tm (2 * q + 5) = (tm (q + 2) + 1) % 2 := by
    rw [show 2 * q + 5 = 2 * (q + 2) + 1 by ring]
    exact OMA.A286048_tm_odd _
  have p1 : pos (k + 1) = if tm (2 * q) = 0 ∧ tm (2 * q + 1) = 1 ∧ tm (2 * q + 2) = 1
      then 2 * q + 3 else 2 * q + 1 := by
    rw [pos, hq]
  have w0 : w k = if tm (2 * q) = 0 ∧ tm (2 * q + 1) = 1 ∧ tm (2 * q + 2) = 1
      then 1 else tm (2 * q) := by
    rw [w, hq]
  have p2 : pos (k + 2) = if tm (pos (k + 1)) = 0 ∧ tm (pos (k + 1) + 1) = 1 ∧
      tm (pos (k + 1) + 2) = 1 then pos (k + 1) + 3 else pos (k + 1) + 1 := by
    rw [show k + 2 = k + 1 + 1 by ring, pos]
  have w1 : w (k + 1) = if tm (pos (k + 1)) = 0 ∧ tm (pos (k + 1) + 1) = 1 ∧
      tm (pos (k + 1) + 2) = 1 then 1 else tm (pos (k + 1)) := by
    rw [w]
  rw [e0, e1, e2] at p1 w0
  rcases OMA.A286048_tm_lt q with hx | hx
  · rcases OMA.A286048_tm_lt (q + 1) with hy | hy
    · -- the block 01 followed by 01: both letters are copied
      rw [hx, hy] at p1 w0
      norm_num at p1 w0
      rw [p1] at p2 w1
      rw [e1, e2, e3, hx, hy] at p2 w1
      norm_num at p2 w1
      exact ⟨Or.inr ⟨w0, w1⟩, q + 1, by omega⟩
    · -- the block 01 followed by 10: the word 011 is replaced
      rw [hx, hy] at p1 w0
      norm_num at p1 w0
      rw [p1] at p2 w1
      rw [show 2 * q + 3 + 1 = 2 * q + 4 by ring, show 2 * q + 3 + 2 = 2 * q + 5 by ring,
        e3, e4, e5, hy] at p2 w1
      rcases OMA.A286048_tm_lt (q + 2) with hz | hz
      · rw [hz] at p2 w1
        norm_num at p2 w1
        exact ⟨Or.inl ⟨w0, w1⟩, q + 2, by omega⟩
      · rw [hz] at p2 w1
        norm_num at p2 w1
        exact ⟨Or.inl ⟨w0, w1⟩, q + 2, by omega⟩
  · -- the block 10: both letters are copied
    rw [hx] at p1 w0
    norm_num at p1 w0
    rw [p1] at p2 w1
    rw [show 2 * q + 1 + 1 = 2 * q + 2 by ring, show 2 * q + 1 + 2 = 2 * q + 3 by ring,
      e1, e2, e3, hx] at p2 w1
    rcases OMA.A286048_tm_lt (q + 1) with hy | hy
    · rw [hy] at p2 w1
      norm_num at p2 w1
      exact ⟨Or.inl ⟨w0, w1⟩, q + 1, by omega⟩
    · rw [hy] at p2 w1
      norm_num at p2 w1
      exact ⟨Or.inl ⟨w0, w1⟩, q + 1, by omega⟩

/-- Exactly `j` letters 1 precede output index `2 j`, where the scan is at an even position. -/
theorem OMA.A286048_count (j : ℕ) :
    Nat.count (fun k => w k = 1) (2 * j) = j ∧ ∃ q : ℕ, pos (2 * j) = 2 * q := by
  induction j with
  | zero => exact ⟨by simp, 0, rfl⟩
  | succ j ih =>
    obtain ⟨hc, q, hq⟩ := ih
    obtain ⟨hw, q', hq'⟩ := OMA.A286048_block (2 * j) q hq
    refine ⟨?_, q', by rw [show 2 * (j + 1) = 2 * j + 2 by ring]; exact hq'⟩
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.count_succ, Nat.count_succ, hc]
    rcases hw with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]

theorem OMA.solution : type_of% @OMA.S_oeis_a286048.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hc, q, hq⟩ := OMA.A286048_count j
  obtain ⟨hw, _⟩ := OMA.A286048_block (2 * j) q hq
  have ha : a (j + 1) = Nat.nth (fun k => w k = 1) j + 1 := by
    unfold a
    simp
  rcases hw with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hnth := Nat.nth_count (p := fun k => w k = 1) h0
    rw [hc] at hnth
    right
    rw [ha, hnth]
    push_cast
    ring
  · have hc1 : Nat.count (fun k => w k = 1) (2 * j + 1) = j := by
      rw [Nat.count_succ, hc]
      simp [h0]
    have hnth := Nat.nth_count (p := fun k => w k = 1) h1
    rw [hc1] at hnth
    left
    rw [ha, hnth]
    push_cast
    ring
