import OMAStatements.S_oeis_a211482
import Mathlib

open OMA.S_oeis_a211482

private lemma sol_pos {a b c : ℤ} (h : a * b + a * c + b * c = a * b * c)
    (ha : a ≠ 0 ∧ a ≠ 1) (hb : b ≠ 0 ∧ b ≠ 1) (hc : c ≠ 0 ∧ c ≠ 1) : 2 ≤ a := by
  by_contra! ha'
  have ha1 : a ≤ -1 := by omega
  rcases (show b ≤ -1 ∨ 2 ≤ b by omega) with hb' | hb' <;>
  rcases (show c ≤ -1 ∨ 2 ≤ c by omega) with hc' | hc'
  · have : 1 ≤ a * b := by nlinarith
    have : 1 ≤ b * c := by nlinarith
    nlinarith
  · have : 1 ≤ a * b := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ c by omega) (show 0 ≤ a * b by nlinarith)]
  · have : 1 ≤ a * c := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ b by omega) (show 0 ≤ a * c by nlinarith)]
  · have hbc : 0 ≤ b * c - b - c := by nlinarith
    have : a * (b * c - b - c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hbc
    nlinarith

private lemma sol_le6 {a b c : ℤ} (h : a * b + a * c + b * c = a * b * c)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) : a ≤ 6 := by
  by_contra! ha'
  rcases (show b = 2 ∨ 3 ≤ b by omega) with rfl | hb3
  · rcases (show c = 2 ∨ 3 ≤ c by omega) with rfl | hc3 <;> nlinarith
  · rcases (show c = 2 ∨ 3 ≤ c by omega) with rfl | hc3
    · nlinarith
    · have h1 : b * c ≤ 3 * (b * c - b - c) := by nlinarith
      have h2 : 7 * (b * c - b - c) ≤ a * (b * c - b - c) :=
        mul_le_mul_of_nonneg_right (by omega) (by nlinarith)
      nlinarith

private lemma small {w x y : ℤ} (hs : Sol w x y)
    (hw : w ≠ 0 ∧ w ≠ 1) (hx : x ≠ 0 ∧ x ≠ 1) (hy : y ≠ 0 ∧ y ≠ 1) :
    (2 ≤ w ∧ w ≤ 6) ∧ (2 ≤ x ∧ x ≤ 6) ∧ (2 ≤ y ∧ y ≤ 6) := by
  have h1 : w * x + w * y + x * y = w * x * y := hs
  have h2 : x * w + x * y + w * y = x * w * y := by linarith
  have h3 : y * w + y * x + w * x = y * w * x := by linarith
  have pw := sol_pos h1 hw hx hy
  have px := sol_pos h2 hx hw hy
  have py := sol_pos h3 hy hw hx
  exact ⟨⟨pw, sol_le6 h1 pw px py⟩, ⟨px, sol_le6 h2 px pw py⟩, ⟨py, sol_le6 h3 py pw px⟩⟩

private def shell (k : ℤ) : Finset Triple :=
  {(k, 0, 0), (-k, 0, 0), (0, k, 0), (0, -k, 0), (0, 0, k), (0, 0, -k),
   (1, k, -k), (1, -k, k), (k, 1, -k), (-k, 1, k), (k, -k, 1), (-k, k, 1)}

private lemma mem_sol (n : ℕ) (w x y : ℤ) :
    (w, x, y) ∈ solutions n ↔
      ((-(n : ℤ) ≤ w ∧ w ≤ n) ∧ (-(n : ℤ) ≤ x ∧ x ≤ n) ∧ (-(n : ℤ) ≤ y ∧ y ≤ n)) ∧ Sol w x y := by
  simp [solutions, Finset.mem_product]

private lemma outer (n : ℕ) (hn : 6 ≤ n) {w x y : ℤ}
    (hnxt : (w, x, y) ∈ solutions (n + 1)) (hprev : (w, x, y) ∉ solutions n) :
    (w, x, y) ∈ shell ((n : ℤ) + 1) := by
  rw [mem_sol, Nat.cast_add, Nat.cast_one] at hnxt
  rw [mem_sol] at hprev
  obtain ⟨hb, hs⟩ := hnxt
  have hbad : ¬((-(n : ℤ) ≤ w ∧ w ≤ n) ∧ (-(n : ℤ) ≤ x ∧ x ≤ n) ∧ (-(n : ℤ) ≤ y ∧ y ≤ n)) :=
    fun h => hprev ⟨h, hs⟩
  by_cases hw : w = 0
  · rcases mul_eq_zero.mp (by simpa [Sol, hw] using hs : x * y = 0) with h | h
    · rcases (show y = (n : ℤ) + 1 ∨ y = -((n : ℤ) + 1) by omega) with e | e <;> simp [shell, hw, h, e]
    · rcases (show x = (n : ℤ) + 1 ∨ x = -((n : ℤ) + 1) by omega) with e | e <;> simp [shell, hw, h, e]
  by_cases hx : x = 0
  · rcases mul_eq_zero.mp (by simpa [Sol, hx] using hs : w * y = 0) with h | h
    · rcases (show y = (n : ℤ) + 1 ∨ y = -((n : ℤ) + 1) by omega) with e | e <;> simp [shell, hx, h, e]
    · rcases (show w = (n : ℤ) + 1 ∨ w = -((n : ℤ) + 1) by omega) with e | e <;> simp [shell, hx, h, e]
  by_cases hy : y = 0
  · rcases mul_eq_zero.mp (by simpa [Sol, hy] using hs : w * x = 0) with h | h
    · rcases (show x = (n : ℤ) + 1 ∨ x = -((n : ℤ) + 1) by omega) with e | e <;> simp [shell, hy, h, e]
    · rcases (show w = (n : ℤ) + 1 ∨ w = -((n : ℤ) + 1) by omega) with e | e <;> simp [shell, hy, h, e]
  by_cases hw1 : w = 1
  · have : x + y = 0 := by unfold Sol at hs; rw [hw1] at hs; linarith
    rcases (show x = (n : ℤ) + 1 ∨ x = -((n : ℤ) + 1) by omega) with e | e <;>
      simp [shell, hw1, show y = -x by omega, e]
  by_cases hx1 : x = 1
  · have : w + y = 0 := by unfold Sol at hs; rw [hx1] at hs; linarith
    rcases (show w = (n : ℤ) + 1 ∨ w = -((n : ℤ) + 1) by omega) with e | e <;>
      simp [shell, hx1, show y = -w by omega, e]
  by_cases hy1 : y = 1
  · have : w + x = 0 := by unfold Sol at hs; rw [hy1] at hs; linarith
    rcases (show w = (n : ℤ) + 1 ∨ w = -((n : ℤ) + 1) by omega) with e | e <;>
      simp [shell, hy1, show x = -w by omega, e]
  have := small hs ⟨hw, hw1⟩ ⟨hx, hx1⟩ ⟨hy, hy1⟩; omega

private lemma inner_shell (n : ℕ) (hn : 6 ≤ n) {t : Triple}
    (h : t ∈ shell ((n : ℤ) + 1)) : t ∈ solutions (n + 1) ∧ t ∉ solutions n := by
  simp only [shell, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_sol, Nat.cast_add, Nat.cast_one] <;>
    exact ⟨⟨by omega, by unfold Sol; ring⟩, fun h => by omega⟩

private lemma card_six : (solutions 6).card = 80 := by
  have e : solutions 6 = ((Finset.Icc (-6 : ℤ) 6) ×ˢ
      ((Finset.Icc (-6 : ℤ) 6) ×ˢ (Finset.Icc (-6 : ℤ) 6))).filter
        (fun t => t.1 * t.2.1 + t.1 * t.2.2 + t.2.1 * t.2.2 = t.1 * t.2.1 * t.2.2) := by
    ext ⟨w, x, y⟩; simp [mem_sol, Finset.mem_product, Sol]
  rw [e]; decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a211482.main := by
  intro n hn
  have h6 : 6 ≤ n := by omega
  clear hn
  induction n, h6 using Nat.le_induction with
  | base => exact card_six
  | succ n hn ih =>
    have hd : Disjoint (solutions n) (shell ((n : ℤ) + 1)) :=
      Finset.disjoint_left.mpr fun _ hs ht => (inner_shell n hn ht).2 hs
    have he : solutions (n + 1) = solutions n ∪ shell ((n : ℤ) + 1) := by
      ext ⟨w, x, y⟩; rw [Finset.mem_union]; constructor
      · intro h; by_cases e : (w, x, y) ∈ solutions n
        · exact Or.inl e
        · exact Or.inr (outer n hn h e)
      · rintro (h | h)
        · rw [mem_sol] at h ⊢; exact ⟨by push_cast; omega, h.2⟩
        · exact (inner_shell n hn h).1
    have hc : (shell ((n : ℤ) + 1)).card = 12 := by
      unfold shell
      repeat' rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
      simp
    rw [he, Finset.card_union_of_disjoint hd, hc, ih]; omega
