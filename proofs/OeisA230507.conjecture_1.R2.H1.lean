import OMAReductions.R_OeisA230507_conjecture_1_R2
import Mathlib

/-! Finite half: for each `3 ≤ n ≤ 200` a witness `x ≤ y ≤ z = n - x - y` with `2m+1` and `2m^3+1`
prime for `m = x, y, z` is listed; a trial-division test proved equal to `Nat.Prime` checks the
table by `decide +kernel`, and one positive summand makes `a n` positive. -/

namespace A230507R2H1

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩


def good (m : ℕ) : Bool := ptest (2 * m + 1) && ptest (2 * m ^ 3 + 1)

def chk (n x y : ℕ) : Bool :=
  decide (1 ≤ x) && decide (x ≤ n / 3) && decide (x ≤ y) && decide (y ≤ (n - x) / 2) &&
    good x && good y && good (n - x - y)

def Wx : List (ℕ × ℕ) := [(1, 1), (1, 1), (1, 2), (2, 2), (1, 1), (1, 1), (1, 2), (2, 2), (1, 1), (1, 2), (1, 1), (1, 2), (1, 5), (1, 6), (1, 5), (1, 6), (1, 9), (2, 9), (1, 9), (1, 1), (1, 1), (1, 2), (2, 2), (1, 5), (1, 5), (1, 1), (1, 2), (1, 9), (1, 1), (1, 1), (1, 2), (2, 2), (1, 5), (1, 5), (1, 1), (1, 2), (1, 9), (1, 9), (1, 5), (1, 6), (1, 21), (2, 21), (1, 9), (1, 1), (1, 2), (1, 21), (2, 21), (1, 5), (1, 6), (1, 21), (1, 26), (1, 9), (2, 9), (1, 11), (1, 21), (2, 21), (1, 29), (1, 29), (1, 30), (1, 26), (2, 26), (5, 29), (1, 20), (1, 21), (2, 21), (9, 29), (5, 20), (5, 21), (1, 26), (2, 26), (9, 20), (1, 29), (1, 30), (2, 30), (21, 21), (5, 29), (5, 30), (1, 35), (2, 35), (9, 29), (9, 30), (5, 35), (6, 35), (21, 21), (26, 26), (1, 1), (1, 2), (2, 2), (21, 26), (1, 5), (1, 6), (2, 6), (21, 30), (1, 9), (1, 1), (1, 1), (1, 2), (2, 2), (1, 1), (1, 2), (1, 6), (2, 6), (1, 5), (1, 6), (1, 11), (1, 11), (1, 9), (2, 9), (1, 11), (2, 11), (1, 1), (1, 2), (2, 2), (1, 20), (1, 5), (1, 6), (2, 6), (1, 20), (1, 9), (1, 1), (1, 2), (2, 2), (1, 29), (1, 5), (1, 6), (2, 6), (1, 29), (1, 9), (1, 35), (1, 11), (1, 21), (2, 21), (1, 35), (1, 1), (1, 2), (1, 26), (2, 26), (1, 5), (1, 6), (1, 1), (1, 2), (1, 9), (2, 9), (1, 5), (1, 6), (2, 6), (6, 9), (1, 9), (1, 30), (1, 11), (2, 11), (5, 9), (1, 20), (1, 21), (2, 21), (9, 9), (5, 20), (5, 21), (1, 20), (1, 21), (2, 21), (1, 29), (1, 30), (2, 30), (1, 1), (1, 2), (2, 2), (1, 29), (1, 5), (1, 6), (1, 86), (2, 86), (1, 9), (1, 35), (1, 11), (2, 11), (1, 44), (2, 44), (5, 11), (1, 86), (1, 86), (2, 86), (1, 44), (1, 20), (1, 21), (1, 1), (1, 2), (2, 2), (1, 95), (1, 5), (1, 1), (1, 2), (1, 29), (1, 9), (1, 5), (1, 6), (1, 99), (2, 99)]

set_option maxHeartbeats 0 in
theorem hall : (List.range 198).all
    (fun i => chk (i + 3) (Wx.getD i (0, 0)).1 (Wx.getD i (0, 0)).2) = true := by
  decide +kernel

theorem pos_of (n x y : ℕ) (hx1 : 1 ≤ x) (hx : x ≤ n / 3) (hxy : x ≤ y) (hy : y ≤ (n - x) / 2)
    (h : (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * y ^ 3 + 1).Prime ∧
      (2 * (n - x - y) + 1).Prime ∧ (2 * (n - x - y) ^ 3 + 1).Prime) : 0 < OeisA230507.a n := by
  unfold OeisA230507.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, Finset.mem_Icc.mpr ⟨hx1, hx⟩, ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y, Finset.mem_Icc.mpr ⟨hxy, hy⟩, ?_⟩
  dsimp only
  rw [if_pos h]
  exact Nat.one_pos

end A230507R2H1

open A230507R2H1 in
theorem OMA.solution : OMA.R_OeisA230507_conjecture_1_R2.H1 := by
  intro n hn2 hn
  have h := List.all_eq_true.mp hall (n - 3) (List.mem_range.mpr (by omega))
  rw [show n - 3 + 3 = n by omega] at h
  generalize (Wx.getD (n - 3) (0, 0)).1 = x at h
  generalize (Wx.getD (n - 3) (0, 0)).2 = y at h
  simp only [chk, good, Bool.and_eq_true, decide_eq_true_eq, ptest_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨g1, g2⟩⟩, ⟨g3, g4⟩⟩, ⟨g5, g6⟩⟩ := h
  exact pos_of n x y h1 h2 h3 h4 ⟨g1, g2, g3, g4, g5, g6⟩
