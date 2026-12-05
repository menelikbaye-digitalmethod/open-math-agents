import OMAStatements.S_mo_229225
import Mathlib

-- Problem mo-229225 (question 3): n = 5 works, [[5, 5, 5], [5, 0, 0]] is a losing position.
-- Upstream: statements/mo-229225.lean (declaration OMA.S_mo_229225.main)
-- Credit: @marcusbuffett (the asker reported n = 5 in a self-answer on MathOverflow, found by
-- computer search)
--
-- Proof: every board reachable from [[5, 5, 5], [5, 0, 0]] has heights at most 5 and is
-- monotone. On the 1176 monotone boards with heights at most 5 we list the 81 losing ones
-- (encoded in base 6) and check by kernel computation that no move leads from a listed board
-- to a listed board, and that every unlisted board has a move to a listed board. Induction on
-- the number of cells then shows that the listed boards are exactly the Lose boards.

open OMA.S_mo_229225

namespace OMA.P_mo_229225

abbrev T := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def BT (t : T) : Board := ![![t.1, t.2.1, t.2.2.1], ![t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2]]

def code (t : T) : ℕ :=
  t.1 + 6 * t.2.1 + 36 * t.2.2.1 + 216 * t.2.2.2.1 + 1296 * t.2.2.2.2.1 + 7776 * t.2.2.2.2.2

def S : List ℕ := [0, 1, 8, 15, 22, 29, 45, 50, 88, 95, 143, 218, 223, 262, 267, 275, 305, 309, 435, 476, 484, 497, 526, 539, 563, 568, 652, 701, 705, 735, 749, 827, 869, 964, 994, 1217, 1295, 1521, 1528, 1535, 1555, 1738, 1742, 1955, 3041, 3261, 4780, 6299, 9335, 9345, 9375, 9382, 9424, 9557, 9562, 9604, 9641, 9683, 9771, 9779, 9809, 9813, 9982, 10217, 10283, 10859, 10864, 10886, 11081, 11501, 12383, 18677, 18706, 18791, 18899, 18923, 19397, 20217, 20627, 28001, 31067]

def inS (t : T) : Bool := S.contains (code t)

def cut (i : Fin 2) (j : Fin 3) (k : ℕ) (i' : Fin 2) (j' : Fin 3) (x : ℕ) : ℕ :=
  if i ≤ i' ∧ j ≤ j' then min x k else x

def mv (t : T) (i : Fin 2) (j : Fin 3) (k : ℕ) : T :=
  (cut i j k 0 0 t.1, cut i j k 0 1 t.2.1, cut i j k 0 2 t.2.2.1, cut i j k 1 0 t.2.2.2.1,
    cut i j k 1 1 t.2.2.2.2.1, cut i j k 1 2 t.2.2.2.2.2)

def valid (t : T) : Prop :=
  t.2.1 ≤ t.1 ∧ t.2.2.1 ≤ t.2.1 ∧ t.2.2.2.1 ≤ t.1 ∧ t.2.2.2.2.1 ≤ t.2.1 ∧
    t.2.2.2.2.1 ≤ t.2.2.2.1 ∧ t.2.2.2.2.2 ≤ t.2.2.1 ∧ t.2.2.2.2.2 ≤ t.2.2.2.2.1

def sum (t : T) : ℕ := t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2

def cells : List (Fin 2 × Fin 3) := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]

def body (t : T) : Bool :=
  if inS t then
    cells.all fun c => (List.range (BT t c.1 c.2)).all fun k =>
      (decide ((c.1, c.2, k) = ((0 : Fin 2), (0 : Fin 3), 0))) || !inS (mv t c.1 c.2 k)
  else
    cells.any fun c => (List.range (BT t c.1 c.2)).any fun k =>
      (!decide ((c.1, c.2, k) = ((0 : Fin 2), (0 : Fin 3), 0))) && inS (mv t c.1 c.2 k)

def checkAll : Bool :=
  (List.range 6).all fun a => (List.range (a + 1)).all fun b => (List.range (b + 1)).all fun c =>
    (List.range (a + 1)).all fun d => (List.range (min b d + 1)).all fun e =>
      (List.range (min c e + 1)).all fun f => body (a, b, c, d, e, f)

theorem checkAll_eq : checkAll = true := by decide +kernel

theorem mem_cells (i : Fin 2) (j : Fin 3) : (i, j) ∈ cells := by
  fin_cases i <;> fin_cases j <;> simp [cells]

theorem body_spec (t : T) (h : body t = true) :
    (inS t = true → ∀ (i : Fin 2) (j : Fin 3), ∀ k < BT t i j,
      (i, j, k) ≠ (0, 0, 0) → inS (mv t i j k) = false) ∧
    (inS t = false → ∃ (i : Fin 2) (j : Fin 3), ∃ k < BT t i j,
      (i, j, k) ≠ (0, 0, 0) ∧ inS (mv t i j k) = true) := by
  unfold body at h
  constructor
  · intro hin i j k hk hne
    rw [hin, if_pos rfl, List.all_eq_true] at h
    have h2 := h (i, j) (mem_cells i j)
    rw [List.all_eq_true] at h2
    have h3 := h2 k (List.mem_range.2 hk)
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h3
    exact h3.resolve_left hne
  · intro hin
    rw [hin, if_neg (by simp), List.any_eq_true] at h
    obtain ⟨⟨i, j⟩, -, h2⟩ := h
    rw [List.any_eq_true] at h2
    obtain ⟨k, hk, h3⟩ := h2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h3
    exact ⟨i, j, k, List.mem_range.1 hk, h3.1, h3.2⟩

theorem cert (a b c d e f : ℕ) (ha : a ≤ 5) (hb : b ≤ a) (hc : c ≤ b) (hd : d ≤ a) (he : e ≤ b)
    (he' : e ≤ d) (hf : f ≤ c) (hf' : f ≤ e) :
    (inS (a, b, c, d, e, f) = true → ∀ (i : Fin 2) (j : Fin 3), ∀ k < BT (a, b, c, d, e, f) i j,
      (i, j, k) ≠ (0, 0, 0) → inS (mv (a, b, c, d, e, f) i j k) = false) ∧
    (inS (a, b, c, d, e, f) = false → ∃ (i : Fin 2) (j : Fin 3), ∃ k < BT (a, b, c, d, e, f) i j,
      (i, j, k) ≠ (0, 0, 0) ∧ inS (mv (a, b, c, d, e, f) i j k) = true) := by
  apply body_spec
  have h := checkAll_eq
  simp only [checkAll, List.all_eq_true, List.mem_range] at h
  exact h a (by omega) b (by omega) c (by omega) d (by omega) e (by omega) f (by omega)

theorem move_BT (t : T) (i : Fin 2) (j : Fin 3) (k : ℕ) :
    move (BT t) i j k = BT (mv t i j k) := by
  funext i' j'
  fin_cases i' <;> fin_cases j' <;> rfl

theorem mv_valid (t : T) (i : Fin 2) (j : Fin 3) (k : ℕ) (h : valid t) : valid (mv t i j k) := by
  obtain ⟨a, b, c, d, e, f⟩ := t
  simp only [valid] at h ⊢
  fin_cases i <;> fin_cases j <;> simp [mv, cut] <;> omega

theorem mv_le (t : T) (i : Fin 2) (j : Fin 3) (k : ℕ) : (mv t i j k).1 ≤ t.1 := by
  simp only [mv, cut]; split_ifs <;> omega

theorem mv_sum (t : T) (i : Fin 2) (j : Fin 3) (k : ℕ) (hk : k < BT t i j) :
    sum (mv t i j k) < sum t := by
  obtain ⟨a, b, c, d, e, f⟩ := t
  fin_cases i <;> fin_cases j <;> simp [mv, cut, sum, BT] at hk ⊢ <;> omega

theorem key : ∀ s : ℕ, ∀ t : T, sum t = s → valid t → t.1 ≤ 5 →
    (inS t = true → Lose (BT t)) ∧ (inS t = false → Win (BT t)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro t hs hv h5
    obtain ⟨a, b, c, d, e, f⟩ := t
    have hv' := hv
    simp only [valid] at hv'
    obtain ⟨h1, h2, h3, h4, h5', h6, h7⟩ := hv'
    have C := cert a b c d e f h5 h1 h2 h3 h4 h5' h6 h7
    have IH : ∀ (i : Fin 2) (j : Fin 3) (k : ℕ), k < BT (a, b, c, d, e, f) i j →
        (inS (mv (a, b, c, d, e, f) i j k) = true → Lose (BT (mv (a, b, c, d, e, f) i j k))) ∧
        (inS (mv (a, b, c, d, e, f) i j k) = false → Win (BT (mv (a, b, c, d, e, f) i j k))) :=
      fun i j k hk => ih _ (hs ▸ mv_sum _ i j k hk) _ rfl (mv_valid _ i j k hv)
        (le_trans (mv_le _ i j k) h5)
    constructor
    · intro hin
      refine Lose.intro (fun i j k hk hne => ?_)
      rw [move_BT]
      exact (IH i j k hk).2 (C.1 hin i j k hk hne)
    · intro hin
      obtain ⟨i, j, k, hk, hne, hS⟩ := C.2 hin
      refine Win.intro i j k hk hne ?_
      rw [move_BT]
      exact (IH i j k hk).1 hS

end OMA.P_mo_229225

open OMA.P_mo_229225 in
theorem OMA.solution : type_of% @OMA.S_mo_229225.main := by
  refine ⟨5, by norm_num, ?_⟩
  have h : lshape 5 5 5 5 = BT (5, 5, 5, 5, 0, 0) := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  exact (key _ (5, 5, 5, 5, 0, 0) rfl (by simp [valid]) (by norm_num)).1 (by decide)
