import OMAStatements.S_mo_455347
import Mathlib

namespace OMA

open OMA.S_mo_455347

theorem pw_crosscut_iff {n : ℕ} (b : Board n) (i j : ℕ) : Crosscut b i j ↔
    (cell b i j = some Stone.black ∧ cell b (i+1) (j+1) = some Stone.black ∧
      cell b i (j+1) = some Stone.white ∧ cell b (i+1) j = some Stone.white) ∨
    (cell b i j = some Stone.white ∧ cell b (i+1) (j+1) = some Stone.white ∧
      cell b i (j+1) = some Stone.black ∧ cell b (i+1) j = some Stone.black) := by
  constructor
  · rintro ⟨s, h⟩
    cases s
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨Stone.black, h⟩
    · exact ⟨Stone.white, h⟩

instance pwDecCrosscut {n : ℕ} (b : Board n) (i j : ℕ) : Decidable (Crosscut b i j) :=
  decidable_of_iff _ (pw_crosscut_iff b i j).symm

instance pwDecInArea (i j r c : ℕ) : Decidable (InArea i j r c) :=
  inferInstanceAs (Decidable ((r = i ∨ r = i + 1) ∧ (c = j ∨ c = j + 1)))

theorem pw_inCrosscut_iff {n : ℕ} (b : Board n) (r c : ℕ) : InCrosscut b r c ↔
    ∃ i < r + 1, ∃ j < c + 1, InArea i j r c ∧ Crosscut b i j := by
  constructor
  · rintro ⟨i, j, ha, hc⟩
    have h1 := ha.1
    have h2 := ha.2
    exact ⟨i, by omega, j, by omega, ha, hc⟩
  · rintro ⟨i, -, j, -, ha, hc⟩
    exact ⟨i, j, ha, hc⟩

instance pwDecInCrosscut {n : ℕ} (b : Board n) (r c : ℕ) : Decidable (InCrosscut b r c) :=
  decidable_of_iff _ (pw_inCrosscut_iff b r c).symm

theorem pw_share_iff {n : ℕ} (b : Board n) (r c r' c' : ℕ) : ShareCrosscut b r c r' c' ↔
    ∃ i < r + 1, ∃ j < c + 1, InArea i j r c ∧ InArea i j r' c' ∧ Crosscut b i j := by
  constructor
  · rintro ⟨i, j, ha, hb, hc⟩
    have h1 := ha.1
    have h2 := ha.2
    exact ⟨i, by omega, j, by omega, ha, hb, hc⟩
  · rintro ⟨i, -, j, -, ha, hb, hc⟩
    exact ⟨i, j, ha, hb, hc⟩

instance pwDecShare {n : ℕ} (b : Board n) (r c r' c' : ℕ) :
    Decidable (ShareCrosscut b r c r' c') :=
  decidable_of_iff _ (pw_share_iff b r c r' c').symm

instance pwDecAdjacent (r c r' c' : ℕ) : Decidable (Adjacent r c r' c') :=
  inferInstanceAs (Decidable ((r = r' ∧ (c + 1 = c' ∨ c' + 1 = c)) ∨
    (c = c' ∧ (r + 1 = r' ∨ r' + 1 = r))))

instance pwDecCaptured {n : ℕ} (b : Board n) (s : Stone) (r c : ℕ) (i j : Fin n) :
    Decidable (Captured b s r c i j) :=
  inferInstanceAs (Decidable (b i j = some s ∧ ¬ (i.val = r ∧ j.val = c) ∧
    ShareCrosscut b i.val j.val r c))

instance pwDecLegal {n : ℕ} (late : Bool) (P : Pos n) :
    (m : Move) → (b' : Board n) → Decidable (Legal late P m b')
  | .place r c, b' => inferInstanceAs (Decidable (r < n ∧ c < n ∧ cell P.board r c = none ∧
      (∀ i j, b' i j = setCell P.board r c (some P.toMove) i j) ∧ ¬ InCrosscut b' r c))
  | .push r c r' c', b' => inferInstanceAs (Decidable (r < n ∧ c < n ∧ r' < n ∧ c' < n ∧
      Adjacent r c r' c' ∧
      cell P.board r c = some P.toMove.other ∧ cell P.board r' c' = none ∧
      (∀ i j, (Captured (pushed P r c r' c') P.toMove.other r' c' i j → b' i j = none) ∧
        (¬ Captured (pushed P r c r' c') P.toMove.other r' c' i j →
          b' i j = pushed P r c r' c' i j)) ∧
      ¬ InCrosscut (if late then b' else pushed P r c r' c') r c))

instance pwDecEdge1 : (s : Stone) → (r c : ℕ) → Decidable (Edge1 s r c)
  | .black, r, _ => inferInstanceAs (Decidable (r = 0))
  | .white, _, c => inferInstanceAs (Decidable (c = 0))

instance pwDecEdge2 (n : ℕ) : (s : Stone) → (r c : ℕ) → Decidable (Edge2 n s r c)
  | .black, r, _ => inferInstanceAs (Decidable (r + 1 = n))
  | .white, _, c => inferInstanceAs (Decidable (c + 1 = n))

theorem pw_cell_lt {n : ℕ} {b : Board n} {r c : ℕ} {s : Stone} (h : cell b r c = some s) :
    r < n ∧ c < n := by
  unfold cell at h
  split_ifs at h with h1
  exact h1

def pwC1 {n : ℕ} (b : Board n) (s : Stone) (T : List (ℕ × ℕ)) (r c : ℕ) : Prop :=
  cell b r c = some s → Edge1 s r c → (r, c) ∈ T

def pwC2 {n : ℕ} (b : Board n) (s : Stone) (T : List (ℕ × ℕ)) (r c r' c' : ℕ) : Prop :=
  (r, c) ∈ T → cell b r c = some s → cell b r' c' = some s → Adjacent r c r' c' → (r', c') ∈ T

def pwC3 {n : ℕ} (b : Board n) (s : Stone) (T : List (ℕ × ℕ)) (r c : ℕ) : Prop :=
  (r, c) ∈ T → cell b r c = some s → ¬ Edge2 n s r c

instance pwDecC1 {n : ℕ} (b : Board n) (s : Stone) (T : List (ℕ × ℕ)) (r c : ℕ) :
    Decidable (pwC1 b s T r c) :=
  inferInstanceAs (Decidable (cell b r c = some s → Edge1 s r c → (r, c) ∈ T))

instance pwDecC2 {n : ℕ} (b : Board n) (s : Stone) (T : List (ℕ × ℕ)) (r c r' c' : ℕ) :
    Decidable (pwC2 b s T r c r' c') :=
  inferInstanceAs (Decidable ((r, c) ∈ T → cell b r c = some s → cell b r' c' = some s →
    Adjacent r c r' c' → (r', c') ∈ T))

instance pwDecC3 {n : ℕ} (b : Board n) (s : Stone) (T : List (ℕ × ℕ)) (r c : ℕ) :
    Decidable (pwC3 b s T r c) :=
  inferInstanceAs (Decidable ((r, c) ∈ T → cell b r c = some s → ¬ Edge2 n s r c))

def NoWinCert {n : ℕ} (b : Board n) (s : Stone) (T : List (ℕ × ℕ)) : Prop :=
  (∀ r < n, ∀ c < n, pwC1 b s T r c) ∧
  (∀ r < n, ∀ c < n, ∀ r' < n, ∀ c' < n, pwC2 b s T r c r' c') ∧
  (∀ r < n, ∀ c < n, pwC3 b s T r c)

instance pwDecCert {n : ℕ} (b : Board n) (s : Stone) (T : List (ℕ × ℕ)) :
    Decidable (NoWinCert b s T) :=
  inferInstanceAs (Decidable ((∀ r < n, ∀ c < n, pwC1 b s T r c) ∧
    (∀ r < n, ∀ c < n, ∀ r' < n, ∀ c' < n, pwC2 b s T r c r' c') ∧
    (∀ r < n, ∀ c < n, pwC3 b s T r c)))

theorem pw_not_wins {n : ℕ} {b : Board n} {s : Stone} {T : List (ℕ × ℕ)}
    (h : NoWinCert b s T) : ¬ Wins b s := by
  obtain ⟨h1, h2, h3⟩ := h
  rintro ⟨x, y, hx, he1, hy, he2, hxy⟩
  have key : ∀ z, Relation.ReflTransGen (Link b s) x z → z ∈ T := by
    intro z hz
    induction hz with
    | refl => exact h1 _ (pw_cell_lt hx).1 _ (pw_cell_lt hx).2 hx he1
    | tail _ hl ih =>
      obtain ⟨ha, hb, hadj⟩ := hl
      exact h2 _ (pw_cell_lt ha).1 _ (pw_cell_lt ha).2 _ (pw_cell_lt hb).1 _
        (pw_cell_lt hb).2 ih ha hb hadj
  exact h3 _ (pw_cell_lt hy).1 _ (pw_cell_lt hy).2 (key y hxy) hy he2

theorem pw_step {late : Bool} {n : ℕ} (P Q : Pos n) (m : Move) (Tb Tw : List (ℕ × ℕ))
    (hq : Q.toMove = P.toMove.other)
    (h : NoWinCert P.board Stone.black Tb ∧ NoWinCert P.board Stone.white Tw ∧
      Legal late P m Q.board) :
    Step late P Q := by
  obtain ⟨b, t⟩ := Q
  simp only at hq
  subst hq
  exact Step.move P m b (fun hg => hg.elim (pw_not_wins h.1) (pw_not_wins h.2.1)) h.2.2

def pwStone : ℕ → Option Stone
  | 1 => some Stone.black
  | 2 => some Stone.white
  | _ => none

def mkBoard (n : ℕ) (rows : List (List ℕ)) : Board n :=
  fun i j => pwStone ((rows.getD i.val []).getD j.val 0)

def mkPos (n : ℕ) (rows : List (List ℕ)) (t : Stone) : Pos n := ⟨mkBoard n rows, t⟩

def pwTL : ℕ → Pos 3
  | 0 => start 3
  | 1 => mkPos 3 [[1, 0, 0], [0, 0, 0], [0, 0, 0]] Stone.white
  | 2 => mkPos 3 [[1, 0, 2], [0, 0, 0], [0, 0, 0]] Stone.black
  | 3 => mkPos 3 [[1, 0, 2], [0, 1, 0], [0, 0, 0]] Stone.white
  | 4 => mkPos 3 [[1, 0, 2], [0, 1, 0], [0, 2, 0]] Stone.black
  | 5 => mkPos 3 [[1, 0, 2], [0, 1, 1], [0, 2, 0]] Stone.white
  | 6 => mkPos 3 [[1, 0, 2], [0, 1, 1], [0, 2, 2]] Stone.black
  | 7 => mkPos 3 [[1, 0, 2], [0, 1, 1], [1, 2, 2]] Stone.white
  | 8 => mkPos 3 [[1, 1, 2], [0, 2, 0], [1, 2, 2]] Stone.black
  | 9 => mkPos 3 [[1, 1, 2], [2, 1, 0], [1, 0, 2]] Stone.white
  | _ => mkPos 3 [[1, 0, 2], [2, 2, 1], [1, 0, 2]] Stone.black

theorem pwT_steps : ∀ k < 11, Step true (pwTL k) (pwTL (if k = 10 then 7 else k + 1)) := by
  intro k hk
  interval_cases k
  · exact pw_step _ _ (Move.place 0 0) [] [] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.place 0 2) [(0, 0)] [] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.place 1 1) [(0, 0)] [] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.place 2 1) [(0, 0)] [] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.place 1 2) [(0, 0)] [] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.place 2 2) [(0, 0)] [] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.place 2 0) [(0, 0)] [] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 1 1 0 1) [(0, 0)] [] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 1 1 1 0) [(0, 0), (0, 1)] [] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 1 1 1 2) [(0, 0), (0, 1), (1, 1)] [(1, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 1 1 2 1) [(0, 0)] [(1, 0), (1, 1)] rfl (by decide +kernel)

def pwTg (k : ℕ) : ℕ := if k < 11 then k else 7 + (k - 7) % 4

theorem pwT_reading : ∃ n : ℕ, 0 < n ∧ ∃ f : ℕ → Pos n, f 0 = start n ∧
    (∀ k, Step true (f k) (f (k + 1))) ∧
    ∃ p N : ℕ, 0 < p ∧ ∀ k, N ≤ k → f (k + p) = f k := by
  refine ⟨3, by norm_num, fun k => pwTL (pwTg k), rfl, ?_, 4, 7, by norm_num, ?_⟩
  · intro k
    have h1 : pwTg k < 11 := by unfold pwTg; split_ifs <;> omega
    have h2 : pwTg (k + 1) = (if pwTg k = 10 then 7 else pwTg k + 1) := by
      unfold pwTg; split_ifs <;> omega
    simp only
    rw [h2]
    exact pwT_steps _ h1
  · intro k hk
    have : pwTg (k + 4) = pwTg k := by unfold pwTg; split_ifs <;> omega
    simp only [this]

def pwFL : ℕ → Pos 5
  | 0 => start 5
  | 1 => mkPos 5 [[1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] Stone.white
  | 2 => mkPos 5 [[2, 0, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] Stone.black
  | 3 => mkPos 5 [[1, 2, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] Stone.white
  | 4 => mkPos 5 [[1, 2, 0, 0, 0], [2, 0, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] Stone.black
  | 5 => mkPos 5 [[1, 1, 0, 0, 0], [2, 2, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] Stone.white
  | 6 => mkPos 5 [[1, 2, 1, 0, 0], [2, 2, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] Stone.black
  | 7 => mkPos 5 [[1, 2, 1, 1, 0], [2, 2, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] Stone.white
  | 8 => mkPos 5 [[1, 2, 2, 1, 0], [2, 2, 1, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] Stone.black
  | 9 => mkPos 5 [[1, 2, 2, 1, 1], [2, 2, 1, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] Stone.white
  | 10 => mkPos 5 [[1, 2, 2, 2, 1], [2, 2, 1, 1, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] Stone.black
  | 11 => mkPos 5 [[1, 2, 2, 2, 1], [2, 2, 1, 1, 1], [1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] Stone.white
  | 12 => mkPos 5 [[1, 2, 2, 2, 1], [2, 2, 2, 1, 1], [1, 0, 1, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] Stone.black
  | 13 => mkPos 5 [[1, 2, 2, 2, 1], [2, 2, 2, 1, 1], [1, 1, 1, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] Stone.white
  | 14 => mkPos 5 [[1, 2, 2, 2, 1], [2, 2, 2, 1, 1], [2, 1, 1, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 0]] Stone.black
  | 15 => mkPos 5 [[1, 2, 2, 2, 1], [2, 2, 2, 1, 1], [2, 1, 1, 0, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0]] Stone.white
  | 16 => mkPos 5 [[1, 2, 2, 2, 1], [2, 2, 2, 1, 1], [2, 1, 1, 0, 2], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0]] Stone.black
  | 17 => mkPos 5 [[1, 2, 2, 2, 1], [2, 2, 0, 1, 1], [2, 1, 1, 2, 1], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0]] Stone.white
  | 18 => mkPos 5 [[1, 2, 2, 2, 1], [2, 2, 0, 1, 1], [2, 1, 1, 2, 1], [1, 0, 2, 0, 0], [0, 1, 0, 0, 0]] Stone.black
  | 19 => mkPos 5 [[1, 2, 2, 2, 1], [2, 2, 1, 1, 1], [2, 1, 1, 2, 1], [1, 0, 2, 0, 0], [0, 1, 0, 0, 0]] Stone.white
  | 20 => mkPos 5 [[1, 2, 2, 2, 1], [2, 2, 1, 1, 1], [2, 1, 1, 2, 1], [1, 0, 2, 0, 2], [0, 1, 0, 0, 0]] Stone.black
  | 21 => mkPos 5 [[1, 2, 2, 2, 1], [2, 2, 1, 1, 1], [2, 1, 1, 2, 1], [1, 0, 2, 0, 2], [0, 1, 0, 1, 0]] Stone.white
  | 22 => mkPos 5 [[1, 2, 2, 2, 1], [2, 2, 1, 1, 1], [2, 1, 0, 2, 0], [1, 0, 2, 1, 2], [0, 1, 0, 2, 0]] Stone.black
  | 23 => mkPos 5 [[1, 2, 2, 2, 1], [2, 2, 1, 1, 1], [2, 1, 0, 2, 0], [1, 0, 2, 1, 1], [0, 1, 0, 2, 2]] Stone.white
  | 24 => mkPos 5 [[1, 2, 2, 2, 1], [2, 2, 1, 1, 1], [2, 1, 0, 2, 0], [1, 0, 2, 0, 1], [0, 2, 1, 2, 2]] Stone.black
  | 25 => mkPos 5 [[1, 2, 2, 2, 1], [2, 0, 1, 1, 1], [2, 1, 2, 2, 0], [1, 0, 1, 0, 1], [0, 2, 1, 2, 2]] Stone.white
  | 26 => mkPos 5 [[0, 2, 2, 2, 1], [2, 1, 2, 1, 1], [2, 1, 2, 2, 0], [1, 0, 1, 0, 1], [0, 2, 1, 2, 2]] Stone.black
  | 27 => mkPos 5 [[0, 2, 2, 2, 1], [2, 1, 2, 1, 1], [0, 1, 0, 2, 0], [1, 2, 1, 0, 1], [0, 1, 1, 2, 2]] Stone.white
  | 28 => mkPos 5 [[0, 2, 2, 2, 1], [2, 1, 2, 0, 1], [0, 1, 1, 2, 0], [1, 2, 2, 0, 1], [0, 1, 1, 2, 2]] Stone.black
  | 29 => mkPos 5 [[0, 2, 2, 2, 1], [1, 1, 2, 0, 1], [2, 1, 1, 2, 0], [1, 0, 2, 0, 1], [0, 1, 1, 2, 2]] Stone.white
  | 30 => mkPos 5 [[0, 2, 2, 2, 1], [1, 1, 2, 0, 1], [2, 1, 0, 2, 0], [1, 0, 2, 1, 2], [0, 1, 0, 2, 2]] Stone.black
  | 31 => mkPos 5 [[0, 2, 2, 2, 1], [1, 1, 2, 0, 1], [2, 1, 0, 1, 2], [1, 0, 2, 1, 2], [0, 1, 0, 2, 2]] Stone.white
  | 32 => mkPos 5 [[0, 2, 2, 2, 1], [1, 1, 2, 0, 1], [2, 1, 0, 1, 2], [2, 0, 2, 1, 2], [1, 1, 0, 2, 2]] Stone.black
  | 33 => mkPos 5 [[0, 2, 2, 1, 1], [1, 1, 2, 2, 1], [2, 1, 0, 1, 0], [2, 0, 2, 1, 2], [1, 1, 0, 2, 2]] Stone.white
  | 34 => mkPos 5 [[0, 2, 2, 1, 1], [1, 1, 2, 2, 1], [2, 1, 0, 1, 0], [2, 0, 2, 0, 2], [1, 2, 1, 2, 2]] Stone.black
  | 35 => mkPos 5 [[0, 2, 2, 1, 1], [1, 1, 2, 0, 1], [2, 1, 0, 1, 2], [2, 0, 2, 0, 1], [1, 2, 1, 2, 2]] Stone.white
  | 36 => mkPos 5 [[0, 2, 2, 1, 1], [1, 1, 2, 0, 1], [2, 2, 0, 1, 2], [2, 1, 2, 0, 1], [0, 2, 0, 2, 2]] Stone.black
  | 37 => mkPos 5 [[0, 2, 2, 1, 1], [1, 1, 2, 0, 1], [2, 2, 0, 1, 2], [2, 1, 2, 0, 1], [2, 1, 0, 2, 2]] Stone.white
  | 38 => mkPos 5 [[0, 2, 2, 1, 1], [1, 0, 2, 0, 1], [2, 2, 1, 2, 2], [2, 0, 2, 0, 1], [2, 1, 0, 2, 2]] Stone.black
  | 39 => mkPos 5 [[0, 2, 2, 1, 1], [1, 0, 2, 0, 1], [2, 2, 1, 2, 2], [2, 0, 1, 0, 1], [2, 1, 2, 2, 2]] Stone.white
  | 40 => mkPos 5 [[0, 2, 2, 1, 1], [1, 0, 2, 1, 2], [2, 2, 0, 2, 2], [2, 0, 1, 0, 1], [2, 1, 2, 2, 2]] Stone.black
  | 41 => mkPos 5 [[0, 2, 2, 1, 1], [1, 0, 2, 1, 2], [2, 1, 0, 2, 2], [2, 2, 1, 0, 1], [2, 1, 0, 2, 2]] Stone.white
  | 42 => mkPos 5 [[2, 2, 2, 1, 1], [1, 0, 2, 1, 2], [2, 1, 0, 2, 2], [2, 2, 1, 0, 1], [2, 1, 0, 2, 2]] Stone.black
  | 43 => mkPos 5 [[2, 2, 2, 1, 1], [1, 0, 2, 1, 2], [2, 1, 0, 2, 2], [2, 0, 1, 0, 1], [2, 1, 2, 1, 2]] Stone.white
  | 44 => mkPos 5 [[2, 2, 2, 1, 1], [1, 0, 2, 0, 2], [2, 1, 1, 2, 2], [2, 0, 2, 0, 1], [2, 1, 2, 1, 2]] Stone.black
  | 45 => mkPos 5 [[2, 2, 2, 1, 1], [1, 2, 1, 0, 2], [0, 1, 1, 2, 2], [2, 0, 2, 0, 1], [2, 1, 2, 1, 2]] Stone.white
  | 46 => mkPos 5 [[2, 2, 2, 1, 1], [1, 2, 1, 0, 2], [0, 1, 0, 2, 2], [2, 0, 2, 1, 1], [2, 1, 2, 2, 2]] Stone.black
  | 47 => mkPos 5 [[2, 2, 2, 1, 1], [1, 0, 1, 0, 2], [2, 1, 0, 2, 2], [1, 0, 2, 1, 1], [2, 1, 2, 2, 2]] Stone.white
  | 48 => mkPos 5 [[2, 2, 2, 1, 1], [1, 0, 1, 0, 2], [2, 2, 1, 2, 2], [1, 0, 2, 0, 1], [2, 1, 2, 2, 2]] Stone.black
  | 49 => mkPos 5 [[2, 2, 0, 1, 1], [1, 0, 1, 2, 2], [2, 2, 1, 1, 2], [1, 0, 2, 0, 1], [2, 1, 2, 2, 2]] Stone.white
  | 50 => mkPos 5 [[2, 2, 0, 1, 1], [1, 0, 1, 2, 2], [2, 2, 0, 1, 2], [2, 1, 2, 0, 1], [2, 1, 2, 2, 2]] Stone.black
  | 51 => mkPos 5 [[2, 1, 2, 1, 1], [1, 0, 1, 0, 2], [2, 2, 0, 1, 2], [2, 1, 2, 0, 1], [2, 1, 2, 2, 2]] Stone.white
  | 52 => mkPos 5 [[2, 1, 2, 1, 1], [1, 0, 2, 0, 2], [2, 2, 1, 1, 2], [2, 0, 2, 0, 1], [2, 1, 2, 2, 2]] Stone.black
  | 53 => mkPos 5 [[2, 1, 2, 1, 1], [1, 0, 2, 0, 2], [2, 2, 1, 1, 0], [2, 0, 1, 2, 1], [2, 1, 2, 2, 2]] Stone.white
  | 54 => mkPos 5 [[2, 2, 2, 1, 1], [1, 1, 2, 0, 2], [2, 2, 0, 1, 0], [2, 0, 1, 2, 1], [2, 1, 2, 2, 2]] Stone.black
  | 55 => mkPos 5 [[2, 2, 2, 1, 1], [1, 1, 2, 0, 1], [2, 2, 0, 1, 2], [2, 0, 1, 0, 1], [2, 1, 2, 2, 2]] Stone.white
  | 56 => mkPos 5 [[2, 2, 2, 1, 1], [1, 0, 2, 0, 1], [2, 2, 1, 2, 2], [2, 0, 1, 0, 1], [2, 1, 2, 2, 2]] Stone.black
  | _ => mkPos 5 [[2, 2, 2, 1, 1], [1, 0, 2, 0, 1], [2, 1, 1, 2, 2], [2, 2, 1, 0, 1], [2, 1, 0, 2, 2]] Stone.white

theorem pwF_steps : ∀ k < 58, Step false (pwFL k) (pwFL (if k = 57 then 42 else k + 1)) := by
  intro k hk
  interval_cases k
  · exact pw_step _ _ (Move.place 0 0) [] [] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 0 0 1 0) [(0, 0)] [] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 0 0 0 1) [] [(0, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 1 0 2 0) [(0, 0), (1, 0)] [] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 0 1 1 1) [(0, 0)] [(1, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 0 1 0 2) [(0, 0), (0, 1)] [(1, 0), (1, 1)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.place 0 3) [(0, 0), (0, 2)] [(0, 1), (1, 0), (1, 1)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 0 2 1 2) [(0, 0), (0, 2), (0, 3)] [(0, 1), (1, 0), (1, 1)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.place 0 4) [(0, 0), (0, 3)] [(0, 1), (0, 2), (1, 0), (1, 1)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 0 3 1 3) [(0, 0), (0, 3), (0, 4)] [(0, 1), (0, 2), (1, 0), (1, 1)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.place 1 4) [(0, 0), (0, 4)] [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 1 2 2 2) [(0, 0), (0, 4), (1, 2), (1, 3), (1, 4)] [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.place 2 1) [(0, 0), (0, 4), (1, 3), (1, 4)] [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 2 0 3 0) [(0, 0), (0, 4), (1, 3), (1, 4)] [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.place 4 1) [(0, 0), (0, 4), (1, 3), (1, 4)] [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.place 2 4) [(0, 0), (0, 4), (1, 3), (1, 4)] [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 2 4 2 3) [(0, 0), (0, 4), (1, 3), (1, 4)] [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.place 3 2) [(0, 0), (0, 4), (1, 3), (1, 4), (2, 4)] [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.place 1 2) [(0, 0), (0, 4), (1, 3), (1, 4), (2, 4)] [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.place 3 4) [(0, 0), (0, 4), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 4)] [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.place 4 3) [(0, 0), (0, 4), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 4)] [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 4 3 3 3) [(0, 0), (0, 4), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 4)] [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 3 4 4 4) [(0, 0), (0, 4), (1, 2), (1, 3), (1, 4)] [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 4 1 4 2) [(0, 0), (0, 4), (1, 2), (1, 3), (1, 4)] [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 3 2 2 2) [(0, 0), (0, 4), (1, 2), (1, 3), (1, 4)] [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 1 2 1 1) [(0, 0), (0, 4), (1, 2), (1, 3), (1, 4)] [(1, 0), (2, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 4 1 3 1) [(0, 4), (1, 3), (1, 4)] [(1, 0), (2, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 3 2 2 2) [(0, 4), (1, 3), (1, 4)] [(1, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 1 0 2 0) [(0, 4), (1, 4)] [(1, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 3 4 3 3) [(0, 4), (1, 4)] [(2, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 2 3 2 4) [(0, 4), (1, 4)] [(2, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 3 0 4 0) [(0, 4), (1, 4)] [(2, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 0 3 1 3) [(0, 4), (1, 4)] [(2, 0), (3, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 4 1 4 2) [(0, 3), (0, 4), (1, 4)] [(2, 0), (3, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 3 4 2 4) [(0, 3), (0, 4), (1, 4)] [(2, 0), (3, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 2 1 3 1) [(0, 3), (0, 4), (1, 4)] [(2, 0), (3, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 4 1 4 0) [(0, 3), (0, 4), (1, 4)] [(2, 0), (2, 1), (3, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 2 3 2 2) [(0, 3), (0, 4), (1, 4)] [(2, 0), (2, 1), (3, 0), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 3 2 4 2) [(0, 3), (0, 4), (1, 4)] [(2, 0), (2, 1), (3, 0), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 1 4 1 3) [(0, 3), (0, 4), (1, 4)] [(2, 0), (2, 1), (3, 0), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 2 1 3 1) [(0, 3), (0, 4), (1, 3)] [(2, 0), (2, 1), (3, 0), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.place 0 0) [(0, 3), (0, 4), (1, 3)] [(2, 0), (3, 0), (3, 1), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 4 3 4 2) [(0, 3), (0, 4), (1, 3)] [(0, 0), (0, 1), (0, 2), (1, 2), (2, 0), (3, 0), (3, 1), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 3 2 2 2) [(0, 3), (0, 4), (1, 3)] [(0, 0), (0, 1), (0, 2), (1, 2), (2, 0), (3, 0), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 1 2 1 1) [(0, 3), (0, 4)] [(0, 0), (0, 1), (0, 2), (1, 2), (2, 0), (3, 0), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 4 3 3 3) [(0, 3), (0, 4)] [(0, 0), (0, 1), (0, 2), (1, 1), (3, 0), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 3 0 2 0) [(0, 3), (0, 4)] [(0, 0), (0, 1), (0, 2), (1, 1), (3, 0), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 2 1 2 2) [(0, 3), (0, 4)] [(0, 0), (0, 1), (0, 2), (2, 0), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 2 3 1 3) [(0, 3), (0, 4)] [(0, 0), (0, 1), (0, 2), (2, 0), (2, 1), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 3 0 3 1) [(0, 3), (0, 4)] [(0, 0), (0, 1), (2, 0), (2, 1), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 0 1 0 2) [(0, 3), (0, 4)] [(0, 0), (0, 1), (2, 0), (2, 1), (3, 0), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 1 2 2 2) [(0, 1), (0, 3), (0, 4)] [(0, 0), (2, 0), (2, 1), (3, 0), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 3 2 3 3) [(0, 1), (0, 3), (0, 4)] [(0, 0), (2, 0), (2, 1), (3, 0), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 0 1 1 1) [(0, 1), (0, 3), (0, 4)] [(0, 0), (2, 0), (2, 1), (3, 0), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 1 4 2 4) [(0, 3), (0, 4)] [(0, 0), (0, 1), (0, 2), (1, 2), (2, 0), (2, 1), (3, 0), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 2 3 2 2) [(0, 3), (0, 4), (1, 4)] [(0, 0), (0, 1), (0, 2), (1, 2), (2, 0), (2, 1), (3, 0), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 2 1 3 1) [(0, 3), (0, 4), (1, 4)] [(0, 0), (0, 1), (0, 2), (1, 2), (2, 0), (2, 1), (3, 0), (4, 0)] rfl (by decide +kernel)
  · exact pw_step _ _ (Move.push 1 4 1 3) [(0, 3), (0, 4), (1, 4)] [(0, 0), (0, 1), (0, 2), (1, 2), (2, 0), (3, 0), (3, 1), (4, 0)] rfl (by decide +kernel)

def pwFg (k : ℕ) : ℕ := if k < 58 then k else 42 + (k - 42) % 16

theorem pwF_reading : ∃ n : ℕ, 0 < n ∧ ∃ f : ℕ → Pos n, f 0 = start n ∧
    (∀ k, Step false (f k) (f (k + 1))) ∧
    ∃ p N : ℕ, 0 < p ∧ ∀ k, N ≤ k → f (k + p) = f k := by
  refine ⟨5, by norm_num, fun k => pwFL (pwFg k), rfl, ?_, 16, 42, by norm_num, ?_⟩
  · intro k
    have h1 : pwFg k < 58 := by unfold pwFg; split_ifs <;> omega
    have h2 : pwFg (k + 1) = (if pwFg k = 57 then 42 else pwFg k + 1) := by
      unfold pwFg; split_ifs <;> omega
    simp only
    rw [h2]
    exact pwF_steps _ h1
  · intro k hk
    have : pwFg (k + 16) = pwFg k := by unfold pwFg; split_ifs <;> omega
    simp only [this]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_455347.main := by
  intro late
  cases late
  · exact OMA.pwF_reading
  · exact OMA.pwT_reading
