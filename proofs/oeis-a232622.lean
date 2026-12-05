import OMAStatements.S_oeis_a232622
import Mathlib

/-! Proof outline: a domino tiling is the same as a field of directions (each cell points to its
partner) satisfying local consistency, i.e. a sequence of 2n columns over a 64-letter alphabet with
conditions on single columns and on adjacent pairs. By Burnside's lemma for the four symmetries of
the board, 4 a(n) is the number of tilings plus the numbers fixed by the top-bottom reflection, the
left-right reflection and the half turn. Each of these is a transfer count: all column sequences,
row-symmetric column sequences, and (for the reflection and the half turn) half-length sequences with
a condition at the middle. The four transfer counts satisfy short linear recurrences, verified per
state from kernel-checked tables, and their combination gives the recurrence and the generating
function. -/

namespace OMA.Helpers_a232622
open OMA.S_oeis_a232622 Finset

/-! ### Directions -/

/-- move from a cell in a direction: 0 up, 1 down, 2 left, 3 right -/
def move {n : ℕ} (p : Cell n) (d : Fin 4) : Option (Cell n) :=
  match d with
  | 0 => if h : 1 ≤ p.1.val then some (⟨p.1.val - 1, by omega⟩, p.2) else none
  | 1 => if h : p.1.val + 1 < 3 then some (⟨p.1.val + 1, h⟩, p.2) else none
  | 2 => if h : 1 ≤ p.2.val then some (p.1, ⟨p.2.val - 1, by omega⟩) else none
  | 3 => if h : p.2.val + 1 < 2 * n then some (p.1, ⟨p.2.val + 1, h⟩) else none

def opp (d : Fin 4) : Fin 4 := ![1, 0, 3, 2] d

lemma move_spec {n : ℕ} (p q : Cell n) (d : Fin 4) : move p d = some q ↔
    (d = 0 ∧ q.1.val + 1 = p.1.val ∧ q.2 = p.2) ∨ (d = 1 ∧ p.1.val + 1 = q.1.val ∧ q.2 = p.2) ∨
    (d = 2 ∧ q.1 = p.1 ∧ q.2.val + 1 = p.2.val) ∨ (d = 3 ∧ q.1 = p.1 ∧ p.2.val + 1 = q.2.val) := by
  obtain ⟨⟨r, hr⟩, ⟨j, hj⟩⟩ := p
  obtain ⟨⟨r', hr'⟩, ⟨j', hj'⟩⟩ := q
  fin_cases d <;> simp only [move] <;> split_ifs <;>
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, false_iff] <;>
    simp <;> omega

lemma adj_iff_move {n : ℕ} (p q : Cell n) : Adj p q ↔ ∃ d, move p d = some q := by
  unfold Adj
  simp only [move_spec, Fin.ext_iff]
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · exact ⟨3, by simp [h1, h2]⟩
    · exact ⟨2, by simp [h1]; omega⟩
    · exact ⟨1, by simp [h1, h2]⟩
    · exact ⟨0, by simp [h1]; omega⟩
  · rintro ⟨d, h | h | h | h⟩
    · right; exact ⟨h.2.2.symm, Or.inr h.2.1⟩
    · right; exact ⟨h.2.2.symm, Or.inl h.2.1⟩
    · left; exact ⟨h.2.1.symm, Or.inr h.2.2⟩
    · left; exact ⟨h.2.1.symm, Or.inl h.2.2⟩

lemma move_uniq {n : ℕ} (p q : Cell n) (d d' : Fin 4) (h : move p d = some q) (h' : move p d' = some q) :
    d = d' := by
  rw [move_spec] at h h'
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
    rcases h' with ⟨rfl, h1', h2'⟩ | ⟨rfl, h1', h2'⟩ | ⟨rfl, h1', h2'⟩ | ⟨rfl, h1', h2'⟩ <;>
    first | rfl | (exfalso; simp only [Fin.ext_iff] at *; omega)

lemma move_back {n : ℕ} (p q : Cell n) (d : Fin 4) (h : move p d = some q) : move q (opp d) = some p := by
  rw [move_spec] at h ⊢
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · right; left; exact ⟨rfl, h1, h2.symm⟩
  · left; exact ⟨rfl, h1, h2.symm⟩
  · right; right; right; exact ⟨rfl, h1.symm, h2⟩
  · right; right; left; exact ⟨rfl, h1.symm, h2⟩

/-- valid direction fields -/
def VD {n : ℕ} (D : Cell n → Fin 4) : Prop :=
  ∀ p, ∃ q, move p (D p) = some q ∧ D q = opp (D p)

instance {n : ℕ} (D : Cell n → Fin 4) : Decidable (VD D) := by unfold VD; infer_instance

def dirOf {n : ℕ} (m : Cell n → Cell n) (p : Cell n) : Fin 4 :=
  if move p 0 = some (m p) then 0 else if move p 1 = some (m p) then 1 else
    if move p 2 = some (m p) then 2 else 3

lemma dirOf_spec {n : ℕ} (m : Cell n → Cell n) (p : Cell n) (h : Adj p (m p)) :
    move p (dirOf m p) = some (m p) := by
  obtain ⟨d, hd⟩ := (adj_iff_move _ _).mp h
  unfold dirOf
  split_ifs with h0 h1 h2
  · exact h0
  · exact h1
  · exact h2
  · fin_cases d
    · exact absurd hd h0
    · exact absurd hd h1
    · exact absurd hd h2
    · exact hd

lemma dirOf_eq {n : ℕ} (m : Cell n → Cell n) (p : Cell n) (h : Adj p (m p)) (d : Fin 4)
    (hd : move p d = some (m p)) : dirOf m p = d :=
  move_uniq _ _ _ _ (dirOf_spec m p h) hd

def mOf {n : ℕ} (D : Cell n → Fin 4) (p : Cell n) : Cell n := (move p (D p)).getD p

abbrev Col := Fin 3 → Fin 4

def colOK (c : Col) : Prop :=
  c 0 ≠ 0 ∧ (c 0 = 1 → c 1 = 0) ∧ (c 1 = 0 → c 0 = 1) ∧ (c 1 = 1 → c 2 = 0) ∧
    (c 2 = 0 → c 1 = 1) ∧ c 2 ≠ 1

def pairOK (a b : Col) : Prop := ∀ r, a r = 3 ↔ b r = 2

def noL (c : Col) : Prop := ∀ r, c r ≠ 2

def noR (c : Col) : Prop := ∀ r, c r ≠ 3

instance (c : Col) : Decidable (colOK c) := by unfold colOK; infer_instance
instance (a b : Col) : Decidable (pairOK a b) := by unfold pairOK; infer_instance
instance (c : Col) : Decidable (noL c) := by unfold noL; infer_instance
instance (c : Col) : Decidable (noR c) := by unfold noR; infer_instance

def ChainOK {N : ℕ} (S : Fin N → Col) : Prop :=
  (∀ j, colOK (S j)) ∧ (∀ j j' : Fin N, j'.val = j.val + 1 → pairOK (S j) (S j')) ∧
    (∀ j : Fin N, j.val = 0 → noL (S j)) ∧ (∀ j : Fin N, j.val + 1 = N → noR (S j))

instance {N : ℕ} (S : Fin N → Col) : Decidable (ChainOK S) := by unfold ChainOK; infer_instance

def LocOK {n : ℕ} (D : Cell n → Fin 4) (p : Cell n) : Prop :=
  (D p = 0 → ∃ q : Cell n, q.1.val + 1 = p.1.val ∧ q.2 = p.2 ∧ D q = 1) ∧
  (D p = 1 → ∃ q : Cell n, p.1.val + 1 = q.1.val ∧ q.2 = p.2 ∧ D q = 0) ∧
  (D p = 2 → ∃ q : Cell n, q.1 = p.1 ∧ q.2.val + 1 = p.2.val ∧ D q = 3) ∧
  (D p = 3 → ∃ q : Cell n, q.1 = p.1 ∧ p.2.val + 1 = q.2.val ∧ D q = 2)

lemma VD_iff {n : ℕ} (D : Cell n → Fin 4) : VD D ↔ ∀ p, LocOK D p := by
  constructor
  · intro hV p
    obtain ⟨q, hq, hDq⟩ := hV p
    rw [move_spec] at hq
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at hq hDq
    · rcases hq with ⟨_, h1, h2⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact ⟨q, h1, h2, hDq⟩
      all_goals exact absurd h0 (by decide)
    · rcases hq with ⟨h0, _⟩ | ⟨_, h1, h2⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact absurd h0 (by decide)
      · exact ⟨q, h1, h2, hDq⟩
      all_goals exact absurd h0 (by decide)
    · rcases hq with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1, h2⟩ | ⟨h0, _⟩
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact ⟨q, h1, h2, hDq⟩
      · exact absurd h0 (by decide)
    · rcases hq with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1, h2⟩
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact ⟨q, h1, h2, hDq⟩
  · intro h p
    obtain ⟨h0, h1, h2, h3⟩ := h p
    generalize hd : D p = d at h0 h1 h2 h3
    fin_cases d
    · obtain ⟨q, a, b, c⟩ := h0 rfl
      exact ⟨q, (move_spec _ _ _).mpr (Or.inl ⟨rfl, a, b⟩), c⟩
    · obtain ⟨q, a, b, c⟩ := h1 rfl
      exact ⟨q, (move_spec _ _ _).mpr (Or.inr (Or.inl ⟨rfl, a, b⟩)), c⟩
    · obtain ⟨q, a, b, c⟩ := h2 rfl
      exact ⟨q, (move_spec _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, a, b⟩))), c⟩
    · obtain ⟨q, a, b, c⟩ := h3 rfl
      exact ⟨q, (move_spec _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, a, b⟩))), c⟩

def toS {n : ℕ} (D : Cell n → Fin 4) : Fin (2 * n) → Col := fun j r => D (r, j)

lemma cell_eq {n : ℕ} (q : Cell n) (r : Fin 3) (j : Fin (2 * n)) (h1 : q.1.val = r.val) (h2 : q.2 = j) :
    q = (r, j) := Prod.ext (Fin.ext h1) h2

theorem VD_chain {n : ℕ} (D : Cell n → Fin 4) : VD D ↔ ChainOK (toS D) := by
  rw [VD_iff]
  unfold ChainOK toS colOK pairOK noL noR
  constructor
  · intro h
    refine ⟨fun j => ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩,
      fun j j' hj r => ⟨fun e => ?_, fun e => ?_⟩, fun j hj r e => ?_, fun j hj r e => ?_⟩
    · obtain ⟨q, a, _, _⟩ := (h (0, j)).1 e; simp at a
    · obtain ⟨q, a, b, c⟩ := (h (0, j)).2.1 e
      rw [cell_eq q 1 j (by simp at a ⊢; omega) b] at c; exact c
    · obtain ⟨q, a, b, c⟩ := (h (1, j)).1 e
      rw [cell_eq q 0 j (by simp at a ⊢; omega) b] at c; exact c
    · obtain ⟨q, a, b, c⟩ := (h (1, j)).2.1 e
      rw [cell_eq q 2 j (by simp at a ⊢; omega) b] at c; exact c
    · obtain ⟨q, a, b, c⟩ := (h (2, j)).1 e
      rw [cell_eq q 1 j (by simp at a ⊢; omega) b] at c; exact c
    · obtain ⟨q, a, _, _⟩ := (h (2, j)).2.1 e; have := q.1.isLt; simp at a; omega
    · obtain ⟨q, a, b, c⟩ := (h (r, j)).2.2.2 e
      rw [cell_eq q r j' (by rw [a]) (Fin.ext (by simp at b; omega))] at c; exact c
    · obtain ⟨q, a, b, c⟩ := (h (r, j')).2.2.1 e
      rw [cell_eq q r j (by rw [a]) (Fin.ext (by simp at b; omega))] at c; exact c
    · obtain ⟨q, _, b, _⟩ := (h (r, j)).2.2.1 e; simp at b; omega
    · obtain ⟨q, _, b, _⟩ := (h (r, j)).2.2.2 e; have := q.2.isLt; simp at b; omega
  · rintro ⟨hc, hp, hl, hr⟩ ⟨r, j⟩
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hc j
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · fin_cases r
      · exact absurd e c0
      · exact ⟨(0, j), rfl, rfl, c2 e⟩
      · exact ⟨(1, j), rfl, rfl, c4 e⟩
    · fin_cases r
      · exact ⟨(1, j), rfl, rfl, c1 e⟩
      · exact ⟨(2, j), rfl, rfl, c3 e⟩
      · exact absurd e c5
    · have hj : j.val ≠ 0 := fun h0 => hl j h0 r e
      refine ⟨(r, ⟨j.val - 1, by omega⟩), rfl, by simp; omega, ?_⟩
      exact ((hp ⟨j.val - 1, by omega⟩ j (by simp; omega) r).mpr e)
    · have hj : j.val + 1 ≠ 2 * n := fun h0 => hr j h0 r e
      refine ⟨(r, ⟨j.val + 1, by omega⟩), rfl, rfl, ?_⟩
      exact ((hp j ⟨j.val + 1, by omega⟩ rfl r).mp e)

def tau (g : Fin 4) (d : Fin 4) : Fin 4 := ![![0, 1, 2, 3], ![1, 0, 2, 3], ![0, 1, 3, 2], ![1, 0, 3, 2]] g d

lemma sym_sym {n : ℕ} (g : Fin 4) (p : Cell n) : sym g (sym g p) = p := by
  obtain ⟨⟨r, hr⟩, ⟨j, hj⟩⟩ := p
  unfold sym
  apply Prod.ext <;> simp only <;> split_ifs <;> apply Fin.ext <;> simp <;> omega

lemma move_sym_iff {n : ℕ} (g : Fin 4) (p q : Cell n) (d : Fin 4) :
    move (sym g p) (tau g d) = some (sym g q) ↔ move p d = some q := by
  obtain ⟨⟨r, hr⟩, ⟨j, hj⟩⟩ := p
  obtain ⟨⟨r', hr'⟩, ⟨j', hj'⟩⟩ := q
  rw [move_spec, move_spec]
  fin_cases g <;> fin_cases d <;> simp [sym, tau, Fin.ext_iff] <;> omega

lemma move_sym {n : ℕ} (g : Fin 4) (p : Cell n) (d : Fin 4) :
    move (sym g p) (tau g d) = (move p d).map (sym g) := by
  cases h : move p d with
  | some q => simp only [Option.map_some]; exact (move_sym_iff g p q d).mpr h
  | none =>
    simp only [Option.map_none]
    cases h' : move (sym g p) (tau g d) with
    | none => rfl
    | some q' =>
      exfalso
      have := (move_sym_iff g p (sym g q') d).mp (by rw [sym_sym]; exact h')
      rw [h] at this; exact absurd this (by simp)

def FixD {n : ℕ} (g : Fin 4) (D : Cell n → Fin 4) : Prop := ∀ p, D p = tau g (D (sym g p))

instance {n : ℕ} (g : Fin 4) (D : Cell n → Fin 4) : Decidable (FixD g D) := by unfold FixD; infer_instance

theorem card_fix_VD (n : ℕ) (g : Fin 4) :
    ((univ : Finset (Cell n → Cell n)).filter (fun m => IsTiling m ∧ ∀ p, m p = sym g (m (sym g p)))).card =
      ((univ : Finset (Cell n → Fin 4)).filter (fun D => VD D ∧ FixD g D)).card := by
  refine Finset.card_bij' (fun m _ => dirOf m) (fun D _ => mOf D) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    obtain ⟨hT, hF⟩ := hm
    refine ⟨?_, fun p => ?_⟩
    · intro p
      refine ⟨m p, dirOf_spec m p (hT p).1, ?_⟩
      have h1 := dirOf_spec m p (hT p).1
      have h2 := move_back _ _ _ h1
      have h3 : move (m p) (opp (dirOf m p)) = some (m (m p)) := by rw [(hT p).2]; exact h2
      exact dirOf_eq m (m p) (hT (m p)).1 _ h3
    · apply dirOf_eq m p (hT p).1
      have h1 := dirOf_spec m (sym g p) (hT _).1
      have h2 := move_sym g (sym g p) (dirOf m (sym g p))
      rw [h1, sym_sym] at h2
      rw [h2, hF p]
      rfl
  · intro D hD
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD ⊢
    obtain ⟨hV, hF⟩ := hD
    have hm : ∀ p, move p (D p) = some (mOf D p) := by
      intro p; obtain ⟨q, hq, _⟩ := hV p; unfold mOf; rw [hq]; rfl
    refine ⟨fun p => ?_, fun p => ?_⟩
    · obtain ⟨q, hq, hDq⟩ := hV p
      have hmq : mOf D p = q := by unfold mOf; rw [hq]; rfl
      refine ⟨(adj_iff_move _ _).mpr ⟨_, hm p⟩, ?_⟩
      rw [hmq]
      have := move_back _ _ _ hq
      rw [← hDq] at this
      unfold mOf; rw [this]; rfl
    · have h1 := move_sym g (sym g p) (D (sym g p))
      rw [hm (sym g p), sym_sym, ← hF p] at h1
      have h2 := hm p
      rw [h1] at h2
      simp only [Option.map_some, Option.some.injEq] at h2
      exact h2.symm
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    funext p
    unfold mOf; rw [dirOf_spec m p (hm.1 p).1]; rfl
  · intro D hD
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
    funext p
    obtain ⟨q, hq, _⟩ := hD.1 p
    have hm : mOf D p = q := by unfold mOf; rw [hq]; rfl
    have hadj : Adj p (mOf D p) := (adj_iff_move _ _).mpr ⟨_, hm ▸ hq⟩
    exact dirOf_eq _ p hadj _ (hm ▸ hq)


/-! ### Symmetric column sequences -/

def rv {N : ℕ} (j : Fin N) : Fin N := ⟨N - 1 - j.val, by have := j.isLt; omega⟩

def rv3 (r : Fin 3) : Fin 3 := ⟨2 - r.val, by omega⟩

def SymS {N : ℕ} (g : Fin 4) (S : Fin N → Col) : Prop :=
  ∀ j r, S j r = tau g (S (if g.val / 2 = 1 then rv j else j) (if g.val % 2 = 1 then rv3 r else r))

instance {N : ℕ} (g : Fin 4) (S : Fin N → Col) : Decidable (SymS g S) := by unfold SymS; infer_instance

theorem card_fixD_S (n : ℕ) (g : Fin 4) :
    ((univ : Finset (Cell n → Fin 4)).filter (fun D => VD D ∧ FixD g D)).card =
      ((univ : Finset (Fin (2 * n) → Col)).filter (fun S => ChainOK S ∧ SymS g S)).card := by
  refine Finset.card_bij' (fun D _ => toS D) (fun S _ => fun p => S p.2 p.1) ?_ ?_ ?_ ?_
  · intro D hD
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD ⊢
    refine ⟨(VD_chain D).mp hD.1, fun j r => ?_⟩
    have := hD.2 (r, j)
    show D (r, j) = _
    rw [this]
    unfold toS sym rv rv3
    split_ifs <;> rfl
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    refine ⟨(VD_chain _).mpr hS.1, fun p => ?_⟩
    have := hS.2 p.2 p.1
    show S p.2 p.1 = tau g (S (sym g p).2 (sym g p).1)
    rw [this]
    unfold sym rv rv3
    split_ifs <;> rfl
  · intro D _; rfl
  · intro S _; rfl

/-! ### Chains -/

def Tl (Q E : Col → Prop) [DecidablePred Q] [DecidablePred E] : (k : ℕ) → Col → (Fin k → Col) → Prop
  | 0, c, _ => E c
  | k + 1, c, t => Q (t 0) ∧ pairOK c (t 0) ∧ Tl Q E k (t 0) (Fin.tail t)

instance decTl (Q E : Col → Prop) [DecidablePred Q] [DecidablePred E] :
    ∀ (k : ℕ) (c : Col) (t : Fin k → Col), Decidable (Tl Q E k c t)
  | 0, _, _ => by unfold Tl; infer_instance
  | k + 1, _, _ => @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (decTl Q E k _ _))

def GN (Q E : Col → Prop) {N : ℕ} (S : Fin N → Col) : Prop :=
  (∀ j : Fin N, Q (S j)) ∧ (∀ j : Fin N, ∀ h : j.val + 1 < N, pairOK (S j) (S ⟨j.val + 1, h⟩)) ∧
    (∀ j : Fin N, j.val + 1 = N → E (S j))

instance (Q E : Col → Prop) [DecidablePred Q] [DecidablePred E] {N : ℕ} (S : Fin N → Col) :
    Decidable (GN Q E S) := by unfold GN; infer_instance

lemma GN_succ (Q E : Col → Prop) (k : ℕ) (S : Fin (k + 2) → Col) :
    GN Q E S ↔ Q (S 0) ∧ pairOK (S 0) (S 1) ∧ GN Q E (Fin.tail S) := by
  unfold GN
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1 0, h2 0 (by simp), fun j => h1 _, fun j h => h2 j.succ (by simp; omega),
      fun j e => h3 j.succ (by simp; omega)⟩
  · rintro ⟨a, b, h1, h2, h3⟩
    refine ⟨fun j => ?_, fun j h => ?_, fun j e => ?_⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact a
      · exact h1 j'
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact b
      · have := h2 j' (by simp at h; omega)
        exact this
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp at e
      · exact h3 j' (by simp at e; omega)

lemma GN_tl (Q E : Col → Prop) [DecidablePred Q] [DecidablePred E] :
    ∀ (k : ℕ) (S : Fin (k + 1) → Col), GN Q E S ↔ Q (S 0) ∧ Tl Q E k (S 0) (Fin.tail S) := by
  intro k
  induction k with
  | zero =>
    intro S
    unfold GN Tl
    constructor
    · rintro ⟨h1, _, h3⟩
      exact ⟨h1 0, h3 0 rfl⟩
    · rintro ⟨h1, h3⟩
      refine ⟨fun j => ?_, fun j h => absurd h (by omega), fun j _ => ?_⟩
      · have : j = 0 := Fin.ext (by omega)
        subst this; exact h1
      · have : j = 0 := Fin.ext (by omega)
        subst this; exact h3
  | succ k ih =>
    intro S
    rw [GN_succ, ih]
    show _ ↔ Q (S 0) ∧ (Q (Fin.tail S 0) ∧ pairOK (S 0) (Fin.tail S 0) ∧ Tl Q E k (Fin.tail S 0) _)
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, c, b, d⟩, fun ⟨a, c, b, d⟩ => ⟨a, b, c, d⟩⟩

lemma chain_GN {N : ℕ} (hN : 0 < N) (S : Fin N → Col) :
    ChainOK S ↔ noL (S ⟨0, hN⟩) ∧ GN colOK noR S := by
  unfold ChainOK GN
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h3 _ rfl, h1, fun j h => h2 _ _ rfl, h4⟩
  · rintro ⟨h0, h1, h2, h4⟩
    refine ⟨h1, fun j j' h => ?_, fun j h => ?_, h4⟩
    · have := h2 j (by have := j'.isLt; omega)
      have e : (⟨j.val + 1, by have := j'.isLt; omega⟩ : Fin N) = j' := Fin.ext (by simp; omega)
      rw [e] at this; exact this
    · have : j = ⟨0, hN⟩ := Fin.ext h
      subst this; exact h0

lemma fibC {m : ℕ} (R : Col → (Fin m → Col) → Prop) [∀ c y, Decidable (R c y)] :
    ((univ : Finset (Fin (m + 1) → Col)).filter (fun x => R (x 0) (Fin.tail x))).card =
      ∑ c : Col, ((univ : Finset (Fin m → Col)).filter (fun y => R c y)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (m + 1) → Col => x 0) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.filter_filter]
  refine Finset.card_bij' (fun y _ => Fin.tail y) (fun y _ => Fin.cons c y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [← hy.2]; exact hy.1
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simp only [Fin.cons_zero, Fin.tail_cons, and_true]
    exact hy
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [← hy.2]
    exact Fin.cons_self_tail y
  · intro y _
    exact Fin.tail_cons _ _

def Cnt (Q E : Col → Prop) [DecidablePred Q] [DecidablePred E] : ℕ → Col → ℕ
  | 0, c => if E c then 1 else 0
  | k + 1, c => ∑ d : Col, if Q d ∧ pairOK c d then Cnt Q E k d else 0

lemma card_Tl (Q E : Col → Prop) [DecidablePred Q] [DecidablePred E] :
    ∀ (k : ℕ) (c : Col), ((univ : Finset (Fin k → Col)).filter (fun t => Tl Q E k c t)).card = Cnt Q E k c := by
  intro k
  induction k with
  | zero =>
    intro c
    rw [Finset.card_filter, Fintype.sum_unique]
    rfl
  | succ k ih =>
    intro c
    refine (fibC (fun d t => Q d ∧ pairOK c d ∧ Tl Q E k d t)).trans ?_
    · show _ = ∑ d : Col, if Q d ∧ pairOK c d then Cnt Q E k d else 0
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with h
      · rw [← ih]
        congr 1
        ext t; simp [h.1, h.2]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro t _ ⟨h1, h2, _⟩
        exact h ⟨h1, h2⟩

lemma card_GN (Q E P0 : Col → Prop) [DecidablePred Q] [DecidablePred E] [DecidablePred P0] (k : ℕ) :
    ((univ : Finset (Fin (k + 1) → Col)).filter (fun S : Fin (k + 1) → Col => P0 (S 0) ∧ GN Q E S)).card =
      ∑ c : Col, if P0 c ∧ Q c then Cnt Q E k c else 0 := by
  simp only [GN_tl]
  refine (fibC (fun c t => P0 c ∧ Q c ∧ Tl Q E k c t)).trans ?_
  · refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rw [← card_Tl]
      congr 1
      ext t; simp [h.1, h.2]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro t _ ⟨h1, h2, _⟩
      exact h ⟨h1, h2⟩


/-! ### Row-symmetric chains -/

def Qr (c : Col) : Prop := colOK c ∧ ∀ r, c r = tau 1 (c (rv3 r))

instance (c : Col) : Decidable (Qr c) := by unfold Qr; infer_instance

lemma sym1_iff {N : ℕ} (S : Fin N → Col) : SymS 1 S ↔ ∀ j r, S j r = tau 1 (S j (rv3 r)) := by
  unfold SymS; simp

theorem row_GN {N : ℕ} (hN : 0 < N) (S : Fin N → Col) :
    (ChainOK S ∧ SymS 1 S) ↔ noL (S ⟨0, hN⟩) ∧ GN Qr noR S := by
  rw [chain_GN hN, sym1_iff]
  unfold GN Qr
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩, hs⟩
    exact ⟨h0, fun j => ⟨h1 j, hs j⟩, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨⟨h0, fun j => (h1 j).1, h2, h3⟩, fun j => (h1 j).2⟩

/-! ### Half chains for the column flip and the half turn -/

def phi (g : Fin 4) (c : Col) : Col := fun r => tau g (c (if g.val % 2 = 1 then rv3 r else r))

def Mid (g : Fin 4) (c : Col) : Prop := pairOK c (phi g c)

instance (g : Fin 4) (c : Col) : Decidable (Mid g c) := by unfold Mid; infer_instance

lemma phi_phi : ∀ g : Fin 4, ∀ c : Col, phi g (phi g c) = c := by decide +kernel

lemma colOK_phi : ∀ g : Fin 4, ∀ c : Col, colOK (phi g c) ↔ colOK c := by decide +kernel

lemma noR_phi (g : Fin 4) (hg : g.val / 2 = 1) (c : Col) : noR (phi g c) ↔ noL c := by
  revert c; revert hg; revert g; decide +kernel

lemma pairOK_phi (g : Fin 4) (hg : g.val / 2 = 1) (a b : Col) : pairOK (phi g b) (phi g a) ↔ pairOK a b := by
  revert a b; revert hg; revert g; decide +kernel

lemma symS_iff {N : ℕ} (g : Fin 4) (hg : g.val / 2 = 1) (S : Fin N → Col) :
    SymS g S ↔ ∀ j, S j = phi g (S (rv j)) := by
  unfold SymS phi
  simp only [hg, if_true]
  exact ⟨fun h j => funext (h j), fun h j r => congrFun (h j) r⟩


def extS {n : ℕ} (g : Fin 4) (E : Fin n → Col) : Fin (2 * n) → Col := fun j =>
  if h : j.val < n then E ⟨j.val, h⟩ else phi g (E ⟨2 * n - 1 - j.val, by have := j.isLt; omega⟩)

def resS {n : ℕ} (S : Fin (2 * n) → Col) : Fin n → Col := fun j => S ⟨j.val, by have := j.isLt; omega⟩

theorem card_half (n : ℕ) (hn : 0 < n) (g : Fin 4) (hg : g.val / 2 = 1) :
    ((univ : Finset (Fin (2 * n) → Col)).filter (fun S => ChainOK S ∧ SymS g S)).card =
      ((univ : Finset (Fin n → Col)).filter (fun E => noL (E ⟨0, hn⟩) ∧ GN colOK (Mid g) E)).card := by
  refine Finset.card_bij' (fun S _ => resS S) (fun E _ => extS g E) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    obtain ⟨⟨h1, h2, h3, h4⟩, hs⟩ := hS
    rw [symS_iff g hg] at hs
    refine ⟨h3 _ rfl, fun j => h1 _, fun j h => h2 _ _ rfl, fun j e => ?_⟩
    unfold Mid resS
    have hsn := hs ⟨n, by omega⟩
    have e1 : (rv (⟨n, by omega⟩ : Fin (2 * n))) = ⟨j.val, by have := j.isLt; omega⟩ := by
      apply Fin.ext; simp [rv]; omega
    rw [e1] at hsn
    have := h2 ⟨j.val, by have := j.isLt; omega⟩ ⟨n, by omega⟩ (by simp; omega)
    rw [hsn] at this
    exact this
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE ⊢
    obtain ⟨h0, h1, h2, h3⟩ := hE
    refine ⟨⟨fun j => ?_, fun j j' hj => ?_, fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
    · unfold extS; split_ifs
      · exact h1 _
      · rw [colOK_phi]; exact h1 _
    · unfold extS
      by_cases ha : j'.val < n
      · rw [dif_pos (by omega), dif_pos ha]
        have := h2 ⟨j.val, by omega⟩ (by simp; omega)
        have e : (⟨j.val + 1, by omega⟩ : Fin n) = ⟨j'.val, ha⟩ := Fin.ext (by simp; omega)
        simp only at this; rw [e] at this; exact this
      · by_cases hb : j.val < n
        · rw [dif_pos hb, dif_neg ha]
          have hj1 : j.val + 1 = n := by omega
          have e : (⟨2 * n - 1 - j'.val, by have := j'.isLt; omega⟩ : Fin n) = ⟨j.val, hb⟩ :=
            Fin.ext (by simp; omega)
          rw [e]
          exact h3 ⟨j.val, hb⟩ hj1
        · rw [dif_neg hb, dif_neg ha, pairOK_phi g hg]
          have := h2 ⟨2 * n - 1 - j'.val, by have := j'.isLt; omega⟩ (by simp; have := j'.isLt; omega)
          have e : (⟨2 * n - 1 - j'.val + 1, by have := j'.isLt; omega⟩ : Fin n) =
              ⟨2 * n - 1 - j.val, by have := j.isLt; omega⟩ := Fin.ext (by simp; omega)
          simp only at this; rw [e] at this; exact this
    · unfold extS
      rw [dif_pos (by omega)]
      have e : (⟨j.val, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by simp; omega)
      rw [e]; exact h0
    · unfold extS
      rw [dif_neg (by omega), noR_phi g hg]
      have e : (⟨2 * n - 1 - j.val, by have := j.isLt; omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by simp; omega)
      rw [e]; exact h0
    · rw [symS_iff g hg]
      intro j
      unfold extS rv
      by_cases ha : j.val < n
      · rw [dif_pos ha, dif_neg (by simp; omega), phi_phi]
        congr 2; simp; omega
      · rw [dif_neg ha, dif_pos (by simp; omega)]
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hs := (symS_iff g hg S).mp hS.2
    funext j
    unfold extS resS
    by_cases ha : j.val < n
    · rw [dif_pos ha]
    · rw [dif_neg ha, hs j]
      rfl
  · intro E _
    funext j
    show (if h : j.val < n then E ⟨j.val, h⟩ else _) = E j
    rw [dif_pos j.isLt]


/-! ### Burnside -/

abbrev G4 := Multiplicative (Fin 2 × Fin 2)

def ei (g : G4) : Fin 4 := ⟨(Multiplicative.toAdd g).1.val + 2 * (Multiplicative.toAdd g).2.val, by omega⟩

lemma sym_mul {n : ℕ} (g h : G4) (p : Cell n) : sym (ei (g * h)) p = sym (ei g) (sym (ei h) p) := by
  obtain ⟨⟨r, hr⟩, ⟨j, hj⟩⟩ := p
  obtain ⟨⟨x1, x2⟩, rfl⟩ : ∃ x, g = Multiplicative.ofAdd x := ⟨Multiplicative.toAdd g, rfl⟩
  obtain ⟨⟨y1, y2⟩, rfl⟩ : ∃ y, h = Multiplicative.ofAdd y := ⟨Multiplicative.toAdd h, rfl⟩
  fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
    simp [ei, sym, ← ofAdd_add] <;> (try constructor) <;> omega

lemma sym_one {n : ℕ} (p : Cell n) : sym (ei 1) p = p := by
  simp [ei, sym]

lemma sym_invol {n : ℕ} (k : Fin 4) (p : Cell n) : sym k (sym k p) = p := by
  obtain ⟨⟨r, hr⟩, ⟨j, hj⟩⟩ := p
  unfold sym
  apply Prod.ext <;> simp only <;> split_ifs <;> apply Fin.ext <;> simp <;> omega

lemma adj_sym {n : ℕ} (k : Fin 4) (p q : Cell n) : Adj (sym k p) (sym k q) ↔ Adj p q := by
  obtain ⟨⟨r, hr⟩, ⟨j, hj⟩⟩ := p
  obtain ⟨⟨r', hr'⟩, ⟨j', hj'⟩⟩ := q
  unfold Adj sym
  fin_cases k <;> simp [Fin.ext_iff] <;> omega

def conj {n : ℕ} (k : Fin 4) (m : Cell n → Cell n) : Cell n → Cell n := fun p => sym k (m (sym k p))

lemma conj_tiling {n : ℕ} (k : Fin 4) (m : Cell n → Cell n) (h : IsTiling m) : IsTiling (conj k m) := by
  intro p
  unfold conj
  refine ⟨?_, ?_⟩
  · have := (h (sym k p)).1
    rw [← adj_sym k, sym_invol] at this
    exact this
  · rw [sym_invol, (h _).2, sym_invol]

abbrev TX (n : ℕ) := {m : Cell n → Cell n // IsTiling m}

instance (n : ℕ) : MulAction G4 (TX n) where
  smul g m := ⟨conj (ei g) m.val, conj_tiling _ _ m.2⟩
  one_smul m := by
    apply Subtype.ext; funext p
    show sym (ei 1) (m.val (sym (ei 1) p)) = m.val p
    rw [sym_one, sym_one]
  mul_smul g h m := by
    apply Subtype.ext; funext p
    show sym (ei (g * h)) (m.val (sym (ei (g * h)) p)) =
      sym (ei g) (sym (ei h) (m.val (sym (ei h) (sym (ei g) p))))
    rw [sym_mul, sym_mul]
    congr 3
    rw [← sym_mul, mul_comm, sym_mul]

lemma smul_val {n : ℕ} (g : G4) (m : TX n) (p : Cell n) : (g • m).val p = sym (ei g) (m.val (sym (ei g) p)) := rfl

lemma ei_bij : Function.Bijective ei := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide, by simp⟩


lemma congr_iff {n : ℕ} (x y : TX n) : Congruent y.val x.val ↔ ∃ g : G4, g • y = x := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨g, rfl⟩ := ei_bij.2 k
    exact ⟨g, Subtype.ext (funext fun p => (hk p).symm)⟩
  · rintro ⟨g, rfl⟩
    exact ⟨ei g, fun p => rfl⟩

lemma orbit_iff {n : ℕ} (x y : TX n) : (MulAction.orbitRel G4 (TX n)).r x y ↔ Congruent y.val x.val := by
  rw [congr_iff]
  exact Iff.rfl

def classOf {n : ℕ} (m : Cell n → Cell n) : Finset (Cell n → Cell n) :=
  (univ.filter (IsTiling (n := n))).filter (Congruent m)

lemma class_eq_iff {n : ℕ} (x y : TX n) : classOf x.val = classOf y.val ↔ Congruent x.val y.val := by
  have hr := (MulAction.orbitRel G4 (TX n)).iseqv
  constructor
  · intro h
    have hy : y.val ∈ classOf y.val := by
      simp only [classOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨y.2, (orbit_iff y y).mp (hr.refl y)⟩
    rw [← h] at hy
    simp only [classOf, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact hy.2
  · intro h
    ext m'
    simp only [classOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hm, hc⟩
      refine ⟨hm, (orbit_iff ⟨m', hm⟩ y).mp ?_⟩
      exact hr.trans ((orbit_iff ⟨m', hm⟩ x).mpr hc) (hr.symm ((orbit_iff y x).mpr h))
    · rintro ⟨hm, hc⟩
      refine ⟨hm, (orbit_iff ⟨m', hm⟩ x).mp ?_⟩
      exact hr.trans ((orbit_iff ⟨m', hm⟩ y).mpr hc) ((orbit_iff y x).mpr h)

theorem a_orbits (n : ℕ) [Fintype (Quotient (MulAction.orbitRel G4 (TX n)))] :
    a n = Fintype.card (Quotient (MulAction.orbitRel G4 (TX n))) := by
  unfold a
  symm
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun q _ => Quotient.lift (fun x : TX n => classOf x.val)
    (fun x y hxy => (class_eq_iff x y).mpr ((orbit_iff y x).mp (by exact (MulAction.orbitRel G4 (TX n)).iseqv.symm hxy))) q)
    ?_ ?_ ?_
  · intro q _
    induction q using Quotient.inductionOn with
    | h x =>
      simp only [Quotient.lift_mk, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x.val, x.2, rfl⟩
  · intro q _ q' _ h
    induction q using Quotient.inductionOn with
    | h x =>
    induction q' using Quotient.inductionOn with
    | h y =>
      simp only [Quotient.lift_mk] at h
      apply Quotient.sound
      exact (orbit_iff x y).mpr ((MulAction.orbitRel G4 (TX n)).iseqv.symm ((orbit_iff y x).mpr
        ((class_eq_iff x y).mp h)) |> (orbit_iff x y).mp)
  · intro c hc
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨m, hm, rfl⟩ := hc
    exact ⟨Quotient.mk _ ⟨m, hm⟩, Finset.mem_univ _, rfl⟩

theorem card_fixedBy {n : ℕ} (g : G4) [Fintype (MulAction.fixedBy (TX n) g)] :
    Fintype.card (MulAction.fixedBy (TX n) g) =
      ((univ : Finset (Cell n → Cell n)).filter
        (fun m => IsTiling m ∧ ∀ p, m p = sym (ei g) (m (sym (ei g) p)))).card := by
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr ⟨fun x => ⟨x.1.1, x.1.2, fun p => ?_⟩, fun m => ⟨⟨m.1, m.2.1⟩, ?_⟩, ?_, ?_⟩
  · have := x.2
    simp only [MulAction.mem_fixedBy] at this
    have h2 := congrArg (fun y : TX n => y.val p) this
    simp only [smul_val] at h2
    exact h2.symm
  · simp only [MulAction.mem_fixedBy]
    apply Subtype.ext; funext p
    rw [smul_val]
    exact (m.2.2 p).symm
  · intro x; rfl
  · intro m; rfl

theorem burnside (n : ℕ) : 4 * a n = ∑ k : Fin 4,
    ((univ : Finset (Cell n → Cell n)).filter (fun m => IsTiling m ∧ ∀ p, m p = sym k (m (sym k p)))).card := by
  classical
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G4 (TX n)
  rw [← a_orbits n] at hB
  have hc : Fintype.card G4 = 4 := by simp
  rw [hc] at hB
  rw [mul_comm, ← hB]
  rw [Finset.sum_congr rfl (fun g _ => card_fixedBy g)]
  exact Fintype.sum_bijective ei ei_bij _ _ (fun _ => rfl)


/-! ### Column codes and tables -/

def cd (i : Fin 64) : Col := fun r => ⟨(i.val / 4 ^ r.val) % 4, Nat.mod_lt _ (by norm_num)⟩

def ccode (c : Col) : Fin 64 := ⟨(c 0).val + 4 * (c 1).val + 16 * (c 2).val, by omega⟩

lemma ccode_cd : ∀ i : Fin 64, ccode (cd i) = i := by decide +kernel

lemma cd_bij : Function.Bijective cd := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun x y h => by rw [← ccode_cd x, ← ccode_cd y, h], by simp⟩

lemma sum_col (f : Col → ℤ) : ∑ c : Col, f c = ∑ i : Fin 64, f (cd i) :=
  (Fintype.sum_bijective cd cd_bij _ _ (fun _ => rfl)).symm

def row0 : List ℤ := [1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def row1 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

set_option maxRecDepth 100000 in
def TF : List (List ℤ) := [
  row0,
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1],
  [3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 0, 0, 0, 0, 1, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 0, 0, 0, 0, 1, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0],
  [0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4, 4, 0, 0, 0, 0, 3],
  [11, 11, 11, 0, 11, 11, 11, 0, 11, 11, 11, 0, 0, 0, 0, 4, 11, 11, 11, 0, 11, 11, 11, 0, 11, 11, 11, 0, 0, 0, 0, 4, 11, 11, 11, 0, 11, 11, 11, 0, 11, 11, 11, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 0],
  [0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 0, 15, 15, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 0, 0, 0, 11],
  [41, 41, 41, 0, 41, 41, 41, 0, 41, 41, 41, 0, 0, 0, 0, 15, 41, 41, 41, 0, 41, 41, 41, 0, 41, 41, 41, 0, 0, 0, 0, 15, 41, 41, 41, 0, 41, 41, 41, 0, 41, 41, 41, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 15, 15, 0],
  [0, 0, 0, 56, 0, 0, 0, 56, 0, 0, 0, 56, 0, 0, 0, 0, 0, 0, 0, 56, 0, 0, 0, 56, 0, 0, 0, 56, 0, 0, 0, 0, 0, 0, 0, 56, 0, 0, 0, 56, 0, 0, 0, 56, 0, 0, 0, 0, 56, 56, 56, 0, 56, 56, 56, 0, 56, 56, 56, 0, 0, 0, 0, 41],
  [153, 153, 153, 0, 153, 153, 153, 0, 153, 153, 153, 0, 0, 0, 0, 56, 153, 153, 153, 0, 153, 153, 153, 0, 153, 153, 153, 0, 0, 0, 0, 56, 153, 153, 153, 0, 153, 153, 153, 0, 153, 153, 153, 0, 0, 0, 0, 56, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 56, 56, 56, 0],
  [0, 0, 0, 209, 0, 0, 0, 209, 0, 0, 0, 209, 0, 0, 0, 0, 0, 0, 0, 209, 0, 0, 0, 209, 0, 0, 0, 209, 0, 0, 0, 0, 0, 0, 0, 209, 0, 0, 0, 209, 0, 0, 0, 209, 0, 0, 0, 0, 209, 209, 209, 0, 209, 209, 209, 0, 209, 209, 209, 0, 0, 0, 0, 153],
  [571, 571, 571, 0, 571, 571, 571, 0, 571, 571, 571, 0, 0, 0, 0, 209, 571, 571, 571, 0, 571, 571, 571, 0, 571, 571, 571, 0, 0, 0, 0, 209, 571, 571, 571, 0, 571, 571, 571, 0, 571, 571, 571, 0, 0, 0, 0, 209, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 209, 209, 209, 0],
  [0, 0, 0, 780, 0, 0, 0, 780, 0, 0, 0, 780, 0, 0, 0, 0, 0, 0, 0, 780, 0, 0, 0, 780, 0, 0, 0, 780, 0, 0, 0, 0, 0, 0, 0, 780, 0, 0, 0, 780, 0, 0, 0, 780, 0, 0, 0, 0, 780, 780, 780, 0, 780, 780, 780, 0, 780, 780, 780, 0, 0, 0, 0, 571],
  [2131, 2131, 2131, 0, 2131, 2131, 2131, 0, 2131, 2131, 2131, 0, 0, 0, 0, 780, 2131, 2131, 2131, 0, 2131, 2131, 2131, 0, 2131, 2131, 2131, 0, 0, 0, 0, 780, 2131, 2131, 2131, 0, 2131, 2131, 2131, 0, 2131, 2131, 2131, 0, 0, 0, 0, 780, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 780, 780, 780, 0],
  [0, 0, 0, 2911, 0, 0, 0, 2911, 0, 0, 0, 2911, 0, 0, 0, 0, 0, 0, 0, 2911, 0, 0, 0, 2911, 0, 0, 0, 2911, 0, 0, 0, 0, 0, 0, 0, 2911, 0, 0, 0, 2911, 0, 0, 0, 2911, 0, 0, 0, 0, 2911, 2911, 2911, 0, 2911, 2911, 2911, 0, 2911, 2911, 2911, 0, 0, 0, 0, 2131]]

set_option maxRecDepth 100000 in
def TR : List (List ℤ) := [
  row0,
  row1,
  row0,
  row1,
  row0,
  row1,
  row0,
  row1,
  row0,
  row1,
  row0,
  row1,
  row0,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

set_option maxRecDepth 100000 in
def TK : List (List ℤ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [3, 3, 3, 2, 3, 3, 3, 2, 3, 3, 3, 2, 1, 1, 1, 1, 3, 3, 3, 2, 3, 3, 3, 2, 3, 3, 3, 2, 1, 1, 1, 1, 3, 3, 3, 2, 3, 3, 3, 2, 3, 3, 3, 2, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 1, 1],
  [5, 5, 5, 4, 5, 5, 5, 4, 5, 5, 5, 4, 1, 1, 1, 2, 5, 5, 5, 4, 5, 5, 5, 4, 5, 5, 5, 4, 1, 1, 1, 2, 5, 5, 5, 4, 5, 5, 5, 4, 5, 5, 5, 4, 1, 1, 1, 2, 4, 4, 4, 1, 4, 4, 4, 1, 4, 4, 4, 1, 2, 2, 2, 3],
  [11, 11, 11, 7, 11, 11, 11, 7, 11, 11, 11, 7, 1, 1, 1, 4, 11, 11, 11, 7, 11, 11, 11, 7, 11, 11, 11, 7, 1, 1, 1, 4, 11, 11, 11, 7, 11, 11, 11, 7, 11, 11, 11, 7, 1, 1, 1, 4, 7, 7, 7, 1, 7, 7, 7, 1, 7, 7, 7, 1, 4, 4, 4, 5],
  [19, 19, 19, 15, 19, 19, 19, 15, 19, 19, 19, 15, 1, 1, 1, 7, 19, 19, 19, 15, 19, 19, 19, 15, 19, 19, 19, 15, 1, 1, 1, 7, 19, 19, 19, 15, 19, 19, 19, 15, 19, 19, 19, 15, 1, 1, 1, 7, 15, 15, 15, 1, 15, 15, 15, 1, 15, 15, 15, 1, 7, 7, 7, 11],
  [41, 41, 41, 26, 41, 41, 41, 26, 41, 41, 41, 26, 1, 1, 1, 15, 41, 41, 41, 26, 41, 41, 41, 26, 41, 41, 41, 26, 1, 1, 1, 15, 41, 41, 41, 26, 41, 41, 41, 26, 41, 41, 41, 26, 1, 1, 1, 15, 26, 26, 26, 1, 26, 26, 26, 1, 26, 26, 26, 1, 15, 15, 15, 19],
  [71, 71, 71, 56, 71, 71, 71, 56, 71, 71, 71, 56, 1, 1, 1, 26, 71, 71, 71, 56, 71, 71, 71, 56, 71, 71, 71, 56, 1, 1, 1, 26, 71, 71, 71, 56, 71, 71, 71, 56, 71, 71, 71, 56, 1, 1, 1, 26, 56, 56, 56, 1, 56, 56, 56, 1, 56, 56, 56, 1, 26, 26, 26, 41]]

set_option maxRecDepth 100000 in
def TO : List (List ℤ) := [
  [1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1],
  [3, 3, 3, 1, 3, 3, 3, 1, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 1, 3, 3, 3, 1, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 1, 3, 3, 3, 1, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [3, 3, 3, 4, 3, 3, 3, 4, 3, 3, 3, 4, 1, 1, 1, 1, 3, 3, 3, 4, 3, 3, 3, 4, 3, 3, 3, 4, 1, 1, 1, 1, 3, 3, 3, 4, 3, 3, 3, 4, 3, 3, 3, 4, 1, 1, 1, 1, 4, 4, 4, 1, 4, 4, 4, 1, 4, 4, 4, 1, 1, 1, 1, 3],
  [11, 11, 11, 4, 11, 11, 11, 4, 11, 11, 11, 4, 1, 1, 1, 4, 11, 11, 11, 4, 11, 11, 11, 4, 11, 11, 11, 4, 1, 1, 1, 4, 11, 11, 11, 4, 11, 11, 11, 4, 11, 11, 11, 4, 1, 1, 1, 4, 4, 4, 4, 1, 4, 4, 4, 1, 4, 4, 4, 1, 4, 4, 4, 3],
  [11, 11, 11, 15, 11, 11, 11, 15, 11, 11, 11, 15, 1, 1, 1, 4, 11, 11, 11, 15, 11, 11, 11, 15, 11, 11, 11, 15, 1, 1, 1, 4, 11, 11, 11, 15, 11, 11, 11, 15, 11, 11, 11, 15, 1, 1, 1, 4, 15, 15, 15, 1, 15, 15, 15, 1, 15, 15, 15, 1, 4, 4, 4, 11],
  [41, 41, 41, 15, 41, 41, 41, 15, 41, 41, 41, 15, 1, 1, 1, 15, 41, 41, 41, 15, 41, 41, 41, 15, 41, 41, 41, 15, 1, 1, 1, 15, 41, 41, 41, 15, 41, 41, 41, 15, 41, 41, 41, 15, 1, 1, 1, 15, 15, 15, 15, 1, 15, 15, 15, 1, 15, 15, 15, 1, 15, 15, 15, 11]]


lemma Cnt_zero (Q E : Col → Prop) [DecidablePred Q] [DecidablePred E] (c : Col) :
    (Cnt Q E 0 c : ℤ) = if E c then 1 else 0 := by
  show ((if E c then 1 else 0 : ℕ) : ℤ) = _
  push_cast; rfl

lemma Cnt_succ (Q E : Col → Prop) [DecidablePred Q] [DecidablePred E] (k : ℕ) (c : Col) :
    (Cnt Q E (k + 1) c : ℤ) = ∑ d : Col, if Q d ∧ pairOK c d then (Cnt Q E k d : ℤ) else 0 := by
  show ((∑ d : Col, if Q d ∧ pairOK c d then Cnt Q E k d else 0 : ℕ) : ℤ) = _
  push_cast; rfl

lemma cnt_tab (Q E : Col → Prop) [DecidablePred Q] [DecidablePred E] (TT : List (List ℤ)) (K : ℕ)
    (h0 : ∀ i : Fin 64, (if E (cd i) then (1 : ℤ) else 0) = (TT.getD 0 []).getD i.val 0)
    (hs : ∀ k : Fin K, ∀ i : Fin 64, (∑ j : Fin 64, if Q (cd j) ∧ pairOK (cd i) (cd j) then
      (TT.getD k.val []).getD j.val 0 else 0) = (TT.getD (k.val + 1) []).getD i.val 0) :
    ∀ k, k ≤ K → ∀ i : Fin 64, (Cnt Q E k (cd i) : ℤ) = (TT.getD k []).getD i.val 0 := by
  intro k
  induction k with
  | zero => intro _ i; rw [Cnt_zero, h0 i]
  | succ k ih =>
    intro hk i
    rw [Cnt_succ, sum_col, ← hs ⟨k, by omega⟩ i]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact ih (by omega) j
    · rfl

/-- a linear recurrence functional -/
def Lc (cs : List ℤ) (s : ℕ → ℤ) (k : ℕ) : ℤ := ∑ t ∈ Finset.range cs.length, cs.getD t 0 * s (k + t)

lemma cnt_rec (Q E : Col → Prop) [DecidablePred Q] [DecidablePred E] (cs : List ℤ)
    (hb : ∀ c : Col, Lc cs (fun t => (Cnt Q E t c : ℤ)) 0 = 0) :
    ∀ k c, Lc cs (fun t => (Cnt Q E t c : ℤ)) k = 0 := by
  intro k
  induction k with
  | zero => exact hb
  | succ k ih =>
    intro c
    unfold Lc
    have e : ∀ t ∈ Finset.range cs.length, cs.getD t 0 * (Cnt Q E (k + 1 + t) c : ℤ) =
        ∑ d : Col, if Q d ∧ pairOK c d then cs.getD t 0 * (Cnt Q E (k + t) d : ℤ) else 0 := by
      intro t _
      rw [show k + 1 + t = (k + t) + 1 by omega, Cnt_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro d _
    by_cases h : Q d ∧ pairOK c d
    · simp only [h, and_self, if_true]; exact ih d
    · simp [h]

lemma tot_rec (Q E P0 : Col → Prop) [DecidablePred Q] [DecidablePred E] [DecidablePred P0] (cs : List ℤ)
    (h : ∀ k c, Lc cs (fun t => (Cnt Q E t c : ℤ)) k = 0) (k : ℕ) :
    Lc cs (fun t => ∑ c : Col, if P0 c then (Cnt Q E t c : ℤ) else 0) k = 0 := by
  unfold Lc
  have e : ∀ t ∈ Finset.range cs.length, cs.getD t 0 * (∑ c : Col, if P0 c then (Cnt Q E (k + t) c : ℤ) else 0) =
      ∑ c : Col, if P0 c then cs.getD t 0 * (Cnt Q E (k + t) c : ℤ) else 0 := by
    intro t _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hc : P0 c
  · simp only [hc, if_true]; exact h k c
  · simp [hc]

/-! ### The four chains -/

lemma tabF : ∀ k, k ≤ 13 → ∀ i : Fin 64, (Cnt colOK noR k (cd i) : ℤ) = (TF.getD k []).getD i.val 0 :=
  cnt_tab colOK noR TF 13 (by decide +kernel) (by decide +kernel)

lemma tabR : ∀ k, k ≤ 13 → ∀ i : Fin 64, (Cnt Qr noR k (cd i) : ℤ) = (TR.getD k []).getD i.val 0 :=
  cnt_tab Qr noR TR 13 (by decide +kernel) (by decide +kernel)

lemma tabK : ∀ k, k ≤ 6 → ∀ i : Fin 64, (Cnt colOK (Mid 2) k (cd i) : ℤ) = (TK.getD k []).getD i.val 0 :=
  cnt_tab colOK (Mid 2) TK 6 (by decide +kernel) (by decide +kernel)

lemma tabO : ∀ k, k ≤ 6 → ∀ i : Fin 64, (Cnt colOK (Mid 3) k (cd i) : ℤ) = (TO.getD k []).getD i.val 0 :=
  cnt_tab colOK (Mid 3) TO 6 (by decide +kernel) (by decide +kernel)

def csF : List ℤ := [1, 0, -4, 0, 1]
def csR : List ℤ := [1, 0, -1]
def csK : List ℤ := [-1, 1, 4, -4, -1, 1]

lemma recF : ∀ k c, Lc csF (fun t => (Cnt colOK noR t c : ℤ)) k = 0 := by
  apply cnt_rec
  intro c
  obtain ⟨i, rfl⟩ := cd_bij.2 c
  simp only [Lc, csF, List.length, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [tabF 0 (by norm_num), tabF 1 (by norm_num), tabF 2 (by norm_num), tabF 3 (by norm_num),
    tabF 4 (by norm_num)]
  revert i; decide +kernel

lemma recR : ∀ k c, Lc csR (fun t => (Cnt Qr noR t c : ℤ)) k = 0 := by
  apply cnt_rec
  intro c
  obtain ⟨i, rfl⟩ := cd_bij.2 c
  simp only [Lc, csR, List.length, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [tabR 0 (by norm_num), tabR 1 (by norm_num), tabR 2 (by norm_num)]
  revert i; decide +kernel

lemma recK : ∀ k c, Lc csK (fun t => (Cnt colOK (Mid 2) t c : ℤ)) k = 0 := by
  apply cnt_rec
  intro c
  obtain ⟨i, rfl⟩ := cd_bij.2 c
  simp only [Lc, csK, List.length, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [tabK 0 (by norm_num), tabK 1 (by norm_num), tabK 2 (by norm_num), tabK 3 (by norm_num),
    tabK 4 (by norm_num), tabK 5 (by norm_num)]
  revert i; decide +kernel

lemma recO : ∀ k c, Lc csK (fun t => (Cnt colOK (Mid 3) t c : ℤ)) k = 0 := by
  apply cnt_rec
  intro c
  obtain ⟨i, rfl⟩ := cd_bij.2 c
  simp only [Lc, csK, List.length, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [tabO 0 (by norm_num), tabO 1 (by norm_num), tabO 2 (by norm_num), tabO 3 (by norm_num),
    tabO 4 (by norm_num), tabO 5 (by norm_num)]
  revert i; decide +kernel


/-! ### Assembly -/

def TFt (k : ℕ) : ℤ := ∑ c : Col, if noL c ∧ colOK c then (Cnt colOK noR k c : ℤ) else 0
def TRt (k : ℕ) : ℤ := ∑ c : Col, if noL c ∧ Qr c then (Cnt Qr noR k c : ℤ) else 0
def TKt (k : ℕ) : ℤ := ∑ c : Col, if noL c ∧ colOK c then (Cnt colOK (Mid 2) k c : ℤ) else 0
def TOt (k : ℕ) : ℤ := ∑ c : Col, if noL c ∧ colOK c then (Cnt colOK (Mid 3) k c : ℤ) else 0

lemma card_GN' (Q E P0 : Col → Prop) [DecidablePred Q] [DecidablePred E] [DecidablePred P0]
    (N k : ℕ) (h : N = k + 1) (hN : 0 < N) :
    (((univ : Finset (Fin N → Col)).filter (fun S => P0 (S ⟨0, hN⟩) ∧ GN Q E S)).card : ℤ) =
      ∑ c : Col, if P0 c ∧ Q c then (Cnt Q E k c : ℤ) else 0 := by
  subst h
  have h := card_GN Q E P0 k
  have e : (univ : Finset (Fin (k + 1) → Col)).filter (fun S => P0 (S ⟨0, hN⟩) ∧ GN Q E S) =
      (univ : Finset (Fin (k + 1) → Col)).filter (fun S => P0 (S 0) ∧ GN Q E S) := rfl
  rw [e, h]
  push_cast
  rfl

lemma tau0 : ∀ x : Fin 4, tau 0 x = x := by decide

lemma sym0 {N : ℕ} (S : Fin N → Col) : SymS 0 S := by
  intro j r; simp [tau0]

lemma comp0 (n : ℕ) (hn : 1 ≤ n) :
    (((univ : Finset (Cell n → Cell n)).filter (fun m => IsTiling m ∧ ∀ p, m p = sym 0 (m (sym 0 p)))).card : ℤ) =
      TFt (2 * n - 1) := by
  rw [card_fix_VD, card_fixD_S]
  have e : (univ : Finset (Fin (2 * n) → Col)).filter (fun S => ChainOK S ∧ SymS 0 S) =
      (univ : Finset (Fin (2 * n) → Col)).filter (fun S => noL (S ⟨0, by omega⟩) ∧ GN colOK noR S) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [chain_GN (by omega)]
    exact ⟨fun h => h.1, fun h => ⟨h, sym0 S⟩⟩
  rw [e, card_GN' colOK noR noL (2 * n) (2 * n - 1) (by omega) (by omega)]
  rfl

lemma comp1 (n : ℕ) (hn : 1 ≤ n) :
    (((univ : Finset (Cell n → Cell n)).filter (fun m => IsTiling m ∧ ∀ p, m p = sym 1 (m (sym 1 p)))).card : ℤ) =
      TRt (2 * n - 1) := by
  rw [card_fix_VD, card_fixD_S]
  have e : (univ : Finset (Fin (2 * n) → Col)).filter (fun S => ChainOK S ∧ SymS 1 S) =
      (univ : Finset (Fin (2 * n) → Col)).filter (fun S => noL (S ⟨0, by omega⟩) ∧ GN Qr noR S) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact row_GN (by omega) S
  rw [e, card_GN' Qr noR noL (2 * n) (2 * n - 1) (by omega) (by omega)]
  rfl

lemma comp2 (n : ℕ) (hn : 1 ≤ n) :
    (((univ : Finset (Cell n → Cell n)).filter (fun m => IsTiling m ∧ ∀ p, m p = sym 2 (m (sym 2 p)))).card : ℤ) =
      TKt (n - 1) := by
  rw [card_fix_VD, card_fixD_S, card_half n (by omega) 2 (by decide),
    card_GN' colOK (Mid 2) noL n (n - 1) (by omega) (by omega)]
  rfl

lemma comp3 (n : ℕ) (hn : 1 ≤ n) :
    (((univ : Finset (Cell n → Cell n)).filter (fun m => IsTiling m ∧ ∀ p, m p = sym 3 (m (sym 3 p)))).card : ℤ) =
      TOt (n - 1) := by
  rw [card_fix_VD, card_fixD_S, card_half n (by omega) 3 (by decide),
    card_GN' colOK (Mid 3) noL n (n - 1) (by omega) (by omega)]
  rfl

theorem key (n : ℕ) (hn : 1 ≤ n) :
    (4 * a n : ℤ) = TFt (2 * n - 1) + TRt (2 * n - 1) + TKt (n - 1) + TOt (n - 1) := by
  have h := burnside n
  rw [Fin.sum_univ_four] at h
  have h' : ((4 * a n : ℕ) : ℤ) = _ := congrArg (fun x : ℕ => (x : ℤ)) h
  push_cast at h'
  rw [h', comp0 n hn, comp1 n hn, comp2 n hn, comp3 n hn]

lemma Lc3 (a b c : ℤ) (s : ℕ → ℤ) (k : ℕ) : Lc [a, b, c] s k = a * s k + b * s (k + 1) + c * s (k + 2) := by
  simp [Lc, Finset.sum_range_succ]

lemma Lc5 (a b c d e : ℤ) (s : ℕ → ℤ) (k : ℕ) :
    Lc [a, b, c, d, e] s k = a * s k + b * s (k + 1) + c * s (k + 2) + d * s (k + 3) + e * s (k + 4) := by
  simp [Lc, Finset.sum_range_succ]

lemma Lc6 (a b c d e f : ℤ) (s : ℕ → ℤ) (k : ℕ) :
    Lc [a, b, c, d, e, f] s k = a * s k + b * s (k + 1) + c * s (k + 2) + d * s (k + 3) + e * s (k + 4) +
      f * s (k + 5) := by
  simp [Lc, Finset.sum_range_succ]

lemma rF (k : ℕ) : TFt (k + 4) = 4 * TFt (k + 2) - TFt k := by
  have := tot_rec colOK noR (fun c => noL c ∧ colOK c) csF recF k
  rw [csF, Lc5] at this
  unfold TFt; linarith

lemma rR (k : ℕ) : TRt (k + 2) = TRt k := by
  have := tot_rec Qr noR (fun c => noL c ∧ Qr c) csR recR k
  rw [csR, Lc3] at this
  unfold TRt; linarith

lemma rK (k : ℕ) : TKt (k + 5) = TKt (k + 4) + 4 * TKt (k + 3) - 4 * TKt (k + 2) - TKt (k + 1) + TKt k := by
  have := tot_rec colOK (Mid 2) (fun c => noL c ∧ colOK c) csK recK k
  rw [csK, Lc6] at this
  unfold TKt; linarith

lemma rO (k : ℕ) : TOt (k + 5) = TOt (k + 4) + 4 * TOt (k + 3) - 4 * TOt (k + 2) - TOt (k + 1) + TOt k := by
  have := tot_rec colOK (Mid 3) (fun c => noL c ∧ colOK c) csK recO k
  rw [csK, Lc6] at this
  unfold TOt; linarith

lemma TFt_tab (k : ℕ) (hk : k ≤ 13) : TFt k = ∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TF.getD k []).getD i.val 0 else 0 := by
  unfold TFt; rw [sum_col]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tabF k hk i]

lemma TRt_tab (k : ℕ) (hk : k ≤ 13) : TRt k = ∑ i : Fin 64, if noL (cd i) ∧ Qr (cd i) then (TR.getD k []).getD i.val 0 else 0 := by
  unfold TRt; rw [sum_col]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tabR k hk i]

lemma TKt_tab (k : ℕ) (hk : k ≤ 6) : TKt k = ∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TK.getD k []).getD i.val 0 else 0 := by
  unfold TKt; rw [sum_col]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tabK k hk i]

lemma TOt_tab (k : ℕ) (hk : k ≤ 6) : TOt k = ∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TO.getD k []).getD i.val 0 else 0 := by
  unfold TOt; rw [sum_col]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tabO k hk i]

lemma card0 (k : Fin 4) :
    ((univ : Finset (Cell 0 → Cell 0)).filter (fun m => IsTiling m ∧ ∀ p, m p = sym k (m (sym k p)))).card = 1 := by
  rw [Finset.filter_true_of_mem]
  · simp
  · intro m _
    exact ⟨fun p => absurd p.2.isLt (by omega), fun p => absurd p.2.isLt (by omega)⟩

lemma a0 : a 0 = 1 := by
  have h := burnside 0
  simp only [card0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

lemma av1 : (a 1 : ℤ) = 2 := by
  have hk := key 1 (by norm_num)
  rw [show 2 * 1 - 1 = 1 from rfl, show 1 - 1 = 0 from rfl] at hk
  rw [TFt_tab 1 (by norm_num), TRt_tab 1 (by norm_num), TKt_tab 0 (by norm_num),
    TOt_tab 0 (by norm_num)] at hk
  have h1 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TF.getD 1 []).getD i.val 0 else 0) = 3 := by
    decide +kernel
  have h2 : (∑ i : Fin 64, if noL (cd i) ∧ Qr (cd i) then (TR.getD 1 []).getD i.val 0 else 0) = 1 := by
    decide +kernel
  have h3 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TK.getD 0 []).getD i.val 0 else 0) = 3 := by
    decide +kernel
  have h4 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TO.getD 0 []).getD i.val 0 else 0) = 1 := by
    decide +kernel
  rw [h1, h2, h3, h4] at hk
  linarith

lemma av2 : (a 2 : ℤ) = 5 := by
  have hk := key 2 (by norm_num)
  rw [show 2 * 2 - 1 = 3 from rfl, show 2 - 1 = 1 from rfl] at hk
  rw [TFt_tab 3 (by norm_num), TRt_tab 3 (by norm_num), TKt_tab 1 (by norm_num),
    TOt_tab 1 (by norm_num)] at hk
  have h1 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TF.getD 3 []).getD i.val 0 else 0) = 11 := by
    decide +kernel
  have h2 : (∑ i : Fin 64, if noL (cd i) ∧ Qr (cd i) then (TR.getD 3 []).getD i.val 0 else 0) = 1 := by
    decide +kernel
  have h3 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TK.getD 1 []).getD i.val 0 else 0) = 5 := by
    decide +kernel
  have h4 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TO.getD 1 []).getD i.val 0 else 0) = 3 := by
    decide +kernel
  rw [h1, h2, h3, h4] at hk
  linarith

lemma av3 : (a 3 : ℤ) = 14 := by
  have hk := key 3 (by norm_num)
  rw [show 2 * 3 - 1 = 5 from rfl, show 3 - 1 = 2 from rfl] at hk
  rw [TFt_tab 5 (by norm_num), TRt_tab 5 (by norm_num), TKt_tab 2 (by norm_num),
    TOt_tab 2 (by norm_num)] at hk
  have h1 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TF.getD 5 []).getD i.val 0 else 0) = 41 := by
    decide +kernel
  have h2 : (∑ i : Fin 64, if noL (cd i) ∧ Qr (cd i) then (TR.getD 5 []).getD i.val 0 else 0) = 1 := by
    decide +kernel
  have h3 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TK.getD 2 []).getD i.val 0 else 0) = 11 := by
    decide +kernel
  have h4 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TO.getD 2 []).getD i.val 0 else 0) = 3 := by
    decide +kernel
  rw [h1, h2, h3, h4] at hk
  linarith

lemma av4 : (a 4 : ℤ) = 46 := by
  have hk := key 4 (by norm_num)
  rw [show 2 * 4 - 1 = 7 from rfl, show 4 - 1 = 3 from rfl] at hk
  rw [TFt_tab 7 (by norm_num), TRt_tab 7 (by norm_num), TKt_tab 3 (by norm_num),
    TOt_tab 3 (by norm_num)] at hk
  have h1 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TF.getD 7 []).getD i.val 0 else 0) = 153 := by
    decide +kernel
  have h2 : (∑ i : Fin 64, if noL (cd i) ∧ Qr (cd i) then (TR.getD 7 []).getD i.val 0 else 0) = 1 := by
    decide +kernel
  have h3 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TK.getD 3 []).getD i.val 0 else 0) = 19 := by
    decide +kernel
  have h4 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TO.getD 3 []).getD i.val 0 else 0) = 11 := by
    decide +kernel
  rw [h1, h2, h3, h4] at hk
  linarith

lemma av5 : (a 5 : ℤ) = 156 := by
  have hk := key 5 (by norm_num)
  rw [show 2 * 5 - 1 = 9 from rfl, show 5 - 1 = 4 from rfl] at hk
  rw [TFt_tab 9 (by norm_num), TRt_tab 9 (by norm_num), TKt_tab 4 (by norm_num),
    TOt_tab 4 (by norm_num)] at hk
  have h1 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TF.getD 9 []).getD i.val 0 else 0) = 571 := by
    decide +kernel
  have h2 : (∑ i : Fin 64, if noL (cd i) ∧ Qr (cd i) then (TR.getD 9 []).getD i.val 0 else 0) = 1 := by
    decide +kernel
  have h3 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TK.getD 4 []).getD i.val 0 else 0) = 41 := by
    decide +kernel
  have h4 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TO.getD 4 []).getD i.val 0 else 0) = 11 := by
    decide +kernel
  rw [h1, h2, h3, h4] at hk
  linarith

lemma av6 : (a 6 : ℤ) = 561 := by
  have hk := key 6 (by norm_num)
  rw [show 2 * 6 - 1 = 11 from rfl, show 6 - 1 = 5 from rfl] at hk
  rw [TFt_tab 11 (by norm_num), TRt_tab 11 (by norm_num), TKt_tab 5 (by norm_num),
    TOt_tab 5 (by norm_num)] at hk
  have h1 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TF.getD 11 []).getD i.val 0 else 0) = 2131 := by
    decide +kernel
  have h2 : (∑ i : Fin 64, if noL (cd i) ∧ Qr (cd i) then (TR.getD 11 []).getD i.val 0 else 0) = 1 := by
    decide +kernel
  have h3 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TK.getD 5 []).getD i.val 0 else 0) = 71 := by
    decide +kernel
  have h4 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TO.getD 5 []).getD i.val 0 else 0) = 41 := by
    decide +kernel
  rw [h1, h2, h3, h4] at hk
  linarith

lemma av7 : (a 7 : ℤ) = 2037 := by
  have hk := key 7 (by norm_num)
  rw [show 2 * 7 - 1 = 13 from rfl, show 7 - 1 = 6 from rfl] at hk
  rw [TFt_tab 13 (by norm_num), TRt_tab 13 (by norm_num), TKt_tab 6 (by norm_num),
    TOt_tab 6 (by norm_num)] at hk
  have h1 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TF.getD 13 []).getD i.val 0 else 0) = 7953 := by
    decide +kernel
  have h2 : (∑ i : Fin 64, if noL (cd i) ∧ Qr (cd i) then (TR.getD 13 []).getD i.val 0 else 0) = 1 := by
    decide +kernel
  have h3 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TK.getD 6 []).getD i.val 0 else 0) = 153 := by
    decide +kernel
  have h4 : (∑ i : Fin 64, if noL (cd i) ∧ colOK (cd i) then (TO.getD 6 []).getD i.val 0 else 0) = 41 := by
    decide +kernel
  rw [h1, h2, h3, h4] at hk
  linarith

theorem arec (m : ℕ) : (a (m + 8) : ℤ) = 5 * a (m + 7) - a (m + 6) - 19 * a (m + 5) + 19 * a (m + 4) + a (m + 3) -
    5 * a (m + 2) + a (m + 1) := by
  have k0 : (4 * a (m + 1) : ℤ) = TFt (2 * m + 1) + TRt (2 * m + 1) + TKt m + TOt m := by
    have := key (m + 1) (by omega)
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show m + 1 - 1 = m + 0 by omega] at this
    exact this
  have k1 : (4 * a (m + 2) : ℤ) = TFt (2 * m + 3) + TRt (2 * m + 3) + TKt (m + 1) + TOt (m + 1) := by
    have := key (m + 2) (by omega)
    rw [show 2 * (m + 2) - 1 = 2 * m + 3 by omega, show m + 2 - 1 = m + 1 by omega] at this
    exact this
  have k2 : (4 * a (m + 3) : ℤ) = TFt (2 * m + 5) + TRt (2 * m + 5) + TKt (m + 2) + TOt (m + 2) := by
    have := key (m + 3) (by omega)
    rw [show 2 * (m + 3) - 1 = 2 * m + 5 by omega, show m + 3 - 1 = m + 2 by omega] at this
    exact this
  have k3 : (4 * a (m + 4) : ℤ) = TFt (2 * m + 7) + TRt (2 * m + 7) + TKt (m + 3) + TOt (m + 3) := by
    have := key (m + 4) (by omega)
    rw [show 2 * (m + 4) - 1 = 2 * m + 7 by omega, show m + 4 - 1 = m + 3 by omega] at this
    exact this
  have k4 : (4 * a (m + 5) : ℤ) = TFt (2 * m + 9) + TRt (2 * m + 9) + TKt (m + 4) + TOt (m + 4) := by
    have := key (m + 5) (by omega)
    rw [show 2 * (m + 5) - 1 = 2 * m + 9 by omega, show m + 5 - 1 = m + 4 by omega] at this
    exact this
  have k5 : (4 * a (m + 6) : ℤ) = TFt (2 * m + 11) + TRt (2 * m + 11) + TKt (m + 5) + TOt (m + 5) := by
    have := key (m + 6) (by omega)
    rw [show 2 * (m + 6) - 1 = 2 * m + 11 by omega, show m + 6 - 1 = m + 5 by omega] at this
    exact this
  have k6 : (4 * a (m + 7) : ℤ) = TFt (2 * m + 13) + TRt (2 * m + 13) + TKt (m + 6) + TOt (m + 6) := by
    have := key (m + 7) (by omega)
    rw [show 2 * (m + 7) - 1 = 2 * m + 13 by omega, show m + 7 - 1 = m + 6 by omega] at this
    exact this
  have k7 : (4 * a (m + 8) : ℤ) = TFt (2 * m + 15) + TRt (2 * m + 15) + TKt (m + 7) + TOt (m + 7) := by
    have := key (m + 8) (by omega)
    rw [show 2 * (m + 8) - 1 = 2 * m + 15 by omega, show m + 8 - 1 = m + 7 by omega] at this
    exact this
  have f0 : TFt (2 * m + 5) = 4 * TFt (2 * m + 3) - TFt (2 * m + 1) := rF (2 * m + 1)
  have f1 : TFt (2 * m + 7) = 4 * TFt (2 * m + 5) - TFt (2 * m + 3) := rF (2 * m + 3)
  have f2 : TFt (2 * m + 9) = 4 * TFt (2 * m + 7) - TFt (2 * m + 5) := rF (2 * m + 5)
  have f3 : TFt (2 * m + 11) = 4 * TFt (2 * m + 9) - TFt (2 * m + 7) := rF (2 * m + 7)
  have f4 : TFt (2 * m + 13) = 4 * TFt (2 * m + 11) - TFt (2 * m + 9) := rF (2 * m + 9)
  have f5 : TFt (2 * m + 15) = 4 * TFt (2 * m + 13) - TFt (2 * m + 11) := rF (2 * m + 11)
  have r0 : TRt (2 * m + 3) = TRt (2 * m + 1) := rR (2 * m + 1)
  have r1 : TRt (2 * m + 5) = TRt (2 * m + 3) := rR (2 * m + 3)
  have r2 : TRt (2 * m + 7) = TRt (2 * m + 5) := rR (2 * m + 5)
  have r3 : TRt (2 * m + 9) = TRt (2 * m + 7) := rR (2 * m + 7)
  have r4 : TRt (2 * m + 11) = TRt (2 * m + 9) := rR (2 * m + 9)
  have r5 : TRt (2 * m + 13) = TRt (2 * m + 11) := rR (2 * m + 11)
  have r6 : TRt (2 * m + 15) = TRt (2 * m + 13) := rR (2 * m + 13)
  have g0 : TKt (m + 5) = TKt (m + 4) + 4 * TKt (m + 3) - 4 * TKt (m + 2) - TKt (m + 1) + TKt m := rK m
  have o0 : TOt (m + 5) = TOt (m + 4) + 4 * TOt (m + 3) - 4 * TOt (m + 2) - TOt (m + 1) + TOt m := rO m
  have g1 : TKt (m + 6) = TKt (m + 5) + 4 * TKt (m + 4) - 4 * TKt (m + 3) - TKt (m + 2) + TKt (m + 1) := rK (m + 1)
  have o1 : TOt (m + 6) = TOt (m + 5) + 4 * TOt (m + 4) - 4 * TOt (m + 3) - TOt (m + 2) + TOt (m + 1) := rO (m + 1)
  have g2 : TKt (m + 7) = TKt (m + 6) + 4 * TKt (m + 5) - 4 * TKt (m + 4) - TKt (m + 3) + TKt (m + 2) := rK (m + 2)
  have o2 : TOt (m + 7) = TOt (m + 6) + 4 * TOt (m + 5) - 4 * TOt (m + 4) - TOt (m + 3) + TOt (m + 2) := rO (m + 2)
  have h4 : (4 : ℤ) * (a (m + 8) - (5 * a (m + 7) - a (m + 6) - 19 * a (m + 5) + 19 * a (m + 4) + a (m + 3) -
      5 * a (m + 2) + a (m + 1))) = 0 := by
    linear_combination (-1) * k0 + (5) * k1 + (-1) * k2 + (-19) * k3 + (19) * k4 + (1) * k5 + (-5) * k6 + (1) * k7 + (-1) * f0 + (1) * f1 + (4) * f2 + (-4) * f3 + (-1) * f4 + (1) * f5 + (1) * r0 + (-4) * r1 + (-3) * r2 + (16) * r3 + (-3) * r4 + (-4) * r5 + (1) * r6 + (1) * g0 + (-4) * g1 + (1) * g2 + (1) * o0 + (-4) * o1 + (1) * o2
  linarith


theorem recurrence (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 5 * a (n - 1) - a (n - 2) - 19 * a (n - 3) + 19 * a (n - 4) + a (n - 5) -
      5 * a (n - 6) + a (n - 7) := by
  rcases Nat.lt_or_ge n 8 with h | h
  · obtain rfl : n = 7 := by omega
    rw [show 7 - 1 = 6 from rfl, show 7 - 2 = 5 from rfl, show 7 - 3 = 4 from rfl, show 7 - 4 = 3 from rfl,
      show 7 - 5 = 2 from rfl, show 7 - 6 = 1 from rfl, show 7 - 7 = 0 from rfl,
      av7, av6, av5, av4, av3, av2, av1, a0]
    norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    rw [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega,
      show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega,
      show m + 8 - 7 = m + 1 by omega]
    exact arec m

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (X ^ 2 - 4 * X + 1) * (X ^ 4 - 4 * X ^ 2 + 1)) =
    -1 + 3 * X + 4 * X ^ 2 - 10 * X ^ 3 + 4 * X ^ 5 - X ^ 6 := by
  have v0 : (a 0 : ℤ) = 1 := by rw [a0]; rfl
  have v1 : (a 1 : ℤ) = 2 := av1
  have v2 : (a 2 : ℤ) = 5 := av2
  have v3 : (a 3 : ℤ) = 14 := av3
  have v4 : (a 4 : ℤ) = 46 := av4
  have v5 : (a 5 : ℤ) = 156 := av5
  have v6 : (a 6 : ℤ) = 561 := av6
  set A : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ)) with hA
  have hD : A * ((X - 1) * (X ^ 2 - 4 * X + 1) * (X ^ 4 - 4 * X ^ 2 + 1)) =
      A * X ^ 7 - PowerSeries.C (5 : ℤ) * (A * X ^ 6) + A * X ^ 5 + PowerSeries.C (19 : ℤ) * (A * X ^ 4) -
        PowerSeries.C (19 : ℤ) * (A * X ^ 3) - A * X ^ 2 + PowerSeries.C (5 : ℤ) * (A * X ^ 1) - A := by
    simp only [map_ofNat]; ring
  have hN : (-1 + 3 * X + 4 * X ^ 2 - 10 * X ^ 3 + 4 * X ^ 5 - X ^ 6 : PowerSeries ℤ) =
      -PowerSeries.C (1 : ℤ) * X ^ 0 + PowerSeries.C (3 : ℤ) * X ^ 1 + PowerSeries.C (4 : ℤ) * X ^ 2 -
        PowerSeries.C (10 : ℤ) * X ^ 3 + PowerSeries.C (4 : ℤ) * X ^ 5 - PowerSeries.C (1 : ℤ) * X ^ 6 := by
    simp only [map_ofNat, map_one]; ring
  rw [hD, hN]
  ext k
  simp only [map_sub, map_add, map_neg, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk, coeff_C]
  rcases Nat.lt_or_ge k 7 with h | h
  · interval_cases k <;> norm_num only [v0, v1, v2, v3, v4, v5, v6, ite_true, ite_false]
  · have r := recurrence k (by omega)
    simp only [show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega, show 4 ≤ k by omega,
      show 5 ≤ k by omega, show 6 ≤ k by omega, show 7 ≤ k by omega, Nat.zero_le, if_true, Nat.sub_zero,
      show k ≠ 0 by omega, show k - 1 ≠ 0 by omega, show k - 2 ≠ 0 by omega, show k - 3 ≠ 0 by omega,
      show k - 5 ≠ 0 by omega, show k - 6 ≠ 0 by omega, if_false]
    linear_combination -r

theorem result : type_of% @OMA.S_oeis_a232622.main := ⟨gf, recurrence⟩

end OMA.Helpers_a232622

theorem OMA.solution : type_of% @OMA.S_oeis_a232622.main := OMA.Helpers_a232622.result
