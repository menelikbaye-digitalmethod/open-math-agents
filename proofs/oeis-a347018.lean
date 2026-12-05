import OMAStatements.S_oeis_a347018
import Mathlib

/-!
Proof of the recurrence for A347018. Reversal is an involution on the language, so
2 a(k+3) = |L_k| + (number of palindromes in L_k). Both counts are driven by the same
automaton whose state is the last five letters of the left context (window of length six,
the longest forbidden factor), palindromes being grown from the middle outward. The order-15
recurrence is checked on the state vectors for the first one (resp. two) steps and then
propagated through the linear transition.
-/

namespace OMA.P_oeis_a347018
open OMA.S_oeis_a347018

/-! ## Words -/

@[simp] lemma prepend_apply (b : Bool) (l : List Bool) : prepend b l = b :: l := rfl

lemma mem_words (k : ℕ) (w : List Bool) : w ∈ words k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [words, List.length_eq_zero_iff]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

lemma card_succ (k : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((words (k + 1)).filter P).card =
      ((words k).filter (fun w => P (false :: w))).card +
        ((words k).filter (fun w => P (true :: w))).card := by
  rw [words, Finset.filter_union, Finset.card_union_of_disjoint]
  · rw [Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map]
    rfl
  · apply Finset.disjoint_filter_filter
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_map, prepend_apply] at hx hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨c, _, h⟩ := hy
    simp at h

lemma card_zero (P : List Bool → Prop) [DecidablePred P] :
    ((words 0).filter P).card = if P [] then 1 else 0 := by
  simp only [words, Finset.filter_singleton]
  split_ifs <;> simp

/-! ## Forbidden factors -/

def pats : List (List Bool) :=
  [[false, true, false, true], [true, false, true, false], [true, false, true, true, false, true]]

def bad (y : List Bool) : Prop := ∃ p ∈ pats, p <:+: y

instance : DecidablePred bad := fun y => by unfold bad; infer_instance

def pre6 (v : List Bool) : Prop := ∃ p ∈ pats, p <+: v

instance : DecidablePred pre6 := fun y => by unfold pre6; infer_instance

lemma valid_iff (w : List Bool) : valid w ↔ ¬ bad ([false] ++ w ++ [false]) := by
  simp only [valid, bad, pats, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, not_or]

lemma bad_reverse (l : List Bool) : bad l.reverse ↔ bad l := by
  have h : ∀ p : List Bool, p <:+: l.reverse ↔ p.reverse <:+: l := fun p => by
    rw [← List.reverse_infix, List.reverse_reverse]
  simp only [bad, pats, h, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  tauto

lemma pats_len : ∀ p ∈ pats, p.length ≤ 6 := by decide

lemma bad_cons_long (v rest : List Bool) (hv : v.length = 6) :
    bad (v ++ rest) ↔ pre6 v ∨ bad (v.tail ++ rest) := by
  obtain _ | ⟨x, v'⟩ := v
  · simp at hv
  simp only [List.cons_append, List.tail_cons, bad, pre6, List.infix_cons_iff]
  have hp : ∀ p ∈ pats, (p <+: x :: (v' ++ rest) ↔ p <+: x :: v') := by
    intro p hp
    have hl := pats_len p hp
    rw [List.prefix_iff_eq_take, List.prefix_iff_eq_take, ← List.cons_append,
      List.take_append_of_le_length (by simp only [List.length_cons] at hv ⊢; omega)]
  constructor
  · rintro ⟨p, hp', h | h⟩
    · exact Or.inl ⟨p, hp', (hp p hp').1 h⟩
    · exact Or.inr ⟨p, hp', h⟩
  · rintro (⟨p, hp', h⟩ | ⟨p, hp', h⟩)
    · exact ⟨p, hp', Or.inl ((hp p hp').2 h)⟩
    · exact ⟨p, hp', Or.inr h⟩

/-! ## The automaton -/

def nxt (u : List Bool) (b : Bool) : List Bool :=
  if (u ++ [b]).length = 6 then (u ++ [b]).tail else u ++ [b]

def cf (u : List Bool) (b : Bool) : ℕ :=
  if (u ++ [b]).length = 6 ∧ pre6 (u ++ [b]) then 0 else 1

/-- count with left context `u`, right context `[false]` -/
def cntA (k : ℕ) (u : List Bool) : ℕ :=
  ((words k).filter (fun w => ¬ bad (u ++ w ++ [false]))).card

/-- palindromic count with left context `u` and mirrored right context -/
def cntQ (j : ℕ) (m u : List Bool) : ℕ :=
  ((words j).filter (fun h => ¬ bad (u ++ (h ++ m ++ h.reverse) ++ u.reverse))).card

lemma step_gen (k : ℕ) (u : List Bool) (hu : u.length ≤ 5) (b : Bool)
    (G : List Bool → List Bool → List Bool)
    (hG : ∀ v w, v.length = 6 → (bad (v ++ G v w) ↔ pre6 v ∨ bad (v.tail ++ G v.tail w))) :
    ((words k).filter (fun w => ¬ bad ((u ++ [b]) ++ G (u ++ [b]) w))).card =
      cf u b * ((words k).filter (fun w => ¬ bad (nxt u b ++ G (nxt u b) w))).card := by
  unfold cf nxt
  by_cases h6 : (u ++ [b]).length = 6
  · rw [if_pos h6]
    by_cases hp : pre6 (u ++ [b])
    · rw [if_pos ⟨h6, hp⟩, zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _
      simp only [not_not]
      exact (hG _ w h6).2 (Or.inl hp)
    · rw [if_neg (fun h => hp h.2), one_mul]
      congr 1
      apply Finset.filter_congr
      intro w _
      rw [hG _ w h6]
      simp [hp]
  · rw [if_neg h6, if_neg (fun h => h6 h.1), one_mul]

lemma stepA (k : ℕ) (u : List Bool) (hu : u.length ≤ 5) :
    cntA (k + 1) u = cf u false * cntA k (nxt u false) + cf u true * cntA k (nxt u true) := by
  have hG : ∀ v w : List Bool, v.length = 6 →
      (bad (v ++ (w ++ [false])) ↔ pre6 v ∨ bad (v.tail ++ (w ++ [false]))) :=
    fun v w hv => bad_cons_long v _ hv
  have key : ∀ b : Bool, ((words k).filter (fun w => ¬ bad (u ++ b :: w ++ [false]))).card =
      cf u b * cntA k (nxt u b) := by
    intro b
    have h := step_gen k u hu b (fun _ w => w ++ [false]) hG
    unfold cntA
    refine (Eq.trans ?_ h).trans ?_
    · congr 1; apply Finset.filter_congr; intro w _; simp
    · congr 2; apply Finset.filter_congr; intro w _; simp
  unfold cntA
  rw [card_succ, key false, key true]
  rfl

lemma stepQ (j : ℕ) (m u : List Bool) (hm : m.reverse = m) (hu : u.length ≤ 5) :
    cntQ (j + 1) m u = cf u false * cntQ j m (nxt u false) + cf u true * cntQ j m (nxt u true) := by
  unfold cntQ
  rw [card_succ]
  have hG : ∀ v h : List Bool, v.length = 6 →
      (bad (v ++ ((h ++ m ++ h.reverse) ++ v.reverse)) ↔
        pre6 v ∨ bad (v.tail ++ ((h ++ m ++ h.reverse) ++ v.tail.reverse))) := by
    intro v h hv
    obtain _ | ⟨x, v'⟩ := v
    · simp at hv
    simp only [List.tail_cons]
    rw [bad_cons_long _ _ hv]
    simp only [List.tail_cons]
    have hv' : (x :: v').length = 6 := hv
    have : bad (v' ++ (h ++ m ++ h.reverse ++ (x :: v').reverse)) ↔
        bad ((x :: v') ++ (h ++ m ++ h.reverse ++ v'.reverse)) := by
      rw [← bad_reverse]
      congr! 1
      simp [hm, List.append_assoc]
    rw [this, bad_cons_long _ _ hv']
    simp only [List.tail_cons]
    tauto
  have key : ∀ b : Bool, ((words j).filter
      (fun h => ¬ bad (u ++ (b :: h ++ m ++ (b :: h).reverse) ++ u.reverse))).card =
      cf u b * cntQ j m (nxt u b) := by
    intro b
    have h := step_gen j u hu b (fun v h => (h ++ m ++ h.reverse) ++ v.reverse) hG
    unfold cntQ
    refine (Eq.trans ?_ h).trans ?_
    · congr 1; apply Finset.filter_congr; intro w _; simp
    · congr 2; apply Finset.filter_congr; intro w _; simp
  rw [key false, key true]
  rfl

/-! ## Tables -/

def St : List (List Bool) := [[false], [false,false], [false,true], [false,false,false], [false,false,true], [false,true,false], [false,true,true], [false,false,false,false], [false,false,false,true], [false,false,true,false], [false,false,true,true], [false,true,false,false], [false,true,false,true], [false,true,true,false], [false,true,true,true], [false,false,false,false,false], [false,false,false,false,true], [false,false,false,true,false], [false,false,false,true,true], [false,false,true,false,false], [false,false,true,false,true], [false,false,true,true,false], [false,false,true,true,true], [false,true,false,false,false], [false,true,false,false,true], [false,true,false,true,false], [false,true,false,true,true], [false,true,true,false,false], [false,true,true,false,true], [false,true,true,true,false], [false,true,true,true,true], [true,false,false,false,false], [true,false,false,false,true], [true,false,false,true,false], [true,false,false,true,true], [true,false,true,false,false], [true,false,true,false,true], [true,false,true,true,false], [true,false,true,true,true], [true,true,false,false,false], [true,true,false,false,true], [true,true,false,true,false], [true,true,false,true,true], [true,true,true,false,false], [true,true,true,false,true], [true,true,true,true,false], [true,true,true,true,true]]

def tabA : List (List ℕ) := [
  [1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,0,1,1,1,1,0,0,1,0,1,1,1,1,1,1,0,0,1,1,1,1,0,1,1,0,1,1],
  [2,2,2,2,2,1,2,2,2,1,2,2,0,1,2,2,2,1,2,2,0,1,2,2,2,0,0,2,1,1,2,2,2,1,2,0,0,1,2,2,2,0,2,2,1,1,2],
  [4,4,3,4,3,2,3,4,3,2,3,4,0,3,3,4,3,2,3,4,0,3,3,4,3,0,0,4,2,3,3,4,3,2,3,0,0,2,3,4,3,0,3,4,2,3,3],
  [7,7,5,7,5,4,6,7,5,4,6,7,0,6,6,7,5,4,6,7,0,6,6,7,5,0,0,7,3,6,6,7,5,4,6,0,0,4,6,7,5,0,5,7,3,6,6],
  [12,12,10,12,10,7,12,12,10,7,12,12,0,10,12,12,10,7,12,12,0,10,12,12,10,0,0,12,5,10,12,12,10,7,12,0,0,7,12,12,10,0,10,12,5,10,12],
  [22,22,19,22,19,12,22,22,19,12,22,22,0,17,22,22,19,12,22,22,0,17,22,22,19,0,0,22,10,17,22,22,19,12,22,0,0,12,22,22,19,0,19,22,10,17,22],
  [41,41,34,41,34,22,39,41,34,22,39,41,0,32,39,41,34,22,39,41,0,32,39,41,34,0,0,41,19,32,39,41,34,22,39,0,0,22,39,41,34,0,34,41,19,32,39],
  [75,75,61,75,61,41,71,75,61,41,71,75,0,60,71,75,61,41,71,75,0,60,71,75,61,0,0,75,34,60,71,75,61,41,71,0,0,41,71,75,61,0,61,75,34,60,71],
  [136,136,112,136,112,75,131,136,112,75,131,136,0,109,131,136,112,75,131,136,0,109,131,136,112,0,0,136,61,109,131,136,112,75,131,0,0,75,131,136,112,0,112,136,61,109,131],
  [248,248,206,248,206,136,240,248,206,136,240,248,0,197,240,248,206,136,240,248,0,197,240,248,206,0,0,248,112,197,240,248,206,136,240,0,0,136,240,248,206,0,206,248,112,197,240],
  [454,454,376,454,376,248,437,454,376,248,437,454,0,360,437,454,376,248,437,454,0,360,437,454,376,0,0,454,206,360,437,454,376,248,437,0,0,248,437,454,376,0,376,454,206,360,437],
  [830,830,685,830,685,454,797,830,685,454,797,830,0,660,797,830,685,454,797,830,0,660,797,830,685,0,0,830,376,660,797,830,685,454,797,0,0,454,797,830,685,0,685,830,376,660,797],
  [1515,1515,1251,1515,1251,830,1457,1515,1251,830,1457,1515,0,1206,1457,1515,1251,830,1457,1515,0,1206,1457,1515,1251,0,0,1515,685,1206,1457,1515,1251,830,1457,0,0,830,1457,1515,1251,0,1251,1515,685,1206,1457],
  [2766,2766,2287,2766,2287,1515,2663,2766,2287,1515,2663,2766,0,2200,2663,2766,2287,1515,2663,2766,0,2200,2663,2766,2287,0,0,2766,1251,2200,2663,2766,2287,1515,2663,0,0,1515,2663,2766,2287,0,2287,2766,1251,2200,2663],
  [5053,5053,4178,5053,4178,2766,4863,5053,4178,2766,4863,5053,0,4017,4863,5053,4178,2766,4863,5053,0,4017,4863,5053,4178,0,0,5053,2287,4017,4863,5053,4178,2766,4863,0,0,2766,4863,5053,4178,0,4178,5053,2287,4017,4863],
  [9231,9231,7629,9231,7629,5053,8880,9231,7629,5053,8880,9231,0,7340,8880,9231,7629,5053,8880,9231,0,7340,8880,9231,7629,0,0,9231,4178,7340,8880,9231,7629,5053,8880,0,0,5053,8880,9231,7629,0,7629,9231,4178,7340,8880]]

def tabQ0 : List (List ℕ) := [
  [1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,0,1,1,1,1,0,0,1,0,1,1,1,1,1,1,0,0,1,1,1,1,0,1,1,0,1,1],
  [2,2,2,2,2,1,2,2,2,1,2,2,0,1,2,2,2,1,2,2,0,1,2,2,2,0,0,2,1,1,2,2,2,1,2,0,0,1,2,2,2,0,2,2,1,1,2],
  [4,4,3,4,3,2,3,4,3,2,3,4,0,3,3,4,3,2,3,4,0,3,3,4,3,0,0,4,2,3,3,4,3,2,3,0,0,2,3,4,3,0,3,4,2,3,3],
  [7,7,5,7,5,4,6,7,5,4,6,7,0,6,6,7,5,4,6,7,0,6,6,7,5,0,0,7,3,6,6,7,5,4,6,0,0,4,6,7,5,0,5,7,3,6,6],
  [12,12,10,12,10,7,12,12,10,7,12,12,0,10,12,12,10,7,12,12,0,10,12,12,10,0,0,12,5,10,12,12,10,7,12,0,0,7,12,12,10,0,10,12,5,10,12],
  [22,22,19,22,19,12,22,22,19,12,22,22,0,17,22,22,19,12,22,22,0,17,22,22,19,0,0,22,10,17,22,22,19,12,22,0,0,12,22,22,19,0,19,22,10,17,22],
  [41,41,34,41,34,22,39,41,34,22,39,41,0,32,39,41,34,22,39,41,0,32,39,41,34,0,0,41,19,32,39,41,34,22,39,0,0,22,39,41,34,0,34,41,19,32,39],
  [75,75,61,75,61,41,71,75,61,41,71,75,0,60,71,75,61,41,71,75,0,60,71,75,61,0,0,75,34,60,71,75,61,41,71,0,0,41,71,75,61,0,61,75,34,60,71],
  [136,136,112,136,112,75,131,136,112,75,131,136,0,109,131,136,112,75,131,136,0,109,131,136,112,0,0,136,61,109,131,136,112,75,131,0,0,75,131,136,112,0,112,136,61,109,131]]

def tabQF : List (List ℕ) := [
  [1,1,0,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,0,0,1,0,1,1,1,0,1,1,0,0,1,1,1,0,0,0,1,0,1,1],
  [1,1,2,1,2,1,2,1,2,1,2,1,0,1,2,1,2,1,2,1,0,1,2,1,2,0,0,1,0,1,2,1,2,1,2,0,0,1,2,1,2,0,2,1,0,1,2],
  [3,3,3,3,3,1,3,3,3,1,3,3,0,1,3,3,3,1,3,3,0,1,3,3,3,0,0,3,2,1,3,3,3,1,3,0,0,1,3,3,3,0,3,3,2,1,3],
  [6,6,4,6,4,3,4,6,4,3,4,6,0,5,4,6,4,3,4,6,0,5,4,6,4,0,0,6,3,5,4,6,4,3,4,0,0,3,4,6,4,0,4,6,3,5,4],
  [10,10,7,10,7,6,9,10,7,6,9,10,0,9,9,10,7,6,9,10,0,9,9,10,7,0,0,10,4,9,9,10,7,6,9,0,0,6,9,10,7,0,7,10,4,9,9],
  [17,17,15,17,15,10,18,17,15,10,18,17,0,14,18,17,15,10,18,17,0,14,18,17,15,0,0,17,7,14,18,17,15,10,18,0,0,10,18,17,15,0,15,17,7,14,18],
  [32,32,28,32,28,17,32,32,28,17,32,32,0,24,32,32,28,17,32,32,0,24,32,32,28,0,0,32,15,24,32,32,28,17,32,0,0,17,32,32,28,0,28,32,15,24,32],
  [60,60,49,60,49,32,56,60,49,32,56,60,0,47,56,60,49,32,56,60,0,47,56,60,49,0,0,60,28,47,56,60,49,32,56,0,0,32,56,60,49,0,49,60,28,47,56],
  [109,109,88,109,88,60,103,109,88,60,103,109,0,88,103,109,88,60,103,109,0,88,103,109,88,0,0,109,49,88,103,109,88,60,103,0,0,60,103,109,88,0,88,109,49,88,103]]

def tabQT : List (List ℕ) := [
  [1,1,1,1,1,0,1,1,1,0,1,1,0,0,1,1,1,0,1,1,0,0,1,1,1,0,0,1,1,0,1,1,1,0,1,0,0,0,1,1,1,0,1,1,1,0,1],
  [2,2,1,2,1,1,1,2,1,1,1,2,0,2,1,2,1,1,1,2,0,2,1,2,1,0,0,2,1,2,1,2,1,1,1,0,0,1,1,2,1,0,1,2,1,2,1],
  [3,3,2,3,2,2,3,3,2,2,3,3,0,3,3,3,2,2,3,3,0,3,3,3,2,0,0,3,1,3,3,3,2,2,3,0,0,2,3,3,2,0,2,3,1,3,3],
  [5,5,5,5,5,3,6,5,5,3,6,5,0,4,6,5,5,3,6,5,0,4,6,5,5,0,0,5,2,4,6,5,5,3,6,0,0,3,6,5,5,0,5,5,2,4,6],
  [10,10,9,10,9,5,10,10,9,5,10,10,0,7,10,10,9,5,10,10,0,7,10,10,9,0,0,10,5,7,10,10,9,5,10,0,0,5,10,10,9,0,9,10,5,7,10],
  [19,19,15,19,15,10,17,19,15,10,17,19,0,15,17,19,15,10,17,19,0,15,17,19,15,0,0,19,9,15,17,19,15,10,17,0,0,10,17,19,15,0,15,19,9,15,17],
  [34,34,27,34,27,19,32,34,27,19,32,34,0,28,32,34,27,19,32,34,0,28,32,34,27,0,0,34,15,28,32,34,27,19,32,0,0,19,32,34,27,0,27,34,15,28,32],
  [61,61,51,61,51,34,60,61,51,34,60,61,0,49,60,61,51,34,60,61,0,49,60,61,51,0,0,61,27,49,60,61,51,34,60,0,0,34,60,61,51,0,51,61,27,49,60],
  [112,112,94,112,94,61,109,112,94,61,109,112,0,88,109,112,94,61,109,112,0,88,109,112,94,0,0,112,51,88,109,112,94,61,109,0,0,61,109,112,94,0,94,112,51,88,109]]



def look (t : List (List ℕ)) (k : ℕ) (u : List Bool) : ℕ := (t.getD k []).getD (St.idxOf u) 0

lemma St_len : ∀ u ∈ St, u.length ≤ 5 := by decide +kernel

lemma St_closed : ∀ u ∈ St, nxt u false ∈ St ∧ nxt u true ∈ St := by decide +kernel

lemma tabA_base : ∀ u ∈ St, look tabA 0 u = if bad (u ++ [false]) then 0 else 1 := by
  decide +kernel

lemma tabA_step : ∀ k < 15, ∀ u ∈ St, look tabA (k + 1) u =
    cf u false * look tabA k (nxt u false) + cf u true * look tabA k (nxt u true) := by
  decide +kernel

lemma tabQ_base : ∀ u ∈ St,
    look tabQ0 0 u = (if bad (u ++ ([] ++ [] ++ []) ++ u.reverse) then 0 else 1) ∧
    look tabQF 0 u = (if bad (u ++ ([] ++ [false] ++ []) ++ u.reverse) then 0 else 1) ∧
    look tabQT 0 u = (if bad (u ++ ([] ++ [true] ++ []) ++ u.reverse) then 0 else 1) := by
  decide +kernel

lemma tabQ_step : ∀ k < 8, ∀ u ∈ St,
    look tabQ0 (k + 1) u =
      cf u false * look tabQ0 k (nxt u false) + cf u true * look tabQ0 k (nxt u true) ∧
    look tabQF (k + 1) u =
      cf u false * look tabQF k (nxt u false) + cf u true * look tabQF k (nxt u true) ∧
    look tabQT (k + 1) u =
      cf u false * look tabQT k (nxt u false) + cf u true * look tabQT k (nxt u true) := by
  decide +kernel

lemma cntA_tab : ∀ k ≤ 15, ∀ u ∈ St, cntA k u = look tabA k u := by
  intro k
  induction k with
  | zero =>
    intro _ u hu
    rw [tabA_base u hu, cntA, card_zero]
    simp
  | succ k ih =>
    intro hk u hu
    rw [stepA k u (St_len u hu), tabA_step k (by omega) u hu,
      ih (by omega) _ (St_closed u hu).1, ih (by omega) _ (St_closed u hu).2]

lemma cntQ_tab : ∀ k ≤ 8, ∀ u ∈ St, cntQ k [] u = look tabQ0 k u ∧
    cntQ k [false] u = look tabQF k u ∧ cntQ k [true] u = look tabQT k u := by
  intro k
  induction k with
  | zero =>
    intro _ u hu
    obtain ⟨h1, h2, h3⟩ := tabQ_base u hu
    simp only [cntQ, card_zero, List.reverse_nil]
    rw [h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp_all
  | succ k ih =>
    intro hk u hu
    obtain ⟨h1, h2, h3⟩ := tabQ_step k (by omega) u hu
    obtain ⟨a1, a2, a3⟩ := ih (by omega) _ (St_closed u hu).1
    obtain ⟨b1, b2, b3⟩ := ih (by omega) _ (St_closed u hu).2
    have l := St_len u hu
    refine ⟨?_, ?_, ?_⟩
    · rw [stepQ k _ u rfl l, h1, a1, b1]
    · rw [stepQ k _ u rfl l, h2, a2, b2]
    · rw [stepQ k _ u rfl l, h3, a3, b3]

/-! ## Recurrence propagation -/

def rc (i : ℕ) : ℤ := [2, 1, -3, 2, -1, -2, 1, 3, -4, -1, 2, -2, 2, 1, -1].getD i 0

def Rop (f : ℕ → ℤ) (k : ℕ) : ℤ := f (k + 15) - ∑ i ∈ Finset.range 15, rc i * f (k + 14 - i)

lemma propagate (f : ℕ → List Bool → ℤ) (d : ℕ) (hd : 0 < d)
    (hstep : ∀ k, ∀ u ∈ St, f (k + d) u =
      (cf u false : ℤ) * f k (nxt u false) + (cf u true : ℤ) * f k (nxt u true))
    (hbase : ∀ k < d, ∀ u ∈ St, Rop (fun t => f t u) k = 0) :
    ∀ k, ∀ u ∈ St, Rop (fun t => f t u) k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u hu
    by_cases hk : k < d
    · exact hbase k hk u hu
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + d := ⟨k - d, by omega⟩
    have e1 := ih k' (by omega) _ (St_closed u hu).1
    have e2 := ih k' (by omega) _ (St_closed u hu).2
    simp only [Rop] at e1 e2 ⊢
    have hs : ∀ i ∈ Finset.range 15, rc i * f (k' + d + 14 - i) u =
        (cf u false : ℤ) * (rc i * f (k' + 14 - i) (nxt u false)) +
          (cf u true : ℤ) * (rc i * f (k' + 14 - i) (nxt u true)) := by
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [show k' + d + 14 - i = (k' + 14 - i) + d by omega, hstep _ u hu]
      ring
    rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show k' + d + 15 = (k' + 15) + d by omega, hstep _ u hu]
    linear_combination (cf u false : ℤ) * e1 + (cf u true : ℤ) * e2

def fA (k : ℕ) (u : List Bool) : ℤ := cntA k u

def fV (k : ℕ) (u : List Bool) : ℤ :=
  ∑ m ∈ (words (k % 2)).filter (fun m => m.reverse = m), (cntQ (k / 2) m u : ℤ)

lemma words_one_pal : (words 1).filter (fun m => m.reverse = m) = {[false], [true]} := by decide
lemma words_zero_pal : (words 0).filter (fun m => m.reverse = m) = {[]} := by decide

lemma fV_eval (k : ℕ) (u : List Bool) : fV k u =
    if k % 2 = 0 then (cntQ (k / 2) [] u : ℤ)
    else (cntQ (k / 2) [false] u : ℤ) + (cntQ (k / 2) [true] u : ℤ) := by
  unfold fV
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [h, words_zero_pal, if_pos rfl, Finset.sum_singleton]
  · rw [h, words_one_pal, if_neg (by omega), Finset.sum_pair (by decide)]

lemma recA : ∀ k, Rop (fun t => fA t [false]) k = 0 := by
  intro k
  refine propagate fA 1 (by norm_num) ?_ ?_ k [false] (by decide)
  · intro k u hu
    simp only [fA]
    rw [stepA k u (St_len u hu)]
    push_cast; ring
  · intro k hk u hu
    obtain rfl : k = 0 := by omega
    simp only [Rop, fA, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num only
    rw [cntA_tab 15 (by norm_num) u hu, cntA_tab 14 (by norm_num) u hu,
      cntA_tab 13 (by norm_num) u hu, cntA_tab 12 (by norm_num) u hu,
      cntA_tab 11 (by norm_num) u hu, cntA_tab 10 (by norm_num) u hu,
      cntA_tab 9 (by norm_num) u hu, cntA_tab 8 (by norm_num) u hu,
      cntA_tab 7 (by norm_num) u hu, cntA_tab 6 (by norm_num) u hu,
      cntA_tab 5 (by norm_num) u hu, cntA_tab 4 (by norm_num) u hu,
      cntA_tab 3 (by norm_num) u hu, cntA_tab 2 (by norm_num) u hu,
      cntA_tab 1 (by norm_num) u hu, cntA_tab 0 (by norm_num) u hu]
    revert u
    decide +kernel

lemma recV : ∀ k, Rop (fun t => fV t [false]) k = 0 := by
  intro k
  refine propagate fV 2 (by norm_num) ?_ ?_ k [false] (by decide)
  · intro k u hu
    have l := St_len u hu
    rw [fV_eval, fV_eval, fV_eval, show (k + 2) % 2 = k % 2 by omega,
      show (k + 2) / 2 = k / 2 + 1 by omega]
    split_ifs
    · rw [stepQ _ _ u rfl l]; push_cast; ring
    · rw [stepQ _ _ u rfl l, stepQ _ _ u rfl l]; push_cast; ring
  · intro k hk u hu
    have T := fun j (hj : j ≤ 8) => cntQ_tab j hj u hu
    interval_cases k
    · simp only [Rop, fV_eval, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num only
      rw [(T 7 (by norm_num)).2.1, (T 7 (by norm_num)).2.2, (T 7 (by norm_num)).1,
        (T 6 (by norm_num)).2.1, (T 6 (by norm_num)).2.2, (T 6 (by norm_num)).1,
        (T 5 (by norm_num)).2.1, (T 5 (by norm_num)).2.2, (T 5 (by norm_num)).1,
        (T 4 (by norm_num)).2.1, (T 4 (by norm_num)).2.2, (T 4 (by norm_num)).1,
        (T 3 (by norm_num)).2.1, (T 3 (by norm_num)).2.2, (T 3 (by norm_num)).1,
        (T 2 (by norm_num)).2.1, (T 2 (by norm_num)).2.2, (T 2 (by norm_num)).1,
        (T 1 (by norm_num)).2.1, (T 1 (by norm_num)).2.2, (T 1 (by norm_num)).1,
        (T 0 (by norm_num)).2.1, (T 0 (by norm_num)).2.2, (T 0 (by norm_num)).1]
      clear T
      revert u
      decide +kernel
    · simp only [Rop, fV_eval, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num only
      rw [(T 8 (by norm_num)).1,
        (T 7 (by norm_num)).2.1, (T 7 (by norm_num)).2.2, (T 7 (by norm_num)).1,
        (T 6 (by norm_num)).2.1, (T 6 (by norm_num)).2.2, (T 6 (by norm_num)).1,
        (T 5 (by norm_num)).2.1, (T 5 (by norm_num)).2.2, (T 5 (by norm_num)).1,
        (T 4 (by norm_num)).2.1, (T 4 (by norm_num)).2.2, (T 4 (by norm_num)).1,
        (T 3 (by norm_num)).2.1, (T 3 (by norm_num)).2.2, (T 3 (by norm_num)).1,
        (T 2 (by norm_num)).2.1, (T 2 (by norm_num)).2.2, (T 2 (by norm_num)).1,
        (T 1 (by norm_num)).2.1, (T 1 (by norm_num)).2.2, (T 1 (by norm_num)).1,
        (T 0 (by norm_num)).2.1, (T 0 (by norm_num)).2.2, (T 0 (by norm_num)).1]
      clear T
      revert u
      decide +kernel


/-! ## Reversal involution and palindromes -/

lemma valid_reverse (w : List Bool) (h : valid w) : valid w.reverse := by
  rw [valid_iff] at h ⊢
  rwa [show [false] ++ w.reverse ++ [false] = ([false] ++ w ++ [false]).reverse by simp,
    bad_reverse]

lemma invol (k : ℕ) :
    2 * ((language k).filter (fun w => w ≤ w.reverse)).card =
      (language k).card + ((language k).filter (fun w => w = w.reverse)).card := by
  have hL : ∀ w ∈ language k, w.reverse ∈ language k := by
    intro w hw
    simp only [language, Finset.mem_filter, mem_words] at hw ⊢
    exact ⟨by simp [hw.1], valid_reverse w hw.2⟩
  have h1 : ((language k).filter (fun w => w.reverse ≤ w)).card =
      ((language k).filter (fun w => w ≤ w.reverse)).card := by
    apply Finset.card_bij (fun w _ => w.reverse)
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hL w hw.1, by simpa using hw.2⟩
    · intro a _ b _ h
      exact List.reverse_injective h
    · intro b hb
      simp only [Finset.mem_filter] at hb
      refine ⟨b.reverse, ?_, by simp⟩
      simp only [Finset.mem_filter]
      exact ⟨hL b hb.1, by simpa using hb.2⟩
  have h2 := Finset.card_union_add_card_inter ((language k).filter (fun w => w ≤ w.reverse))
    ((language k).filter (fun w => w.reverse ≤ w))
  rw [← Finset.filter_or, ← Finset.filter_and] at h2
  have e1 : (language k).filter (fun w => w ≤ w.reverse ∨ w.reverse ≤ w) = language k :=
    Finset.filter_true_of_mem (fun w _ => le_total _ _)
  have e2 : (language k).filter (fun w => w ≤ w.reverse ∧ w.reverse ≤ w) =
      (language k).filter (fun w => w = w.reverse) := by
    apply Finset.filter_congr
    intro w _
    constructor
    · intro h
      exact le_antisymm h.1 h.2
    · intro h
      rw [← h]
      exact ⟨le_rfl, le_rfl⟩
  rw [e1, e2] at h2
  omega

lemma pal_decomp (w : List Bool) (j e : ℕ) (hl : w.length = 2 * j + e) (hp : w = w.reverse) :
    ∃ h m : List Bool, h.length = j ∧ m.length = e ∧ m.reverse = m ∧ h ++ m ++ h.reverse = w := by
  have hw : w = w.take j ++ ((w.drop j).take e ++ (w.drop j).drop e) := by
    simp only [List.take_append_drop]
  have lh : (w.take j).length = j := by simp; omega
  have lm : ((w.drop j).take e).length = e := by simp; omega
  have lt : ((w.drop j).drop e).length = j := by simp; omega
  have hp' : w.take j ++ ((w.drop j).take e ++ (w.drop j).drop e) =
      ((w.drop j).drop e).reverse ++ (((w.drop j).take e).reverse ++ (w.take j).reverse) := by
    calc _ = w := hw.symm
      _ = w.reverse := hp
      _ = _ := by rw [hw]; simp [List.append_assoc]
  obtain ⟨_, e2⟩ := List.append_inj hp' (by rw [List.length_reverse, lh, lt])
  obtain ⟨e3, e4⟩ := List.append_inj e2 (by rw [List.length_reverse])
  refine ⟨w.take j, (w.drop j).take e, lh, lm, e3.symm, ?_⟩
  conv_rhs => rw [hw]
  rw [e4, List.append_assoc]

lemma pal_count (j e : ℕ) :
    ((language (2 * j + e)).filter (fun w => w = w.reverse)).card =
      ∑ m ∈ (words e).filter (fun m => m.reverse = m), cntQ j m [false] := by
  have hset : (language (2 * j + e)).filter (fun w => w = w.reverse) =
      ((words j ×ˢ (words e).filter (fun m => m.reverse = m)).filter
        (fun p => valid (p.1 ++ p.2 ++ p.1.reverse))).image
        (fun p => p.1 ++ p.2 ++ p.1.reverse) := by
    ext w
    constructor
    · intro hw
      simp only [language, Finset.mem_filter, mem_words] at hw
      obtain ⟨⟨hl, hv⟩, hp⟩ := hw
      obtain ⟨h, m, lh, lm, mr, rfl⟩ := pal_decomp w j e hl hp
      exact Finset.mem_image.2 ⟨(h, m), Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨(mem_words _ _).2 lh, Finset.mem_filter.2 ⟨(mem_words _ _).2 lm, mr⟩⟩, hv⟩, rfl⟩
    · intro hw
      obtain ⟨⟨h, m⟩, hmem, rfl⟩ := Finset.mem_image.1 hw
      simp only [Finset.mem_filter, Finset.mem_product, mem_words] at hmem
      obtain ⟨⟨lh, lm, mr⟩, hv⟩ := hmem
      simp only [language, Finset.mem_filter, mem_words]
      refine ⟨⟨by simp; omega, hv⟩, ?_⟩
      simp [mr, List.append_assoc]
  rw [hset, Finset.card_image_of_injOn]
  · rw [Finset.card_filter, Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro m _
    rw [cntQ, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro h _
    simp only [valid_iff, List.reverse_cons, List.reverse_nil, List.nil_append]
  · rintro ⟨h1, m1⟩ hp1 ⟨h2, m2⟩ hp2 heq
    simp only [Finset.coe_filter, Finset.mem_product, mem_words, Set.mem_ofPred_eq,
      Finset.mem_filter] at hp1 hp2
    simp only [List.append_assoc] at heq
    obtain ⟨r1, r2⟩ := List.append_inj heq (by rw [hp1.1.1, hp2.1.1])
    obtain ⟨r3, _⟩ := List.append_inj r2 (by rw [hp1.1.2.1, hp2.1.2.1])
    rw [r1, r3]

lemma two_a (k : ℕ) : 2 * a (k + 3) = fA k [false] + fV k [false] := by
  have h := invol k
  have hA : (language k).card = cntA k [false] := by
    unfold language cntA
    congr 1
    apply Finset.filter_congr
    intro w _
    rw [valid_iff]
  have hP := pal_count (k / 2) (k % 2)
  rw [Nat.div_add_mod] at hP
  have ha : a (k + 3) = (((language k).filter (fun w => w ≤ w.reverse)).card : ℤ) := rfl
  rw [ha, fA, fV]
  have : ((2 * ((language k).filter (fun w => w ≤ w.reverse)).card : ℕ) : ℤ) =
      ((cntA k [false] + ∑ m ∈ (words (k % 2)).filter (fun m => m.reverse = m),
        cntQ (k / 2) m [false] : ℕ) : ℤ) := by
    rw [h, hA, hP]
  push_cast at this
  exact this

def vals : List ℤ := [1, 2, 3, 5, 8, 14, 24, 43, 74, 134, 238, 433, 778, 1416, 2564]

lemma tabvals : ∀ k ≤ 14, (look tabA k [false] : ℤ) +
    (if k % 2 = 0 then (look tabQ0 (k / 2) [false] : ℤ)
      else (look tabQF (k / 2) [false] : ℤ) + (look tabQT (k / 2) [false] : ℤ)) =
    2 * vals.getD k 0 := by
  decide +kernel

lemma hv : ∀ k ≤ 14, a (k + 3) = vals.getD k 0 := by
  intro k hk
  have h1 := two_a k
  have h2 := tabvals k hk
  have hF : [false] ∈ St := by decide
  rw [fA, cntA_tab k (by omega) _ hF, fV_eval] at h1
  obtain ⟨q0, qF, qT⟩ := cntQ_tab (k / 2) (by omega) _ hF
  rw [q0, qF, qT] at h1
  linarith

lemma rec_all (k : ℕ) : 2 * a (k + 18) =
    ∑ i ∈ Finset.range 15, rc i * (2 * a (k + 14 - i + 3)) := by
  have e1 := recA k
  have e2 := recV k
  simp only [Rop] at e1 e2
  rw [show k + 18 = k + 15 + 3 by omega, two_a]
  have : ∀ i ∈ Finset.range 15, rc i * (2 * a (k + 14 - i + 3)) =
      rc i * fA (k + 14 - i) [false] + rc i * fV (k + 14 - i) [false] := by
    intro i _
    rw [two_a]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
  linarith

lemma rec_expand (n : ℕ) : ∑ i ∈ Finset.range 15, rc i * a (n - 1 - i) =
    2*a (n-1) + a (n-2) - 3*a (n-3) + 2*a (n-4) - a (n-5)
        - 2*a (n-6) + a (n-7) + 3*a (n-8) - 4*a (n-9) - a (n-10)
        + 2*a (n-11) - 2*a (n-12) + 2*a (n-13) + a (n-14) - a (n-15) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rc, Nat.sub_sub]
  norm_num
  ring

end OMA.P_oeis_a347018

open OMA.S_oeis_a347018 OMA.P_oeis_a347018 in
theorem OMA.P_oeis_a347018.main' :
    (List.range 15).map (fun i => a (i+1)) =
      [1,1,1,2,3,5,8,14,24,43,74,134,238,433,778] ∧
    ∀ n : ℕ, 15 < n →
      a n = 2*a (n-1) + a (n-2) - 3*a (n-3) + 2*a (n-4) - a (n-5)
        - 2*a (n-6) + a (n-7) + 3*a (n-8) - 4*a (n-9) - a (n-10)
        + 2*a (n-11) - 2*a (n-12) + 2*a (n-13) + a (n-14) - a (n-15) := by
  have ha1 : a 1 = 1 := rfl
  have ha2 : a 2 = 1 := rfl
  have ha3 : a 3 = 1 := (hv 0 (by norm_num)).trans rfl
  have ha4 : a 4 = 2 := (hv 1 (by norm_num)).trans rfl
  have ha5 : a 5 = 3 := (hv 2 (by norm_num)).trans rfl
  have ha6 : a 6 = 5 := (hv 3 (by norm_num)).trans rfl
  have ha7 : a 7 = 8 := (hv 4 (by norm_num)).trans rfl
  have ha8 : a 8 = 14 := (hv 5 (by norm_num)).trans rfl
  have ha9 : a 9 = 24 := (hv 6 (by norm_num)).trans rfl
  have ha10 : a 10 = 43 := (hv 7 (by norm_num)).trans rfl
  have ha11 : a 11 = 74 := (hv 8 (by norm_num)).trans rfl
  have ha12 : a 12 = 134 := (hv 9 (by norm_num)).trans rfl
  have ha13 : a 13 = 238 := (hv 10 (by norm_num)).trans rfl
  have ha14 : a 14 = 433 := (hv 11 (by norm_num)).trans rfl
  have ha15 : a 15 = 778 := (hv 12 (by norm_num)).trans rfl
  have ha16 : a 16 = 1416 := (hv 13 (by norm_num)).trans rfl
  have ha17 : a 17 = 2564 := (hv 14 (by norm_num)).trans rfl
  refine ⟨?_, ?_⟩
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.map_append]
    rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15]
    rfl
  · intro n hn
    rw [← rec_expand]
    obtain ⟨k, rfl⟩ | h1617 : (∃ k, n = k + 18) ∨ (n = 16 ∨ n = 17) := by
      by_cases h : 18 ≤ n
      · exact Or.inl ⟨n - 18, by omega⟩
      · right; omega
    · have hr := rec_all k
      have : ∀ i ∈ Finset.range 15, rc i * (2 * a (k + 14 - i + 3)) =
          2 * (rc i * a (k + 18 - 1 - i)) := by
        intro i hi
        simp only [Finset.mem_range] at hi
        rw [show k + 14 - i + 3 = k + 18 - 1 - i by omega]
        ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum] at hr
      linarith
    · rcases h1617 with rfl | rfl
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, rc]
        norm_num [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17]
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, rc]
        norm_num [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17]

theorem OMA.solution : type_of% @OMA.S_oeis_a347018.main := OMA.P_oeis_a347018.main'
