import OMAStatements.S_oeis_a184544
import Mathlib

-- Proof of the formulas of OEIS A184544 for the (n+2) X 7 arrays.
-- The conditions involve three consecutive rows only, so the arrays are walks on pairs of consecutive rows
-- (transfer matrix). Only 52 pairs of rows have a successor row at all; this is checked column by column
-- (colS: the search over three rows is cut as soon as a window of three columns fails). The live pairs fall
-- into 19 classes such that the number of successors in each class depends only on the class, so the class
-- counts V n c satisfy an explicit linear system; the recurrence follows by linear algebra, and the g.f. and
-- the polynomial formula follow from the recurrence and the first 8 values.

namespace A184544Transfer

open OMA.S_oeis_a184544

/-- The rows of the array. -/
abbrev R := Fin 7 → Fin 2

instance (a b c a' b' c' : Fin 2) : Decidable (Lex3 a b c a' b' c') := by unfold Lex3; infer_instance

/-- Quantifier-free form of `TriOK`: the condition for each of the 5 windows of three columns. -/
def TriFast (u v w : R) : Prop :=
  (Lex3 (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) ∧ Lex3 (v 0) (v 1) (v 2) (w 0) (w 1) (w 2) ∧ Lex3 (u 0) (v 0) (w 0) (u 1) (v 1) (w 1) ∧ Lex3 (u 1) (v 1) (w 1) (u 2) (v 2) (w 2)) ∧
  (Lex3 (u 1) (u 2) (u 3) (v 1) (v 2) (v 3) ∧ Lex3 (v 1) (v 2) (v 3) (w 1) (w 2) (w 3) ∧ Lex3 (u 1) (v 1) (w 1) (u 2) (v 2) (w 2) ∧ Lex3 (u 2) (v 2) (w 2) (u 3) (v 3) (w 3)) ∧
  (Lex3 (u 2) (u 3) (u 4) (v 2) (v 3) (v 4) ∧ Lex3 (v 2) (v 3) (v 4) (w 2) (w 3) (w 4) ∧ Lex3 (u 2) (v 2) (w 2) (u 3) (v 3) (w 3) ∧ Lex3 (u 3) (v 3) (w 3) (u 4) (v 4) (w 4)) ∧
  (Lex3 (u 3) (u 4) (u 5) (v 3) (v 4) (v 5) ∧ Lex3 (v 3) (v 4) (v 5) (w 3) (w 4) (w 5) ∧ Lex3 (u 3) (v 3) (w 3) (u 4) (v 4) (w 4) ∧ Lex3 (u 4) (v 4) (w 4) (u 5) (v 5) (w 5)) ∧
  (Lex3 (u 4) (u 5) (u 6) (v 4) (v 5) (v 6) ∧ Lex3 (v 4) (v 5) (v 6) (w 4) (w 5) (w 6) ∧ Lex3 (u 4) (v 4) (w 4) (u 5) (v 5) (w 5) ∧ Lex3 (u 5) (v 5) (w 5) (u 6) (v 6) (w 6))

instance (u v w : R) : Decidable (TriFast u v w) := by unfold TriFast; infer_instance

theorem tri_iff (u v w : R) : TriOK u v w ↔ TriFast u v w := by
  unfold TriOK TriFast
  constructor
  · intro h
    exact ⟨h 0 1 2 (by decide) (by decide), h 1 2 3 (by decide) (by decide), h 2 3 4 (by decide) (by decide), h 3 4 5 (by decide) (by decide), h 4 5 6 (by decide) (by decide)⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ j j' j'' e1 e2
    have hj : (j : ℕ) < 5 := by have := j''.isLt; omega
    have hj1 : (j : ℕ) + 1 < 7 := by omega
    have hj2 : (j : ℕ) + 2 < 7 := by omega
    have e1' : j' = ⟨j + 1, hj1⟩ := Fin.ext e1
    have e2' : j'' = ⟨j + 2, hj2⟩ := Fin.ext (show (j'' : ℕ) = j + 2 by omega)
    subst e1' e2'
    obtain ⟨jv, hjv⟩ := j
    have hj' : jv < 5 := hj
    interval_cases jv
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4

abbrev tri (r s t : R) : Prop := TriFast r s t

abbrev compat (_r _s : R) : Prop := True

abbrev ok (_r : R) : Prop := True

abbrev ini (_r : R) : Prop := True

abbrev Walk2 {n : ℕ} (x : Fin (n + 2) → R) : Prop :=
  (∀ i, ok (x i)) ∧ (∀ i : Fin (n + 1), compat (x i.castSucc) (x i.succ)) ∧
    ∀ i : Fin n, tri (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ)

theorem walk2_cons (n : ℕ) (r : R) (y : Fin (n + 2) → R) :
    Walk2 (Fin.cons r y : Fin (n + 3) → R) ↔ ok r ∧ compat r (y 0) ∧ tri r (y 0) (y 1) ∧ Walk2 y := by
  have e0 : (Fin.cons r y : Fin (n + 3) → R) 0 = r := Fin.cons_zero _ _
  have es : ∀ i : Fin (n + 2), (Fin.cons r y : Fin (n + 3) → R) i.succ = y i :=
    fun i => Fin.cons_succ _ _ i
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · simpa only [e0] using h1 0
    · simpa only [Fin.castSucc_zero, e0, es] using h2 0
    · have a3 := h3 0
      simp only [Fin.castSucc_zero, e0, es, ← Fin.succ_castSucc] at a3
      rw [Fin.succ_zero_eq_one] at a3
      exact a3
    · simpa only [es] using h1 i.succ
    · simpa only [← Fin.succ_castSucc, es] using h2 i.succ
    · simpa only [← Fin.succ_castSucc, es] using h3 i.succ
  · rintro ⟨h1, h2, h3, g1, g2, g3⟩
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · induction i using Fin.cases with
      | zero => simpa only [e0] using h1
      | succ j => simpa only [es] using g1 j
    · induction i using Fin.cases with
      | zero => simpa only [Fin.castSucc_zero, e0, es] using h2
      | succ j => simpa only [← Fin.succ_castSucc, es] using g2 j
    · induction i using Fin.cases with
      | zero =>
        simp only [Fin.castSucc_zero, e0, es, ← Fin.succ_castSucc]
        rw [Fin.succ_zero_eq_one]
        exact h3
      | succ j => simpa only [← Fin.succ_castSucc, es] using g3 j

theorem walk2_zero (y : Fin 2 → R) : Walk2 y ↔ (ok (y 0) ∧ ok (y 1)) ∧ compat (y 0) (y 1) := by
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨⟨h1 0, h1 1⟩, h2 0⟩
  · rintro ⟨⟨a0, a1⟩, c⟩
    refine ⟨Fin.forall_fin_two.mpr ⟨a0, a1⟩, fun i => ?_, fun i => i.elim0⟩
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact c

/-- F2(n, s, t): the number of sequences of n + 2 lines satisfying the conditions, starting with s, t. -/
def F2 (n : ℕ) (s t : R) : ℕ :=
  ∑ y : Fin (n + 2) → R, if Walk2 y ∧ y 0 = s ∧ y 1 = t then 1 else 0

theorem F2_zero (s t : R) : F2 0 s t = if (ok s ∧ ok t) ∧ compat s t then 1 else 0 := by
  unfold F2
  have h : ∀ y : Fin 2 → R, (if Walk2 y ∧ y 0 = s ∧ y 1 = t then 1 else 0) =
      if y = ![s, t] then (if (ok s ∧ ok t) ∧ compat s t then 1 else 0) else 0 := by
    intro y
    by_cases hy : y = ![s, t]
    · have h0 : y 0 = s := by rw [hy]; rfl
      have h1 : y 1 = t := by rw [hy]; rfl
      rw [if_pos hy]
      refine if_congr ⟨fun hh => ?_, fun hh => ⟨?_, h0, h1⟩⟩ rfl rfl
      · have := (walk2_zero y).mp hh.1
        rw [h0, h1] at this
        exact this
      · rw [walk2_zero, h0, h1]
        exact hh
    · rw [if_neg hy, if_neg]
      rintro ⟨-, h0, h1⟩
      apply hy
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [h0]; rfl
      · rw [Subsingleton.elim j 0]
        exact h1
  rw [Finset.sum_congr rfl (fun y _ => h y), Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

theorem F2_succ (n : ℕ) (s t : R) :
    F2 (n + 1) s t = ∑ u : R, if ok s ∧ compat s t ∧ tri s t u then F2 n t u else 0 := by
  have lhs : F2 (n + 1) s t = ∑ y : Fin (n + 2) → R,
      if (ok s ∧ compat s t ∧ tri s t (y 1)) ∧ (Walk2 y ∧ y 0 = t) then 1 else 0 := by
    unfold F2
    rw [← (Fin.consEquiv (fun _ : Fin (n + 3) => R)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    have h : ∀ r : R, (if Walk2 ((Fin.consEquiv (fun _ : Fin (n + 3) => R)) (r, y)) ∧
        (Fin.consEquiv (fun _ : Fin (n + 3) => R)) (r, y) 0 = s ∧
        (Fin.consEquiv (fun _ : Fin (n + 3) => R)) (r, y) 1 = t then 1 else 0) =
        if r = s then (if (ok s ∧ compat s t ∧ tri s t (y 1)) ∧ (Walk2 y ∧ y 0 = t) then 1 else 0)
          else 0 := by
      intro r
      have e1 : (Fin.cons r y : Fin (n + 3) → R) 1 = y 0 := by
        rw [← Fin.succ_zero_eq_one, Fin.cons_succ]
      rw [show (Fin.consEquiv (fun _ : Fin (n + 3) => R)) (r, y) = (Fin.cons r y : Fin (n + 3) → R)
        from rfl]
      simp only [walk2_cons, Fin.cons_zero, e1]
      by_cases hr : r = s
      · subst hr
        rw [if_pos rfl]
        refine if_congr ⟨fun hh => ?_, fun hh => ?_⟩ rfl rfl
        · obtain ⟨⟨k1, k2, k3, k4⟩, -, k5⟩ := hh
          rw [k5] at k2 k3
          exact ⟨⟨k1, k2, k3⟩, k4, k5⟩
        · obtain ⟨⟨k1, k2, k3⟩, k4, k5⟩ := hh
          refine ⟨⟨k1, ?_, ?_, k4⟩, rfl, k5⟩
          · rw [k5]; exact k2
          · rw [k5]; exact k3
      · rw [if_neg hr, if_neg (fun hh => hr hh.2.1)]
    rw [Finset.sum_congr rfl (fun r _ => h r), Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  rw [lhs]
  unfold F2
  have h2 : ∀ u : R, (if ok s ∧ compat s t ∧ tri s t u then
      ∑ y : Fin (n + 2) → R, (if Walk2 y ∧ y 0 = t ∧ y 1 = u then 1 else 0) else 0) =
      ∑ y : Fin (n + 2) → R, if y 1 = u then
        (if (ok s ∧ compat s t ∧ tri s t (y 1)) ∧ (Walk2 y ∧ y 0 = t) then 1 else 0) else 0 := by
    intro u
    split_ifs with hu
    · apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y 1 = u
      · rw [if_pos hy]
        refine if_congr ⟨fun hh => ⟨?_, hh.1, hh.2.1⟩, fun hh => ⟨hh.2.1, hh.2.2, hy⟩⟩ rfl rfl
        rw [hy]; exact hu
      · rw [if_neg hy, if_neg (fun hh => hy hh.2.2)]
    · symm
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : y 1 = u
      · rw [if_pos hy, if_neg]
        intro hh
        apply hu
        rw [← hy]; exact hh.1
      · rw [if_neg hy]
  rw [Finset.sum_congr rfl (fun u _ => h2 u), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

theorem good2_iff (n : ℕ) (x : Fin (n + 2) → R) : Good x ↔ Walk2 x ∧ ini (x 0) := by
  unfold Good
  constructor
  · intro h3
    exact ⟨⟨fun _ => trivial, fun _ => trivial,
      fun i => (tri_iff _ _ _).mp (h3 i.castSucc.castSucc i.succ.castSucc i.succ.succ (by simp) (by simp))⟩, trivial⟩
  · rintro ⟨⟨-, -, h3⟩, -⟩
    intro i j l hij hjl
    have hi : (i : ℕ) < n := by have := l.isLt; omega
    have e1 : (⟨i, hi⟩ : Fin n).castSucc.castSucc = i := Fin.ext rfl
    have e2 : (⟨i, hi⟩ : Fin n).succ.castSucc = j := Fin.ext (by simp [hij])
    have e3 : (⟨i, hi⟩ : Fin n).succ.succ = l := Fin.ext (by simp [hjl, hij])
    have := h3 ⟨i, hi⟩
    rw [e1, e2, e3] at this
    exact (tri_iff _ _ _).mpr this

theorem card_eq (n : ℕ) : a n = ∑ s : R, ∑ t : R, if ini s then F2 n s t else 0 := by
  unfold a
  rw [Nat.card_congr (Equiv.subtypeEquivRight (good2_iff n)), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter]
  have h1 : (∑ x : Fin (n + 2) → R, if Walk2 x ∧ ini (x 0) then 1 else 0) =
      ∑ s : R, ∑ t : R, if ini s then F2 n s t else 0 := by
    unfold F2
    have h2 : ∀ s t : R, (if ini s then ∑ y : Fin (n + 2) → R,
        (if Walk2 y ∧ y 0 = s ∧ y 1 = t then 1 else 0) else 0) =
        ∑ y : Fin (n + 2) → R, if y 0 = s ∧ y 1 = t then (if Walk2 y ∧ ini (y 0) then 1 else 0)
          else 0 := by
      intro s t
      split_ifs with hs
      · apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y 0 = s ∧ y 1 = t
        · rw [if_pos hy]
          refine if_congr ⟨fun hh => ⟨hh.1, ?_⟩, fun hh => ⟨hh.1, hy⟩⟩ rfl rfl
          rw [hy.1]; exact hs
        · rw [if_neg hy, if_neg (fun hh => hy hh.2)]
      · symm
        apply Finset.sum_eq_zero
        intro y _
        by_cases hy : y 0 = s ∧ y 1 = t
        · rw [if_pos hy, if_neg]
          intro hh
          apply hs
          rw [← hy.1]; exact hh.2
        · rw [if_neg hy]
    have inner : ∀ (y : Fin (n + 2) → R) (c : ℕ) (s : R),
        (∑ t : R, if y 0 = s ∧ y 1 = t then c else 0) = if y 0 = s then c else 0 := by
      intro y c s
      by_cases h : y 0 = s
      · simp [h]
      · simp [h]
    rw [Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => h2 s t)),
      Finset.sum_congr rfl (fun s _ => Finset.sum_comm), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_congr rfl (fun s _ => inner y _ s), Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [h1]

/-- The code of a row: its entries as base-2 digits. -/
def rcode (s : R) : ℕ := (s 0 : ℕ) + 2 * (s 1 : ℕ) + 4 * (s 2 : ℕ) + 8 * (s 3 : ℕ) + 16 * (s 4 : ℕ) + 32 * (s 5 : ℕ) + 64 * (s 6 : ℕ)

/-- The row with code x. -/
def dec (x : ℕ) : R := fun i => ⟨x / 2 ^ (i : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩

theorem rcode_lt (s : R) : rcode s < 128 := by
  unfold rcode
  have h0 := (s 0).isLt
  have h1 := (s 1).isLt
  have h2 := (s 2).isLt
  have h3 := (s 3).isLt
  have h4 := (s 4).isLt
  have h5 := (s 5).isLt
  have h6 := (s 6).isLt
  omega

theorem dec_rcode : ∀ s : R, dec (rcode s) = s := by decide +kernel

theorem pc_div (s t : R) : (rcode s * 128 + rcode t) / 128 = rcode s := by
  have := rcode_lt t
  omega

theorem pc_mod (s t : R) : (rcode s * 128 + rcode t) % 128 = rcode t := by
  have := rcode_lt t
  omega

/-- Lookup in a table keyed by codes, with a default. -/
def look {β : Type} (d : β) : List (ℕ × β) → ℕ → β
  | [], _ => d
  | e :: l, p => if p = e.1 then e.2 else look d l p

theorem look_not_mem {β : Type} (d : β) : ∀ (l : List (ℕ × β)) (p : ℕ), p ∉ l.map Prod.fst → look d l p = d
  | [], _, _ => rfl
  | e :: l, p, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    show (if p = e.1 then e.2 else look d l p) = d
    rw [if_neg h.1]
    exact look_not_mem d l p h.2

/-- The pairs of consecutive rows (s, t) that have a successor row, keyed by rcode s * 128 + rcode t: the class
of the pair and the codes of its successor rows. -/
def T1 : List (ℕ × (ℕ × List ℕ)) :=
  [(0, (17, [0, 64, 96, 112, 120, 124, 126, 127])),
   (64, (18, [32, 48, 56, 60, 62, 63, 64, 96, 112, 120, 124, 126, 127])),
   (96, (19, [16, 24, 28, 30, 31, 80, 88, 92, 94, 95, 96, 112, 120, 124, 126, 127])),
   (112, (16, [112, 120, 124, 126, 127])),
   (120, (15, [120, 124, 126, 127])),
   (124, (14, [124, 126, 127])),
   (126, (13, [126, 127])),
   (127, (12, [127])),
   (8224, (11, [16, 24, 28, 30, 31, 32, 48, 56, 60, 62, 63, 80, 88, 92, 94, 95, 96, 112, 120, 124, 126, 127])),
   (8240, (8, [48, 56, 60, 62, 63, 112, 120, 124, 126, 127])),
   (8248, (6, [56, 60, 62, 63, 120, 124, 126, 127])),
   (8252, (5, [60, 62, 63, 124, 126, 127])),
   (8254, (3, [62, 63, 126, 127])),
   (8255, (1, [63, 127])),
   (8256, (18, [32, 48, 56, 60, 62, 63, 64, 96, 112, 120, 124, 126, 127])),
   (8288, (4, [16, 24, 28, 30, 31, 48, 56, 60, 62, 63, 80, 88, 92, 94, 95, 96, 112, 120, 124, 126, 127])),
   (8304, (16, [112, 120, 124, 126, 127])),
   (8312, (15, [120, 124, 126, 127])),
   (8316, (14, [124, 126, 127])),
   (8318, (13, [126, 127])),
   (8319, (12, [127])),
   (12304, (10, [16, 24, 28, 30, 31, 80, 88, 92, 94, 95, 112, 120, 124, 126, 127])),
   (12312, (9, [24, 28, 30, 31, 88, 92, 94, 95, 120, 124, 126, 127])),
   (12316, (7, [28, 30, 31, 92, 94, 95, 124, 126, 127])),
   (12318, (5, [30, 31, 94, 95, 126, 127])),
   (12319, (2, [31, 95, 127])),
   (12368, (10, [48, 56, 60, 62, 63, 80, 88, 92, 94, 95, 112, 120, 124, 126, 127])),
   (12376, (9, [56, 60, 62, 63, 88, 92, 94, 95, 120, 124, 126, 127])),
   (12380, (7, [60, 62, 63, 92, 94, 95, 124, 126, 127])),
   (12382, (5, [62, 63, 94, 95, 126, 127])),
   (12383, (2, [63, 95, 127])),
   (12384, (19, [16, 24, 28, 30, 31, 80, 88, 92, 94, 95, 96, 112, 120, 124, 126, 127])),
   (12400, (16, [112, 120, 124, 126, 127])),
   (12408, (15, [120, 124, 126, 127])),
   (12412, (14, [124, 126, 127])),
   (12414, (13, [126, 127])),
   (12415, (12, [127])),
   (14448, (16, [112, 120, 124, 126, 127])),
   (14456, (15, [120, 124, 126, 127])),
   (14460, (14, [124, 126, 127])),
   (14462, (13, [126, 127])),
   (14463, (12, [127])),
   (15480, (15, [120, 124, 126, 127])),
   (15484, (14, [124, 126, 127])),
   (15486, (13, [126, 127])),
   (15487, (12, [127])),
   (15996, (14, [124, 126, 127])),
   (15998, (13, [126, 127])),
   (15999, (12, [127])),
   (16254, (13, [126, 127])),
   (16255, (12, [127])),
   (16383, (12, [127]))]

def dflt : ℕ × List ℕ := (0, [])

/-- The codes of the pairs that have a successor. -/
def PL : List ℕ := T1.map Prod.fst

/-- The class of a pair (0: no successor). -/
def clsN (p : ℕ) : ℕ := (look dflt T1 p).1

/-- The codes of the successor rows of a pair. -/
def succL (p : ℕ) : List ℕ := (look dflt T1 p).2

/-- Mt i j: the number of successors in class j of a pair of class i. -/
def Mt (i j : ℕ) : ℕ :=
  (([[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [5, 0, 2, 0, 0, 2, 0, 2, 0, 2, 2, 0, 1, 1, 1, 1, 1, 0, 0, 1],
    [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
    [0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0],
    [0, 0, 2, 0, 0, 2, 0, 2, 0, 2, 2, 0, 1, 1, 1, 1, 1, 0, 0, 1]] : List (List ℕ)).getD i []).getD j 0

/-- W c: the number of pairs of class c that have a successor. -/
def W (c : ℕ) : ℕ := ([0, 1, 2, 1, 1, 3, 1, 2, 1, 2, 2, 1, 8, 7, 6, 5, 4, 1, 2, 2] : List ℕ).getD c 0

/-- Left-nested sum f 0 + f 1 + ... + f (k-1), unfolding definitionally. -/
def sumTo : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => sumTo k f + f k

theorem sum_range_sumTo (f : ℕ → ℕ) (k : ℕ) : (∑ c ∈ Finset.range k, f c) = sumTo k f := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih => simp [sumTo, Finset.sum_range_succ, ih]

/-- V n c: the number of walks of n + 2 rows starting with a given pair of rows of class c. -/
def V : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, i => sumTo 20 (fun c => Mt i c * V n c)

theorem V_zero (c : ℕ) : V 0 c = 1 := rfl

theorem V_succ (n i : ℕ) : V (n + 1) i = sumTo 20 (fun c => Mt i c * V n c) := rfl

theorem V_s0 (n : ℕ) : V (n + 1) 0 = 0 := by
  simp [V_succ, sumTo, Mt]

theorem V_s1 (n : ℕ) : V (n + 1) 1 = 2 * V n 0 := by
  simp [V_succ, sumTo, Mt]

theorem V_s2 (n : ℕ) : V (n + 1) 2 = 3 * V n 0 := by
  simp [V_succ, sumTo, Mt]

theorem V_s3 (n : ℕ) : V (n + 1) 3 = 4 * V n 0 := by
  simp [V_succ, sumTo, Mt]

theorem V_s4 (n : ℕ) : V (n + 1) 4 = 5 * V n 0 + 2 * V n 2 + 2 * V n 5 + 2 * V n 7 + 2 * V n 9 + 2 * V n 10 + V n 12 + V n 13 + V n 14 + V n 15 + V n 16 + V n 19 := by
  simp [V_succ, sumTo, Mt]

theorem V_s5 (n : ℕ) : V (n + 1) 5 = 6 * V n 0 := by
  simp [V_succ, sumTo, Mt]

theorem V_s6 (n : ℕ) : V (n + 1) 6 = 8 * V n 0 := by
  simp [V_succ, sumTo, Mt]

theorem V_s7 (n : ℕ) : V (n + 1) 7 = 9 * V n 0 := by
  simp [V_succ, sumTo, Mt]

theorem V_s8 (n : ℕ) : V (n + 1) 8 = 10 * V n 0 := by
  simp [V_succ, sumTo, Mt]

theorem V_s9 (n : ℕ) : V (n + 1) 9 = 12 * V n 0 := by
  simp [V_succ, sumTo, Mt]

theorem V_s10 (n : ℕ) : V (n + 1) 10 = 15 * V n 0 := by
  simp [V_succ, sumTo, Mt]

theorem V_s11 (n : ℕ) : V (n + 1) 11 = 22 * V n 0 := by
  simp [V_succ, sumTo, Mt]

theorem V_s12 (n : ℕ) : V (n + 1) 12 = V n 12 := by
  simp [V_succ, sumTo, Mt]

theorem V_s13 (n : ℕ) : V (n + 1) 13 = V n 12 + V n 13 := by
  simp [V_succ, sumTo, Mt]

theorem V_s14 (n : ℕ) : V (n + 1) 14 = V n 12 + V n 13 + V n 14 := by
  simp [V_succ, sumTo, Mt]

theorem V_s15 (n : ℕ) : V (n + 1) 15 = V n 12 + V n 13 + V n 14 + V n 15 := by
  simp [V_succ, sumTo, Mt]

theorem V_s16 (n : ℕ) : V (n + 1) 16 = V n 12 + V n 13 + V n 14 + V n 15 + V n 16 := by
  simp [V_succ, sumTo, Mt]

theorem V_s17 (n : ℕ) : V (n + 1) 17 = V n 12 + V n 13 + V n 14 + V n 15 + V n 16 + V n 17 + V n 18 + V n 19 := by
  simp [V_succ, sumTo, Mt]

theorem V_s18 (n : ℕ) : V (n + 1) 18 = V n 1 + V n 3 + V n 4 + V n 5 + V n 6 + V n 8 + V n 11 + V n 12 + V n 13 + V n 14 + V n 15 + V n 16 + V n 18 := by
  simp [V_succ, sumTo, Mt]

theorem V_s19 (n : ℕ) : V (n + 1) 19 = 2 * V n 2 + 2 * V n 5 + 2 * V n 7 + 2 * V n 9 + 2 * V n 10 + V n 12 + V n 13 + V n 14 + V n 15 + V n 16 + V n 19 := by
  simp [V_succ, sumTo, Mt]

/-- U n: the number of arrays with n + 2 rows (for n ≥ 1). -/
def U (n : ℕ) : ℕ := sumTo 20 (fun c => W c * V n c)

theorem up0 (n : ℕ) : U n = V n 1 + 2 * V n 2 + V n 3 + V n 4 + 3 * V n 5 + V n 6 + 2 * V n 7 + V n 8 + 2 * V n 9 + 2 * V n 10 + V n 11 + 8 * V n 12 + 7 * V n 13 + 6 * V n 14 + 5 * V n 15 + 4 * V n 16 + V n 17 + 2 * V n 18 + 2 * V n 19 := by
  have h : U n = 0 + 0 * V n 0 + 1 * V n 1 + 2 * V n 2 + 1 * V n 3 + 1 * V n 4 + 3 * V n 5 + 1 * V n 6 + 2 * V n 7 + 1 * V n 8 + 2 * V n 9 + 2 * V n 10 + 1 * V n 11 + 8 * V n 12 + 7 * V n 13 + 6 * V n 14 + 5 * V n 15 + 4 * V n 16 + 1 * V n 17 + 2 * V n 18 + 2 * V n 19 := rfl
  rw [h]
  ring

theorem up1 (n : ℕ) : U (n + 1) = 147 * V n 0 + 2 * V n 1 + 6 * V n 2 + 2 * V n 3 + 2 * V n 4 + 8 * V n 5 + 2 * V n 6 + 6 * V n 7 + 2 * V n 8 + 6 * V n 9 + 6 * V n 10 + 2 * V n 11 + 36 * V n 12 + 28 * V n 13 + 21 * V n 14 + 15 * V n 15 + 10 * V n 16 + V n 17 + 3 * V n 18 + 4 * V n 19 := by
  rw [up0 (n + 1)]
  simp only [V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19]
  ring

theorem up2 (n : ℕ) : U (n + 2) = 384 * V n 0 + 3 * V n 1 + 12 * V n 2 + 3 * V n 3 + 3 * V n 4 + 15 * V n 5 + 3 * V n 6 + 12 * V n 7 + 3 * V n 8 + 12 * V n 9 + 12 * V n 10 + 3 * V n 11 + 120 * V n 12 + 84 * V n 13 + 56 * V n 14 + 35 * V n 15 + 20 * V n 16 + V n 17 + 4 * V n 18 + 7 * V n 19 := by
  rw [show n + 2 = (n + 1) + 1 by omega, up1 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19]
  ring

theorem up3 (n : ℕ) : U (n + 3) = 711 * V n 0 + 4 * V n 1 + 20 * V n 2 + 4 * V n 3 + 4 * V n 4 + 24 * V n 5 + 4 * V n 6 + 20 * V n 7 + 4 * V n 8 + 20 * V n 9 + 20 * V n 10 + 4 * V n 11 + 330 * V n 12 + 210 * V n 13 + 126 * V n 14 + 70 * V n 15 + 35 * V n 16 + V n 17 + 5 * V n 18 + 11 * V n 19 := by
  rw [show n + 3 = (n + 1) + 2 by omega, up2 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19]
  ring

theorem up4 (n : ℕ) : U (n + 4) = 1128 * V n 0 + 5 * V n 1 + 30 * V n 2 + 5 * V n 3 + 5 * V n 4 + 35 * V n 5 + 5 * V n 6 + 30 * V n 7 + 5 * V n 8 + 30 * V n 9 + 30 * V n 10 + 5 * V n 11 + 792 * V n 12 + 462 * V n 13 + 252 * V n 14 + 126 * V n 15 + 56 * V n 16 + V n 17 + 6 * V n 18 + 16 * V n 19 := by
  rw [show n + 4 = (n + 1) + 3 by omega, up3 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19]
  ring

theorem up5 (n : ℕ) : U (n + 5) = 1635 * V n 0 + 6 * V n 1 + 42 * V n 2 + 6 * V n 3 + 6 * V n 4 + 48 * V n 5 + 6 * V n 6 + 42 * V n 7 + 6 * V n 8 + 42 * V n 9 + 42 * V n 10 + 6 * V n 11 + 1716 * V n 12 + 924 * V n 13 + 462 * V n 14 + 210 * V n 15 + 84 * V n 16 + V n 17 + 7 * V n 18 + 22 * V n 19 := by
  rw [show n + 5 = (n + 1) + 4 by omega, up4 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19]
  ring

theorem up6 (n : ℕ) : U (n + 6) = 2232 * V n 0 + 7 * V n 1 + 56 * V n 2 + 7 * V n 3 + 7 * V n 4 + 63 * V n 5 + 7 * V n 6 + 56 * V n 7 + 7 * V n 8 + 56 * V n 9 + 56 * V n 10 + 7 * V n 11 + 3432 * V n 12 + 1716 * V n 13 + 792 * V n 14 + 330 * V n 15 + 120 * V n 16 + V n 17 + 8 * V n 18 + 29 * V n 19 := by
  rw [show n + 6 = (n + 1) + 5 by omega, up5 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19]
  ring

theorem up7 (n : ℕ) : U (n + 7) = 2919 * V n 0 + 8 * V n 1 + 72 * V n 2 + 8 * V n 3 + 8 * V n 4 + 80 * V n 5 + 8 * V n 6 + 72 * V n 7 + 8 * V n 8 + 72 * V n 9 + 72 * V n 10 + 8 * V n 11 + 6435 * V n 12 + 3003 * V n 13 + 1287 * V n 14 + 495 * V n 15 + 165 * V n 16 + V n 17 + 9 * V n 18 + 37 * V n 19 := by
  rw [show n + 7 = (n + 1) + 6 by omega, up6 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19]
  ring

theorem up8 (n : ℕ) : U (n + 8) = 3696 * V n 0 + 9 * V n 1 + 90 * V n 2 + 9 * V n 3 + 9 * V n 4 + 99 * V n 5 + 9 * V n 6 + 90 * V n 7 + 9 * V n 8 + 90 * V n 9 + 90 * V n 10 + 9 * V n 11 + 11440 * V n 12 + 5005 * V n 13 + 2002 * V n 14 + 715 * V n 15 + 220 * V n 16 + V n 17 + 10 * V n 18 + 46 * V n 19 := by
  rw [show n + 8 = (n + 1) + 7 by omega, up7 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19]
  ring

theorem up9 (n : ℕ) : U (n + 9) = 4563 * V n 0 + 10 * V n 1 + 110 * V n 2 + 10 * V n 3 + 10 * V n 4 + 120 * V n 5 + 10 * V n 6 + 110 * V n 7 + 10 * V n 8 + 110 * V n 9 + 110 * V n 10 + 10 * V n 11 + 19448 * V n 12 + 8008 * V n 13 + 3003 * V n 14 + 1001 * V n 15 + 286 * V n 16 + V n 17 + 11 * V n 18 + 56 * V n 19 := by
  rw [show n + 9 = (n + 1) + 8 by omega, up8 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19]
  ring

theorem list_regroup (C : ℕ) (f g : ℕ → ℕ) : ∀ L : List ℕ, (∀ x ∈ L, f x < C) →
    (L.map (fun x => g (f x))).sum = ∑ c ∈ Finset.range C, L.countP (fun x => decide (f x = c)) * g c
  | [], _ => by simp
  | x :: L, h => by
    have ih := list_regroup C f g L (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx : f x < C := h x (by simp)
    have e : ∀ c, (x :: L).countP (fun x => decide (f x = c)) =
        L.countP (fun x => decide (f x = c)) + if f x = c then 1 else 0 := by
      intro c
      simp [List.countP_cons]
    have e2 : (∑ c ∈ Finset.range C, (if f x = c then 1 else 0) * g c) = g (f x) := by simp [hx]
    rw [List.map_cons, List.sum_cons, ih]
    simp only [e, add_mul, Finset.sum_add_distrib]
    rw [e2]
    ring

theorem sum_via_code {α : Type} [Fintype α] [DecidableEq α] (code : α → ℕ) (dc : ℕ → α)
    (hd : ∀ u, dc (code u) = u) (P : α → Prop) [DecidablePred P] (L : List ℕ) (hn : L.Nodup)
    (h1 : ∀ u, P u → code u ∈ L) (h2 : ∀ x ∈ L, P (dc x) ∧ code (dc x) = x) (g : ℕ → ℕ) :
    (∑ u : α, if P u then g (code u) else 0) = (L.map g).sum := by
  rw [← List.sum_toFinset g hn, ← Finset.sum_filter]
  refine Finset.sum_nbij' code dc ?_ ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu
    exact List.mem_toFinset.mpr (h1 u hu.2)
  · intro x hx
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (h2 x (List.mem_toFinset.mp hx)).1⟩
  · intro u _
    exact hd u
  · intro x hx
    exact (h2 x (List.mem_toFinset.mp hx)).2
  · intro u _
    rfl

/-- The search for all triples of consecutive rows, column by column: a third row that fits is in the table. -/
theorem colS : ∀ a0 b0 c0 a1 b1 c1 a2 b2 c2 : Fin 2, (Lex3 a0 a1 a2 b0 b1 b2 ∧ Lex3 b0 b1 b2 c0 c1 c2 ∧ Lex3 a0 b0 c0 a1 b1 c1 ∧ Lex3 a1 b1 c1 a2 b2 c2) →
    ∀ a3 b3 c3 : Fin 2, (Lex3 a1 a2 a3 b1 b2 b3 ∧ Lex3 b1 b2 b3 c1 c2 c3 ∧ Lex3 a1 b1 c1 a2 b2 c2 ∧ Lex3 a2 b2 c2 a3 b3 c3) →
    ∀ a4 b4 c4 : Fin 2, (Lex3 a2 a3 a4 b2 b3 b4 ∧ Lex3 b2 b3 b4 c2 c3 c4 ∧ Lex3 a2 b2 c2 a3 b3 c3 ∧ Lex3 a3 b3 c3 a4 b4 c4) →
    ∀ a5 b5 c5 : Fin 2, (Lex3 a3 a4 a5 b3 b4 b5 ∧ Lex3 b3 b4 b5 c3 c4 c5 ∧ Lex3 a3 b3 c3 a4 b4 c4 ∧ Lex3 a4 b4 c4 a5 b5 c5) →
    ∀ a6 b6 c6 : Fin 2, (Lex3 a4 a5 a6 b4 b5 b6 ∧ Lex3 b4 b5 b6 c4 c5 c6 ∧ Lex3 a4 b4 c4 a5 b5 c5 ∧ Lex3 a5 b5 c5 a6 b6 c6) →
    ((c0 : ℕ) + 2 * (c1 : ℕ) + 4 * (c2 : ℕ) + 8 * (c3 : ℕ) + 16 * (c4 : ℕ) + 32 * (c5 : ℕ) + 64 * (c6 : ℕ)) ∈ succL (((a0 : ℕ) + 2 * (a1 : ℕ) + 4 * (a2 : ℕ) + 8 * (a3 : ℕ) + 16 * (a4 : ℕ) + 32 * (a5 : ℕ) + 64 * (a6 : ℕ)) * 128 + ((b0 : ℕ) + 2 * (b1 : ℕ) + 4 * (b2 : ℕ) + 8 * (b3 : ℕ) + 16 * (b4 : ℕ) + 32 * (b5 : ℕ) + 64 * (b6 : ℕ))) := by
  decide +kernel

theorem triS (s t u : R) (h : TriFast s t u) : rcode u ∈ succL (rcode s * 128 + rcode t) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  exact colS (s 0) (t 0) (u 0) (s 1) (t 1) (u 1) (s 2) (t 2) (u 2) h0 (s 3) (t 3) (u 3) h1 (s 4) (t 4) (u 4) h2 (s 5) (t 5) (u 5) h3 (s 6) (t 6) (u 6) h4

/-- What is checked for each pair (row a, row b) with code p that has a successor. -/
def Q (a b p : ℕ) : Prop :=
  (succL p).Nodup ∧ (∀ x ∈ succL p, TriFast (dec a) (dec b) (dec x) ∧ rcode (dec x) = x) ∧
  (∀ x ∈ succL p, clsN (b * 128 + x) < 20) ∧
  (∀ c < 20, (succL p).countP (fun x => decide (clsN (b * 128 + x) = c)) = Mt (clsN p) c)

instance (a b p : ℕ) : Decidable (Q a b p) := by unfold Q; infer_instance

theorem live : ∀ p ∈ PL, Q (p / 128) (p % 128) p := by decide +kernel

theorem PL_nodup : PL.Nodup := by decide +kernel

theorem PL_code : ∀ p ∈ PL, rcode (dec (p / 128)) * 128 + rcode (dec (p % 128)) = p ∧ clsN p < 20 := by
  decide +kernel

theorem wcnt : ∀ c < 20, PL.countP (fun p => decide (clsN p = c)) = W c := by decide +kernel

theorem F2_eq (n : ℕ) : ∀ s t : R, F2 n s t = V n (clsN (rcode s * 128 + rcode t)) := by
  induction n with
  | zero =>
    intro s t
    rw [F2_zero, V_zero]
    exact if_pos ⟨⟨trivial, trivial⟩, trivial⟩
  | succ n ih =>
    intro s t
    rw [F2_succ]
    simp only [ih]
    by_cases hp : rcode s * 128 + rcode t ∈ PL
    · have hq := live (rcode s * 128 + rcode t) hp
      unfold Q at hq
      simp only [pc_div, pc_mod, dec_rcode] at hq
      obtain ⟨q1, q2, q3, q4⟩ := hq
      refine Eq.trans (sum_via_code rcode dec dec_rcode (fun u => ok s ∧ compat s t ∧ tri s t u)
        (succL (rcode s * 128 + rcode t)) q1 (fun u hu => triS s t u hu.2.2)
        (fun x hx => ⟨⟨trivial, trivial, (q2 x hx).1⟩, (q2 x hx).2⟩)
        (fun x => V n (clsN (rcode t * 128 + x)))) ?_
      refine Eq.trans (list_regroup 20 (fun x => clsN (rcode t * 128 + x)) (V n)
        (succL (rcode s * 128 + rcode t)) q3) ?_
      rw [V_succ, ← sum_range_sumTo]
      exact Finset.sum_congr rfl (fun c hc => congrArg (fun z => z * V n c) (q4 c (Finset.mem_range.mp hc)))
    · have hc : clsN (rcode s * 128 + rcode t) = 0 := congrArg Prod.fst (look_not_mem dflt T1 _ hp)
      have hs : succL (rcode s * 128 + rcode t) = [] := congrArg Prod.snd (look_not_mem dflt T1 _ hp)
      rw [hc, V_s0]
      apply Finset.sum_eq_zero
      intro u _
      rw [if_neg]
      intro hh
      have hm := triS s t u hh.2.2
      rw [hs] at hm
      simp at hm

theorem a_eq (m : ℕ) (hm : 1 ≤ m) : a m = U m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [card_eq]
  simp only [F2_eq]
  have e : ∀ s t : R, (if ini s then V (n + 1) (clsN (rcode s * 128 + rcode t)) else 0) =
      if rcode s * 128 + rcode t ∈ PL then V (n + 1) (clsN (rcode s * 128 + rcode t)) else 0 := by
    intro s t
    by_cases hp : rcode s * 128 + rcode t ∈ PL
    · exact (if_pos trivial).trans (if_pos hp).symm
    · have hc : clsN (rcode s * 128 + rcode t) = 0 := congrArg Prod.fst (look_not_mem dflt T1 _ hp)
      have hz : V (n + 1) (clsN (rcode s * 128 + rcode t)) = 0 := by rw [hc, V_s0]
      exact (if_pos trivial).trans (hz.trans (if_neg hp).symm)
  have e2 := Fintype.sum_prod_type (fun st : R × R => if rcode st.1 * 128 + rcode st.2 ∈ PL then
    V (n + 1) (clsN (rcode st.1 * 128 + rcode st.2)) else 0)
  refine Eq.trans (Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => e s t))) ?_
  refine Eq.trans e2.symm ?_
  refine Eq.trans (sum_via_code (fun st : R × R => rcode st.1 * 128 + rcode st.2)
    (fun p => (dec (p / 128), dec (p % 128))) ?_ (fun st => rcode st.1 * 128 + rcode st.2 ∈ PL) PL PL_nodup
    (fun _ h => h) (fun p hp => ?_) (fun p => V (n + 1) (clsN p))) ?_
  · rintro ⟨s, t⟩
    show (dec ((rcode s * 128 + rcode t) / 128), dec ((rcode s * 128 + rcode t) % 128)) = (s, t)
    rw [pc_div, pc_mod, dec_rcode, dec_rcode]
  · have h := (PL_code p hp).1
    refine ⟨?_, h⟩
    show rcode (dec (p / 128)) * 128 + rcode (dec (p % 128)) ∈ PL
    rw [h]
    exact hp
  · refine Eq.trans (list_regroup 20 clsN (V (n + 1)) PL (fun p hp => (PL_code p hp).2)) ?_
    unfold U
    rw [← sum_range_sumTo]
    exact Finset.sum_congr rfl (fun c hc => congrArg (fun z => z * V (n + 1) c) (wcnt c (Finset.mem_range.mp hc)))

theorem a_v1 : a 1 = 309 := by
  exact (a_eq 1 (by norm_num)).trans ((up1 0).trans (by norm_num [V_zero]))

theorem a_v2 : a 2 = 792 := by
  exact (a_eq 2 (by norm_num)).trans ((up2 0).trans (by norm_num [V_zero]))

theorem a_v3 : a 3 = 1627 := by
  exact (a_eq 3 (by norm_num)).trans ((up3 0).trans (by norm_num [V_zero]))

theorem a_v4 : a 4 = 3024 := by
  exact (a_eq 4 (by norm_num)).trans ((up4 0).trans (by norm_num [V_zero]))

theorem a_v5 : a 5 = 5313 := by
  exact (a_eq 5 (by norm_num)).trans ((up5 0).trans (by norm_num [V_zero]))

theorem a_v6 : a 6 = 8989 := by
  exact (a_eq 6 (by norm_num)).trans ((up6 0).trans (by norm_num [V_zero]))

theorem a_v7 : a 7 = 14767 := by
  exact (a_eq 7 (by norm_num)).trans ((up7 0).trans (by norm_num [V_zero]))

theorem a_v8 : a 8 = 23648 := by
  exact (a_eq 8 (by norm_num)).trans ((up8 0).trans (by norm_num [V_zero]))

theorem a_rec : ∀ m : ℕ, 9 ≤ m → (a m : ℤ) = 8 * (a (m - 1) : ℤ) - 28 * (a (m - 2) : ℤ) + 56 * (a (m - 3) : ℤ) - 70 * (a (m - 4) : ℤ) + 56 * (a (m - 5) : ℤ) - 28 * (a (m - 6) : ℤ) + 8 * (a (m - 7) : ℤ) - (a (m - 8) : ℤ) := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
  rw [show k + 9 - 1 = k + 8 by omega, show k + 9 - 2 = k + 7 by omega, show k + 9 - 3 = k + 6 by omega, show k + 9 - 4 = k + 5 by omega, show k + 9 - 5 = k + 4 by omega, show k + 9 - 6 = k + 3 by omega, show k + 9 - 7 = k + 2 by omega, show k + 9 - 8 = k + 1 by omega]
  rw [a_eq (k + 9) (by omega), a_eq (k + 8) (by omega), a_eq (k + 7) (by omega), a_eq (k + 6) (by omega), a_eq (k + 5) (by omega), a_eq (k + 4) (by omega), a_eq (k + 3) (by omega), a_eq (k + 2) (by omega), a_eq (k + 1) (by omega)]
  rw [up9 k, up8 k, up7 k, up6 k, up5 k, up4 k, up3 k, up2 k, up1 k]
  push_cast
  ring

theorem gf_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  set F' := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  have e1 : F' * ((1 - PowerSeries.X) ^ 8) = F' - PowerSeries.C (8 : ℚ) * (PowerSeries.X ^ 1 * F') + PowerSeries.C (28 : ℚ) * (PowerSeries.X ^ 2 * F') - PowerSeries.C (56 : ℚ) * (PowerSeries.X ^ 3 * F') + PowerSeries.C (70 : ℚ) * (PowerSeries.X ^ 4 * F') - PowerSeries.C (56 : ℚ) * (PowerSeries.X ^ 5 * F') + PowerSeries.C (28 : ℚ) * (PowerSeries.X ^ 6 * F') - PowerSeries.C (8 : ℚ) * (PowerSeries.X ^ 7 * F') + PowerSeries.X ^ 8 * F' := by
    simp only [map_ofNat]
    ring
  have e2 : (PowerSeries.X * (309 - 1680 * PowerSeries.X + 3943 * PowerSeries.X ^ 2 - 5120 * PowerSeries.X ^ 3 + 3955 * PowerSeries.X ^ 4 - 1819 * PowerSeries.X ^ 5 + 465 * PowerSeries.X ^ 6 - 52 * PowerSeries.X ^ 7) : PowerSeries ℚ) = PowerSeries.C (309 : ℚ) * PowerSeries.X ^ 1 - PowerSeries.C (1680 : ℚ) * PowerSeries.X ^ 2 + PowerSeries.C (3943 : ℚ) * PowerSeries.X ^ 3 - PowerSeries.C (5120 : ℚ) * PowerSeries.X ^ 4 + PowerSeries.C (3955 : ℚ) * PowerSeries.X ^ 5 - PowerSeries.C (1819 : ℚ) * PowerSeries.X ^ 6 + PowerSeries.C (465 : ℚ) * PowerSeries.X ^ 7 - PowerSeries.C (52 : ℚ) * PowerSeries.X ^ 8 := by
    simp only [map_ofNat]
    ring
  rw [e1, e2]
  ext n
  simp only [F', map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
  by_cases hn : n ≤ 8
  · interval_cases n <;> norm_num [a_v1, a_v2, a_v3, a_v4, a_v5, a_v6, a_v7, a_v8]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 9 := ⟨n - 9, by omega⟩
    have h := a_rec (j + 9) (by omega)
    rw [show j + 9 - 1 = j + 8 by omega, show j + 9 - 2 = j + 7 by omega, show j + 9 - 3 = j + 6 by omega, show j + 9 - 4 = j + 5 by omega, show j + 9 - 5 = j + 4 by omega, show j + 9 - 6 = j + 3 by omega, show j + 9 - 7 = j + 2 by omega, show j + 9 - 8 = j + 1 by omega] at h
    have q : (a (j + 9) : ℚ) = 8 * (a (j + 8) : ℚ) - 28 * (a (j + 7) : ℚ) + 56 * (a (j + 6) : ℚ) - 70 * (a (j + 5) : ℚ) + 56 * (a (j + 4) : ℚ) - 28 * (a (j + 3) : ℚ) + 8 * (a (j + 2) : ℚ) - (a (j + 1) : ℚ) := by exact_mod_cast h
    simp
    linear_combination q

theorem closed0 : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (1/5040) * (n : ℚ) ^ 7 + (1/120) * (n : ℚ) ^ 6 + (53/360) * (n : ℚ) ^ 5 + (17/12) * (n : ℚ) ^ 4 + (5767/720) * (n : ℚ) ^ 3 + (3063/40) * (n : ℚ) ^ 2 + (11959/70) * (n : ℚ) + 52 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hlt : n < 9
    · interval_cases n <;> norm_num [a_v1, a_v2, a_v3, a_v4, a_v5, a_v6, a_v7, a_v8]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
      have h1 := ih (k + 8) (by omega) (by omega)
      have h2 := ih (k + 7) (by omega) (by omega)
      have h3 := ih (k + 6) (by omega) (by omega)
      have h4 := ih (k + 5) (by omega) (by omega)
      have h5 := ih (k + 4) (by omega) (by omega)
      have h6 := ih (k + 3) (by omega) (by omega)
      have h7 := ih (k + 2) (by omega) (by omega)
      have h8 := ih (k + 1) (by omega) (by omega)
      have hr := a_rec (k + 9) (by omega)
      rw [show k + 9 - 1 = k + 8 by omega, show k + 9 - 2 = k + 7 by omega, show k + 9 - 3 = k + 6 by omega, show k + 9 - 4 = k + 5 by omega, show k + 9 - 5 = k + 4 by omega, show k + 9 - 6 = k + 3 by omega, show k + 9 - 7 = k + 2 by omega, show k + 9 - 8 = k + 1 by omega] at hr
      have q : (a (k + 9) : ℚ) = 8 * (a (k + 8) : ℚ) - 28 * (a (k + 7) : ℚ) + 56 * (a (k + 6) : ℚ) - 70 * (a (k + 5) : ℚ) + 56 * (a (k + 4) : ℚ) - 28 * (a (k + 3) : ℚ) + 8 * (a (k + 2) : ℚ) - (a (k + 1) : ℚ) := by exact_mod_cast hr
      rw [q, h1, h2, h3, h4, h5, h6, h7, h8]
      push_cast
      ring

end A184544Transfer

open OMA.S_oeis_a184544 A184544Transfer

theorem OMA.solution : type_of% @OMA.S_oeis_a184544.main :=
  ⟨a_rec, gf_eq, closed0⟩
