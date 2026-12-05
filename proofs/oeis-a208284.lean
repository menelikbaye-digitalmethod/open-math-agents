import OMAStatements.S_oeis_a208284
import Mathlib

-- Proof of the formulas of OEIS A208284.
-- Idea: the conditions only involve three consecutive lines, so the count is a walk count on pairs of consecutive
-- lines (transfer matrix). The pairs are grouped into 19 classes such that the number of successors in each class
-- depends only on the class (checked by decide); the class counts V n c then satisfy an explicit linear system, from
-- which the recurrence follows by linear algebra, and the g.f. and the closed form follow from the recurrence and
-- initial values. The transfer-matrix core follows the merged proofs/oeis-a224141.lean (same generator).

namespace OMAA208284Helpers

open OMA.S_oeis_a208284

/-- The lines of the array (the states of the transfer matrix are pairs of consecutive lines). -/
abbrev R := Fin 5 → Fin 2

instance (u v w : R) : Decidable (TriOK u v w) := by unfold TriOK; infer_instance

abbrev tri (r s t : R) : Prop := TriOK r s t

abbrev compat (_r _s : R) : Prop := True

instance (u : R) : Decidable (LineOK u) := by unfold LineOK; infer_instance

abbrev ok (r : R) : Prop := LineOK r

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
  · rintro ⟨h1, h3⟩
    exact ⟨⟨h1, fun _ => trivial,
      fun i => h3 i.castSucc.castSucc i.succ.castSucc i.succ.succ (by simp) (by simp)⟩, trivial⟩
  · rintro ⟨⟨h1, -, h3⟩, -⟩
    refine ⟨?_, ?_⟩
    · exact h1
    · intro i j l hij hjl
      have hi : (i : ℕ) < n := by have := l.isLt; omega
      have e1 : (⟨i, hi⟩ : Fin n).castSucc.castSucc = i := Fin.ext rfl
      have e2 : (⟨i, hi⟩ : Fin n).succ.castSucc = j := Fin.ext (by simp [hij])
      have e3 : (⟨i, hi⟩ : Fin n).succ.succ = l := Fin.ext (by simp [hjl, hij])
      have := h3 ⟨i, hi⟩
      rw [e1, e2, e3] at this
      exact this

/-- Index of a line in the class table. -/
def code (r : R) : ℕ := (r 0 : ℕ) + 2 * ((r 1 : ℕ) + 2 * ((r 2 : ℕ) + 2 * ((r 3 : ℕ) + 2 * ((r 4 : ℕ)))))

/-- The class of a pair of consecutive lines: pairs of the same class have the same number of successors
in each class. -/
def cls2 (s t : R) : ℕ :=
  (([[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 3, 2, 1, 3, 5, 7, 6, 2, 1, 10, 12, 1, 6, 8, 9, 2, 1, 4, 2, 1, 6, 8, 9, 4, 2, 11, 13, 2, 9, 14, 15],
    [1, 2, 3, 1, 3, 7, 5, 6, 2, 4, 7, 8, 1, 8, 6, 9, 2, 4, 1, 2, 1, 8, 6, 9, 4, 16, 8, 14, 2, 14, 9, 15],
    [2, 1, 1, 3, 1, 6, 6, 5, 4, 2, 8, 7, 2, 9, 9, 6, 4, 2, 2, 1, 2, 9, 9, 6, 16, 4, 14, 8, 4, 15, 15, 9],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 2, 3, 1, 2, 10, 7, 8, 3, 1, 5, 6, 1, 12, 6, 9, 2, 4, 1, 2, 4, 11, 8, 14, 1, 2, 6, 9, 2, 13, 9, 15],
    [2, 1, 1, 3, 4, 17, 8, 7, 1, 3, 6, 5, 2, 7, 9, 6, 4, 2, 2, 1, 16, 18, 14, 8, 2, 1, 9, 6, 4, 8, 15, 9],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 1, 4, 2, 1, 6, 8, 9, 1, 3, 17, 7, 3, 5, 7, 6, 4, 2, 16, 4, 2, 9, 14, 15, 2, 1, 18, 8, 1, 6, 8, 9],
    [2, 4, 1, 2, 1, 8, 6, 9, 1, 2, 6, 9, 3, 7, 5, 6, 4, 16, 2, 4, 2, 14, 9, 15, 2, 4, 9, 15, 1, 8, 6, 9],
    [4, 2, 2, 1, 2, 9, 9, 6, 2, 1, 9, 6, 1, 6, 6, 5, 16, 4, 4, 2, 4, 15, 15, 9, 4, 2, 15, 9, 2, 9, 9, 6],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 1, 4, 2, 1, 6, 8, 9, 4, 2, 11, 13, 2, 9, 14, 15, 1, 3, 2, 1, 3, 5, 7, 6, 2, 1, 10, 12, 1, 6, 8, 9],
    [2, 4, 1, 2, 1, 8, 6, 9, 4, 16, 8, 14, 2, 14, 9, 15, 1, 2, 3, 1, 3, 7, 5, 6, 2, 4, 7, 8, 1, 8, 6, 9],
    [4, 2, 2, 1, 2, 9, 9, 6, 16, 4, 14, 8, 4, 15, 15, 9, 2, 1, 1, 3, 1, 6, 6, 5, 4, 2, 8, 7, 2, 9, 9, 6],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 4, 1, 2, 4, 11, 8, 14, 1, 2, 6, 9, 2, 13, 9, 15, 1, 2, 3, 1, 2, 10, 7, 8, 3, 1, 5, 6, 1, 12, 6, 9],
    [4, 2, 2, 1, 16, 18, 14, 8, 2, 1, 9, 6, 4, 8, 15, 9, 2, 1, 1, 3, 4, 17, 8, 7, 1, 3, 6, 5, 2, 7, 9, 6],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 2, 16, 4, 2, 9, 14, 15, 2, 1, 18, 8, 1, 6, 8, 9, 2, 1, 4, 2, 1, 6, 8, 9, 1, 3, 17, 7, 3, 5, 7, 6],
    [4, 16, 2, 4, 2, 14, 9, 15, 2, 4, 9, 15, 1, 8, 6, 9, 2, 4, 1, 2, 1, 8, 6, 9, 1, 2, 6, 9, 3, 7, 5, 6],
    [16, 4, 4, 2, 4, 15, 15, 9, 4, 2, 15, 9, 2, 9, 9, 6, 4, 2, 2, 1, 2, 9, 9, 6, 2, 1, 9, 6, 1, 6, 6, 5]] : List (List ℕ)).getD (code s) []).getD (code t) 0

/-- Mt i j: the number of successors in class j of a pair of class i. -/
def Mt (i j : ℕ) : ℕ :=
  (([[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 1, 0, 1, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 4, 2, 2, 0, 1, 2, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 6, 6, 2, 2, 1, 3, 1, 2, 3, 1, 1, 1, 1, 1, 1, 0, 0, 0],
    [0, 1, 0, 2, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 3, 1, 2, 0, 1, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    [0, 2, 1, 1, 0, 1, 3, 1, 2, 3, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 3, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    [32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 0, 1, 0, 1, 2, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 3, 2, 1, 0, 1, 3, 0, 0, 3, 0, 0, 1, 1, 0, 1, 0, 0, 0]] : List (List ℕ)).getD i []).getD j 0

/-- V n c: the number of walks of n + 2 lines starting with a given pair of lines of class c. -/
def V : ℕ → ℕ → ℕ
  | 0, c => ([0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1] : List ℕ).getD c 0
  | n + 1, 1 => 4 * V n 0
  | n + 1, 2 => 8 * V n 0
  | n + 1, 3 => 2 * V n 0
  | n + 1, 4 => 16 * V n 0
  | n + 1, 5 => V n 5
  | n + 1, 6 => V n 5 + V n 6
  | n + 1, 7 => V n 3 + V n 5 + V n 6 + V n 7
  | n + 1, 8 => V n 1 + V n 3 + V n 5 + 2 * V n 6 + V n 7 + V n 8 + V n 9
  | n + 1, 9 => V n 5 + 2 * V n 6 + V n 9
  | n + 1, 10 => 4 * V n 1 + 2 * V n 2 + 2 * V n 3 + V n 5 + 2 * V n 6 + V n 7 + V n 8 + V n 9 + V n 10 + V n 12
  | n + 1, 11 => 6 * V n 1 + 6 * V n 2 + 2 * V n 3 + 2 * V n 4 + V n 5 + 3 * V n 6 + V n 7 + 2 * V n 8 + 3 * V n 9 + V n 10 + V n 11 + V n 12 + V n 13 + V n 14 + V n 15
  | n + 1, 12 => V n 1 + 2 * V n 3 + V n 5 + V n 6 + 2 * V n 7 + V n 17
  | n + 1, 13 => 3 * V n 1 + V n 2 + 2 * V n 3 + V n 5 + 2 * V n 6 + 2 * V n 7 + 2 * V n 8 + V n 9 + V n 17 + V n 18
  | n + 1, 14 => 2 * V n 1 + V n 2 + V n 3 + V n 5 + 3 * V n 6 + V n 7 + 2 * V n 8 + 3 * V n 9 + V n 14 + V n 15
  | n + 1, 15 => V n 5 + 3 * V n 6 + 3 * V n 9 + V n 15
  | n + 1, 16 => 32 * V n 0
  | n + 1, 17 => 2 * V n 1 + V n 3 + V n 5 + 2 * V n 6 + V n 9 + V n 12
  | n + 1, 18 => 3 * V n 1 + 2 * V n 2 + V n 3 + V n 5 + 3 * V n 6 + 3 * V n 9 + V n 12 + V n 13 + V n 15
  | _ + 1, _ => 0

theorem cls2_lt : ∀ s t : R, cls2 s t < 19 := by decide +kernel

theorem sum_clsf (f : R → ℕ) (hf : ∀ t, f t < 19) (g : ℕ → ℕ) (P : R → Prop) [DecidablePred P] :
    (∑ t : R, if P t then g (f t) else 0) =
      ∑ c ∈ Finset.range 19, (Finset.univ.filter (fun t : R => f t = c ∧ P t)).card * g c := by
  have h1 : ∀ t : R, (if P t then g (f t) else 0) =
      ∑ c ∈ Finset.range 19, if f t = c ∧ P t then g c else 0 := by
    intro t
    rw [Finset.sum_eq_single (f t)]
    · by_cases hp : P t <;> simp [hp]
    · intro c _ hc
      rw [if_neg]
      exact fun h => hc h.1.symm
    · intro h
      exact absurd (Finset.mem_range.mpr (hf t)) h
  rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

theorem code_lt : ∀ s : R, code s < 32 := by decide +kernel

theorem cnt_0 : ∀ s t : R, code s / 4 = 0 → ∀ c < 19,
    (Finset.univ.filter (fun u : R => cls2 t u = c ∧ (ok s ∧ compat s t ∧ tri s t u))).card =
      Mt (cls2 s t) c := by
  decide +kernel

theorem cnt_1 : ∀ s t : R, code s / 4 = 1 → ∀ c < 19,
    (Finset.univ.filter (fun u : R => cls2 t u = c ∧ (ok s ∧ compat s t ∧ tri s t u))).card =
      Mt (cls2 s t) c := by
  decide +kernel

theorem cnt_2 : ∀ s t : R, code s / 4 = 2 → ∀ c < 19,
    (Finset.univ.filter (fun u : R => cls2 t u = c ∧ (ok s ∧ compat s t ∧ tri s t u))).card =
      Mt (cls2 s t) c := by
  decide +kernel

theorem cnt_3 : ∀ s t : R, code s / 4 = 3 → ∀ c < 19,
    (Finset.univ.filter (fun u : R => cls2 t u = c ∧ (ok s ∧ compat s t ∧ tri s t u))).card =
      Mt (cls2 s t) c := by
  decide +kernel

theorem cnt_4 : ∀ s t : R, code s / 4 = 4 → ∀ c < 19,
    (Finset.univ.filter (fun u : R => cls2 t u = c ∧ (ok s ∧ compat s t ∧ tri s t u))).card =
      Mt (cls2 s t) c := by
  decide +kernel

theorem cnt_5 : ∀ s t : R, code s / 4 = 5 → ∀ c < 19,
    (Finset.univ.filter (fun u : R => cls2 t u = c ∧ (ok s ∧ compat s t ∧ tri s t u))).card =
      Mt (cls2 s t) c := by
  decide +kernel

theorem cnt_6 : ∀ s t : R, code s / 4 = 6 → ∀ c < 19,
    (Finset.univ.filter (fun u : R => cls2 t u = c ∧ (ok s ∧ compat s t ∧ tri s t u))).card =
      Mt (cls2 s t) c := by
  decide +kernel

theorem cnt_7 : ∀ s t : R, code s / 4 = 7 → ∀ c < 19,
    (Finset.univ.filter (fun u : R => cls2 t u = c ∧ (ok s ∧ compat s t ∧ tri s t u))).card =
      Mt (cls2 s t) c := by
  decide +kernel

theorem cnt : ∀ s t : R, ∀ c < 19,
    (Finset.univ.filter (fun u : R => cls2 t u = c ∧ (ok s ∧ compat s t ∧ tri s t u))).card =
      Mt (cls2 s t) c := by
  intro s t
  have hq : code s / 4 < 8 := by
    have := code_lt s
    omega
  interval_cases h : code s / 4 <;>
    first
      | exact cnt_0 s t h
      | exact cnt_1 s t h
      | exact cnt_2 s t h
      | exact cnt_3 s t h
      | exact cnt_4 s t h
      | exact cnt_5 s t h
      | exact cnt_6 s t h
      | exact cnt_7 s t h

theorem cnt0 : ∀ s t : R, (if (ok s ∧ ok t) ∧ compat s t then 1 else 0) = V 0 (cls2 s t) := by
  decide +kernel

theorem tcnt : ∀ c < 19, (∑ s : R, (Finset.univ.filter (fun t : R => cls2 s t = c ∧ ini s)).card) =
    ([512, 76, 92, 24, 52, 16, 56, 20, 36, 64, 4, 4, 4, 4, 16, 24, 12, 4, 4] : List ℕ).getD c 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem step (n : ℕ) : ∀ i < 19, (∑ c ∈ Finset.range 19, Mt i c * V n c) = V (n + 1) i := by
  intro i hi
  interval_cases i <;> simp [Finset.sum_range_succ, Mt, V]

set_option maxHeartbeats 0 in
theorem F2_eq (n : ℕ) : ∀ s t : R, F2 n s t = V n (cls2 s t) := by
  induction n with
  | zero => intro s t; rw [F2_zero]; exact cnt0 s t
  | succ n ih =>
    intro s t
    rw [F2_succ]
    simp only [ih]
    rw [sum_clsf (cls2 t) (cls2_lt t) (V n) (fun u => ok s ∧ compat s t ∧ tri s t u),
      ← step n (cls2 s t) (cls2_lt s t)]
    apply Finset.sum_congr rfl
    intro c hc
    rw [cnt s t c (Finset.mem_range.mp hc)]

/-- U n: the number of arrays with n + 2 lines. -/
def U (n : ℕ) : ℕ := 512 * V n 0 + 76 * V n 1 + 92 * V n 2 + 24 * V n 3 + 52 * V n 4 + 16 * V n 5 + 56 * V n 6 + 20 * V n 7 + 36 * V n 8 + 64 * V n 9 + 4 * V n 10 + 4 * V n 11 + 4 * V n 12 + 4 * V n 13 + 16 * V n 14 + 24 * V n 15 + 12 * V n 16 + 4 * V n 17 + 4 * V n 18

theorem usum (n : ℕ) : (∑ c ∈ Finset.range 19, ([512, 76, 92, 24, 52, 16, 56, 20, 36, 64, 4, 4, 4, 4, 16, 24, 12, 4, 4] : List ℕ).getD c 0 * V n c) = U n := by
  simp [Finset.sum_range_succ, U]

theorem a_eq (n : ℕ) : a (n + 2) = U n := by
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
  simp only [F2_eq]
  rw [Finset.sum_congr rfl (fun s _ => sum_clsf (cls2 s) (cls2_lt s) (V n) (fun _ => ini s)),
    Finset.sum_comm, ← usum n]
  apply Finset.sum_congr rfl
  intro c hc
  rw [← Finset.sum_mul, tcnt c (Finset.mem_range.mp hc)]

theorem good1_iff (x : Fin 1 → R) : Good x ↔ ok (x 0) ∧ ini (x 0) := by
  unfold Good
  constructor
  · rintro ⟨h1, h3⟩
    exact ⟨h1 0, trivial⟩
  · rintro ⟨h1, -⟩
    exact ⟨fun i => by rw [Subsingleton.elim i 0]; exact h1,
      fun i j l hij hjl => by exfalso; have := i.isLt; have := j.isLt; omega⟩

theorem a_v1 : a 1 = 16 := by
  unfold a
  rw [Nat.card_congr (Equiv.subtypeEquivRight good1_iff), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply]
  decide +kernel

theorem up0 (n : ℕ) : U n = 512 * V n 0 + 76 * V n 1 + 92 * V n 2 + 24 * V n 3 + 52 * V n 4 + 16 * V n 5 + 56 * V n 6 + 20 * V n 7 + 36 * V n 8 + 64 * V n 9 + 4 * V n 10 + 4 * V n 11 + 4 * V n 12 + 4 * V n 13 + 16 * V n 14 + 24 * V n 15 + 12 * V n 16 + 4 * V n 17 + 4 * V n 18 := rfl

theorem up1 (n : ℕ) : U (n + 1) = 2304 * V n 0 + 144 * V n 1 + 60 * V n 2 + 112 * V n 3 + 8 * V n 4 + 256 * V n 5 + 448 * V n 6 + 96 * V n 7 + 88 * V n 8 + 256 * V n 9 + 8 * V n 10 + 4 * V n 11 + 16 * V n 12 + 8 * V n 13 + 20 * V n 14 + 48 * V n 15 + 8 * V n 17 + 4 * V n 18 := by
  rw [up0 (n + 1)]
  simp only [V]
  ring

theorem up2 (n : ℕ) : U (n + 2) = 1408 * V n 0 + 252 * V n 1 + 76 * V n 2 + 288 * V n 3 + 8 * V n 4 + 1260 * V n 5 + 1524 * V n 6 + 264 * V n 7 + 160 * V n 8 + 596 * V n 9 + 12 * V n 10 + 4 * V n 11 + 24 * V n 12 + 8 * V n 13 + 24 * V n 14 + 76 * V n 15 + 24 * V n 17 + 8 * V n 18 := by
  rw [show n + 2 = (n + 1) + 1 from rfl, up1 (n + 1)]
  simp only [V]
  ring

theorem up3 (n : ℕ) : U (n + 3) = 2320 * V n 0 + 400 * V n 1 + 96 * V n 2 + 576 * V n 3 + 8 * V n 4 + 3984 * V n 5 + 3748 * V n 6 + 528 * V n 7 + 244 * V n 8 + 1136 * V n 9 + 16 * V n 10 + 4 * V n 11 + 48 * V n 12 + 12 * V n 13 + 28 * V n 14 + 112 * V n 15 + 32 * V n 17 + 8 * V n 18 := by
  rw [show n + 3 = (n + 1) + 2 from rfl, up2 (n + 1)]
  simp only [V]
  ring

theorem up4 (n : ℕ) : U (n + 4) = 3648 * V n 0 + 560 * V n 1 + 112 * V n 2 + 1000 * V n 3 + 8 * V n 4 + 9900 * V n 5 + 7660 * V n 6 + 940 * V n 7 + 348 * V n 8 + 1896 * V n 9 + 20 * V n 10 + 4 * V n 11 + 60 * V n 12 + 12 * V n 13 + 32 * V n 14 + 152 * V n 15 + 60 * V n 17 + 12 * V n 18 := by
  rw [show n + 4 = (n + 1) + 3 from rfl, up3 (n + 1)]
  simp only [V]
  ring

theorem up5 (n : ℕ) : U (n + 5) = 5264 * V n 0 + 768 * V n 1 + 132 * V n 2 + 1584 * V n 3 + 8 * V n 4 + 21096 * V n 5 + 13932 * V n 6 + 1488 * V n 7 + 464 * V n 8 + 2936 * V n 9 + 24 * V n 10 + 4 * V n 11 + 96 * V n 12 + 16 * V n 13 + 36 * V n 14 + 200 * V n 15 + 72 * V n 17 + 12 * V n 18 := by
  rw [show n + 5 = (n + 1) + 4 from rfl, up4 (n + 1)]
  simp only [V]
  ring

theorem up6 (n : ℕ) : U (n + 6) = 7424 * V n 0 + 980 * V n 1 + 148 * V n 2 + 2352 * V n 3 + 8 * V n 4 + 40376 * V n 5 + 23296 * V n 6 + 2240 * V n 7 + 600 * V n 8 + 4268 * V n 9 + 28 * V n 10 + 4 * V n 11 + 112 * V n 12 + 16 * V n 13 + 40 * V n 14 + 252 * V n 15 + 112 * V n 17 + 16 * V n 18 := by
  rw [show n + 6 = (n + 1) + 5 from rfl, up5 (n + 1)]
  simp only [V]
  ring

theorem kry (n : ℕ) :
    (-8032 * (V n 0 : ℚ) - 236 * (V n 1 : ℚ) - 12 * (V n 2 : ℚ) + 44 * (V n 4 : ℚ) - 128 * (V n 6 : ℚ) + 256 * (V n 7 : ℚ) + 64 * (V n 8 : ℚ) - 160 * (V n 9 : ℚ) - 256 * (V n 12 : ℚ) - 64 * (V n 13 : ℚ) - 32 * (V n 15 : ℚ) + 12 * (V n 16 : ℚ) + 256 * (V n 17 : ℚ) + 64 * (V n 18 : ℚ) = 0) ∧
    (48 * (V n 0 : ℚ) + 320 * (V n 1 : ℚ) + 64 * (V n 2 : ℚ) + 160 * (V n 6 : ℚ) - 320 * (V n 7 : ℚ) - 64 * (V n 8 : ℚ) + 192 * (V n 9 : ℚ) + 320 * (V n 12 : ℚ) + 64 * (V n 13 : ℚ) + 32 * (V n 15 : ℚ) - 320 * (V n 17 : ℚ) - 64 * (V n 18 : ℚ) = 0) ∧
    (1792 * (V n 0 : ℚ) - 384 * (V n 1 : ℚ) - 64 * (V n 2 : ℚ) - 192 * (V n 6 : ℚ) + 384 * (V n 7 : ℚ) + 64 * (V n 8 : ℚ) - 224 * (V n 9 : ℚ) - 384 * (V n 12 : ℚ) - 64 * (V n 13 : ℚ) - 32 * (V n 15 : ℚ) + 384 * (V n 17 : ℚ) + 64 * (V n 18 : ℚ) = 0) ∧
    (-2048 * (V n 0 : ℚ) + 448 * (V n 1 : ℚ) + 64 * (V n 2 : ℚ) + 224 * (V n 6 : ℚ) - 448 * (V n 7 : ℚ) - 64 * (V n 8 : ℚ) + 256 * (V n 9 : ℚ) + 448 * (V n 12 : ℚ) + 64 * (V n 13 : ℚ) + 32 * (V n 15 : ℚ) - 448 * (V n 17 : ℚ) - 64 * (V n 18 : ℚ) = 0) := by
  induction n with
  | zero => norm_num [V]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [V]; push_cast; linear_combination h1
    · simp only [V]; push_cast; linear_combination h2
    · simp only [V]; push_cast; linear_combination h3
    · simp only [V]; push_cast; linear_combination ((-1 : ℚ) / 1) * h2 + ((-2 : ℚ) / 1) * h3

theorem a_v2 : a 2 = 256 := by
  rw [show a 2 = U 0 from a_eq _]; decide +kernel

theorem a_v3 : a 3 = 1260 := by
  rw [show a 3 = U 1 from a_eq _]; decide +kernel

theorem a_v4 : a 4 = 3984 := by
  rw [show a 4 = U 2 from a_eq _]; decide +kernel

theorem a_v5 : a 5 = 9900 := by
  rw [show a 5 = U 3 from a_eq _]; decide +kernel

theorem a_v6 : a 6 = 21096 := by
  rw [show a 6 = U 4 from a_eq _]; decide +kernel

theorem a_v7 : a 7 = 40376 := by
  rw [show a 7 = U 5 from a_eq _]; decide +kernel

set_option maxHeartbeats 0 in
theorem a_rec : ∀ m : ℕ, 7 ≤ m → (a m : ℤ) = 6 * (a (m - 1) : ℤ) - 15 * (a (m - 2) : ℤ) + 20 * (a (m - 3) : ℤ) - 15 * (a (m - 4) : ℤ) + 6 * (a (m - 5) : ℤ) - (a (m - 6) : ℤ) := by
  intro m hm
  by_cases hlt : m < 8
  · interval_cases m <;> norm_num [a_v1, a_v2, a_v3, a_v4, a_v5, a_v6, a_v7]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
  rw [show k + 8 - 1 = k + 7 by omega, show k + 8 - 2 = k + 6 by omega, show k + 8 - 3 = k + 5 by omega, show k + 8 - 4 = k + 4 by omega, show k + 8 - 5 = k + 3 by omega, show k + 8 - 6 = k + 2 by omega]
  rw [show a (k + 8) = U (k + 6) from a_eq _, show a (k + 7) = U (k + 5) from a_eq _, show a (k + 6) = U (k + 4) from a_eq _, show a (k + 5) = U (k + 3) from a_eq _, show a (k + 4) = U (k + 2) from a_eq _, show a (k + 3) = U (k + 1) from a_eq _, show a (k + 2) = U (k) from a_eq _]
  rw [up6 k, up5 k, up4 k, up3 k, up2 k, up1 k, up0 k]
  push_cast
  have h := (kry k).1
  have hz : -8032 * (V k 0 : ℤ) - 236 * (V k 1 : ℤ) - 12 * (V k 2 : ℤ) + 44 * (V k 4 : ℤ) - 128 * (V k 6 : ℤ) + 256 * (V k 7 : ℤ) + 64 * (V k 8 : ℤ) - 160 * (V k 9 : ℤ) - 256 * (V k 12 : ℤ) - 64 * (V k 13 : ℤ) - 32 * (V k 15 : ℤ) + 12 * (V k 16 : ℤ) + 256 * (V k 17 : ℤ) + 64 * (V k 18 : ℤ) = 0 := by exact_mod_cast h
  linear_combination hz

theorem gf_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  set F' := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  have e1 : F' * ((1 - PowerSeries.X) ^ 6) = F' - PowerSeries.C (6 : ℚ) * (PowerSeries.X ^ 1 * F') + PowerSeries.C (15 : ℚ) * (PowerSeries.X ^ 2 * F') - PowerSeries.C (20 : ℚ) * (PowerSeries.X ^ 3 * F') + PowerSeries.C (15 : ℚ) * (PowerSeries.X ^ 4 * F') - PowerSeries.C (6 : ℚ) * (PowerSeries.X ^ 5 * F') + PowerSeries.C (1 : ℚ) * (PowerSeries.X ^ 6 * F') := by
    simp only [map_ofNat, map_one]
    ring
  have e2 : (4 * PowerSeries.X * (2 - PowerSeries.X) * (2 + 21 * PowerSeries.X + 6 * PowerSeries.X ^ 2 - 4 * PowerSeries.X ^ 3) : PowerSeries ℚ) = PowerSeries.C (16 : ℚ) * PowerSeries.X ^ 1 + PowerSeries.C (160 : ℚ) * PowerSeries.X ^ 2 - PowerSeries.C (36 : ℚ) * PowerSeries.X ^ 3 - PowerSeries.C (56 : ℚ) * PowerSeries.X ^ 4 + PowerSeries.C (16 : ℚ) * PowerSeries.X ^ 5 := by
    simp only [map_ofNat, map_one]
    ring
  rw [e1, e2]
  ext n
  simp only [F', map_sub, map_add, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, PowerSeries.coeff_C]
  by_cases hn : n ≤ 6
  · interval_cases n <;> norm_num [a_v1, a_v2, a_v3, a_v4, a_v5, a_v6]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 7 := ⟨n - 7, by omega⟩
    have h := a_rec (j + 7) (by omega)
    rw [show j + 7 - 1 = j + 6 by omega, show j + 7 - 2 = j + 5 by omega, show j + 7 - 3 = j + 4 by omega, show j + 7 - 4 = j + 3 by omega, show j + 7 - 5 = j + 2 by omega, show j + 7 - 6 = j + 1 by omega] at h
    have q : (a (j + 7) : ℚ) = 6 * (a (j + 6) : ℚ) - 15 * (a (j + 5) : ℚ) + 20 * (a (j + 4) : ℚ) - 15 * (a (j + 3) : ℚ) + 6 * (a (j + 2) : ℚ) - (a (j + 1) : ℚ) := by exact_mod_cast h
    simp
    linear_combination q

theorem closed0 : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (5 / 6) * (n : ℚ) ^ 5 + 9 * (n : ℚ) ^ 4 + (91 / 6) * (n : ℚ) ^ 3 - 9 * (n : ℚ) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hlt : n < 7
    · interval_cases n <;> norm_num [a_v1, a_v2, a_v3, a_v4, a_v5, a_v6]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
      have h1 := ih (k + 6) (by omega) (by omega)
      have h2 := ih (k + 5) (by omega) (by omega)
      have h3 := ih (k + 4) (by omega) (by omega)
      have h4 := ih (k + 3) (by omega) (by omega)
      have h5 := ih (k + 2) (by omega) (by omega)
      have h6 := ih (k + 1) (by omega) (by omega)
      have hr := a_rec (k + 7) (by omega)
      rw [show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega, show k + 7 - 3 = k + 4 by omega, show k + 7 - 4 = k + 3 by omega, show k + 7 - 5 = k + 2 by omega, show k + 7 - 6 = k + 1 by omega] at hr
      have q : (a (k + 7) : ℚ) = 6 * (a (k + 6) : ℚ) - 15 * (a (k + 5) : ℚ) + 20 * (a (k + 4) : ℚ) - 15 * (a (k + 3) : ℚ) + 6 * (a (k + 2) : ℚ) - (a (k + 1) : ℚ) := by exact_mod_cast hr
      rw [q, h1, h2, h3, h4, h5, h6]
      push_cast
      ring

end OMAA208284Helpers

open OMA.S_oeis_a208284 OMAA208284Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a208284.main :=
  ⟨a_rec, gf_eq, closed0⟩
