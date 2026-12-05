import OMAStatements.S_oeis_a251133
import Mathlib

-- Proof of the formulas of OEIS A251133 (statement by @ivillar).
-- Idea: the conditions only involve consecutive lines, so the count is a walk count on lines (transfer matrix).
-- The lines are grouped into 69 classes such that the number of successors in each class depends only on the class
-- (checked by decide); the class counts V n c then satisfy an explicit linear system, from which the recurrence
-- follows by linear algebra, and the g.f. and the closed form follow from the recurrence and initial values.

namespace OMAA251133Helpers

open OMA.S_oeis_a251133

/-- The lines of the array (the states of the transfer matrix). -/
abbrev R := Fin 5 → Fin 3

instance (u v : R) : Decidable (BlockOK u v) := by unfold BlockOK; infer_instance

abbrev ok (_r : R) : Prop := True

abbrev ini (_r : R) : Prop := True

/-- Quantifier-free form of `BlockOK`: the condition for each of the 4 pairs of consecutive columns. -/
def BlockFast (u v : Fin 5 → Fin 3) : Prop :=
  ((u 0 : ℕ) + (v 1 : ℕ) ≤ max (u 1 : ℕ) (v 0 : ℕ)) ∧
  ((u 1 : ℕ) + (v 2 : ℕ) ≤ max (u 2 : ℕ) (v 1 : ℕ)) ∧
  ((u 2 : ℕ) + (v 3 : ℕ) ≤ max (u 3 : ℕ) (v 2 : ℕ)) ∧
  ((u 3 : ℕ) + (v 4 : ℕ) ≤ max (u 4 : ℕ) (v 3 : ℕ))

instance (u v : Fin 5 → Fin 3) : Decidable (BlockFast u v) := by unfold BlockFast; infer_instance

theorem blk_iff (u v : Fin 5 → Fin 3) : BlockOK u v ↔ BlockFast u v := by
  unfold BlockOK BlockFast
  constructor
  · intro h
    exact ⟨h 0 1 (by decide), h 1 2 (by decide), h 2 3 (by decide), h 3 4 (by decide)⟩
  · rintro ⟨h0, h1, h2, h3⟩ i i' e1
    have hi : (i : ℕ) < 4 := by have := i'.isLt; omega
    have hi1 : (i : ℕ) + 1 < 5 := by omega
    have e1' : i' = ⟨i + 1, hi1⟩ := Fin.ext e1
    subst e1'
    obtain ⟨iv, hiv⟩ := i
    have hi' : iv < 4 := hi
    interval_cases iv
    · exact h0
    · exact h1
    · exact h2
    · exact h3

abbrev compat (r s : R) : Prop := BlockFast r s

abbrev Walk {n : ℕ} (x : Fin (n + 1) → R) : Prop :=
  (∀ i, ok (x i)) ∧ ∀ i : Fin n, compat (x i.castSucc) (x i.succ)

theorem walk_cons (n : ℕ) (r : R) (y : Fin (n + 1) → R) :
    Walk (Fin.cons r y : Fin (n + 2) → R) ↔ ok r ∧ compat r (y 0) ∧ Walk y := by
  simp only [Walk, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero,
    ← Fin.succ_castSucc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨h1, ?_, h2, h4⟩
    simpa using h3
  · rintro ⟨h1, h3, h2, h4⟩
    refine ⟨⟨h1, h2⟩, ?_, h4⟩
    simpa using h3

def F (n : ℕ) (s : R) : ℕ := ∑ y : Fin (n + 1) → R, if Walk y ∧ y 0 = s then 1 else 0

theorem F_zero (s : R) : F 0 s = if ok s then 1 else 0 := by
  unfold F
  rw [← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  have h : ∀ r : R, (if Walk ((Equiv.funUnique (Fin 1) R).symm r) ∧
      (Equiv.funUnique (Fin 1) R).symm r 0 = s then 1 else 0) = if r = s then (if ok s then 1 else 0) else 0 := by
    intro r
    simp only [Equiv.funUnique_symm_apply, Walk, IsEmpty.forall_iff, and_true]
    by_cases hr : r = s
    · subst hr; simp
    · simp [hr]
  rw [Finset.sum_congr rfl (fun r _ => h r), Finset.sum_ite_eq']
  simp

theorem F_succ (n : ℕ) (s : R) :
    F (n + 1) s = ∑ t : R, if ok s ∧ compat s t then F n t else 0 := by
  have lhs : F (n + 1) s = ∑ y : Fin (n + 1) → R, if ok s ∧ compat s (y 0) ∧ Walk y then 1 else 0 := by
    unfold F
    rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => R)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    have h : ∀ r : R, (if Walk ((Fin.consEquiv (fun _ : Fin (n + 2) => R)) (r, y)) ∧
        (Fin.consEquiv (fun _ : Fin (n + 2) => R)) (r, y) 0 = s then 1 else 0) =
        if r = s then (if ok s ∧ compat s (y 0) ∧ Walk y then 1 else 0) else 0 := by
      intro r
      rw [show (Fin.consEquiv (fun _ : Fin (n + 2) => R)) (r, y) = (Fin.cons r y : Fin (n + 2) → R)
        from rfl]
      simp only [walk_cons, Fin.cons_zero]
      by_cases hr : r = s
      · subst hr
        rw [if_pos rfl]
        exact if_congr ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩ rfl rfl
      · rw [if_neg hr, if_neg (show ¬((ok r ∧ compat r (y 0) ∧ Walk y) ∧ r = s) from fun h => hr h.2)]
    rw [Finset.sum_congr rfl (fun r _ => h r), Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  rw [lhs]
  unfold F
  have h2 : ∀ t : R, (if ok s ∧ compat s t then
      ∑ y : Fin (n + 1) → R, (if Walk y ∧ y 0 = t then 1 else 0) else 0) =
      ∑ y : Fin (n + 1) → R, if y 0 = t then (if ok s ∧ compat s (y 0) ∧ Walk y then 1 else 0) else 0 := by
    intro t
    split_ifs with ht
    · apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y 0 = t
      · subst hy
        rw [if_pos (rfl : y 0 = y 0)]
        exact if_congr ⟨fun h => ⟨ht.1, ht.2, h.1⟩, fun h => ⟨h.2.2, rfl⟩⟩ rfl rfl
      · rw [if_neg hy, if_neg (show ¬(Walk y ∧ y 0 = t) from fun h => hy h.2)]
    · symm
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : y 0 = t
      · subst hy; rw [if_pos rfl, if_neg (fun h => ht ⟨h.1, h.2.1⟩)]
      · rw [if_neg hy]
  rw [Finset.sum_congr rfl (fun t _ => h2 t), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

theorem good_iff (n : ℕ) (x : Fin (n + 1) → R) : Good x ↔ Walk x ∧ ini (x 0) := by
  unfold Good
  constructor
  · intro h2
    exact ⟨⟨fun _ => trivial, fun i => (blk_iff _ _).mp (h2 i.castSucc i.succ (by simp))⟩, trivial⟩
  · rintro ⟨⟨-, h2⟩, -⟩
    intro i j hij
    have hi : (i : ℕ) < n := by have := j.isLt; omega
    have e1 : (⟨i, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
    have e2 : (⟨i, hi⟩ : Fin n).succ = j := Fin.ext (by simp [hij])
    have := h2 ⟨i, hi⟩
    rw [e1, e2] at this
    exact (blk_iff _ _).mpr (this)

/-- The class table, indexed by the entries of a line. -/
noncomputable def clsT : List (List (List (List (List ℕ)))) :=
  [[[[[0, 1, 2], [3, 4, 5], [6, 6, 7]], [[8, 9, 10], [11, 12, 13], [14, 14, 15]], [[16, 17, 18], [14, 16, 17], [14, 14, 19]]], [[[20, 21, 22], [23, 24, 25], [23, 23, 26]], [[11, 27, 28], [14, 29, 30], [14, 14, 31]], [[14, 14, 14], [14, 14, 14], [14, 14, 32]]], [[[33, 34, 35], [33, 36, 37], [33, 33, 38]], [[14, 14, 14], [14, 33, 34], [14, 14, 36]], [[14, 14, 14], [14, 14, 14], [14, 14, 39]]]], [[[[40, 41, 42], [43, 44, 45], [43, 43, 46]], [[47, 48, 49], [14, 50, 51], [14, 14, 52]], [[47, 48, 49], [14, 47, 48], [14, 14, 53]]], [[[11, 27, 28], [11, 27, 54], [11, 11, 28]], [[14, 14, 14], [14, 55, 56], [14, 14, 57]], [[14, 14, 14], [14, 14, 14], [14, 14, 58]]], [[[14, 14, 14], [14, 14, 14], [14, 14, 14]], [[14, 14, 14], [14, 14, 14], [14, 14, 14]], [[14, 14, 14], [14, 14, 14], [14, 14, 59]]]], [[[[60, 61, 62], [60, 63, 64], [60, 60, 65]], [[60, 61, 62], [14, 63, 66], [14, 14, 67]], [[60, 61, 62], [14, 60, 61], [14, 14, 65]]], [[[14, 14, 14], [14, 14, 14], [14, 14, 14]], [[14, 14, 14], [14, 60, 61], [14, 14, 63]], [[14, 14, 14], [14, 14, 14], [14, 14, 63]]], [[[14, 14, 14], [14, 14, 14], [14, 14, 14]], [[14, 14, 14], [14, 14, 14], [14, 14, 14]], [[14, 14, 14], [14, 14, 14], [14, 14, 68]]]]]

/-- The class of a line: lines of the same class have the same number of successors in each class. -/
noncomputable def cls (r : R) : ℕ := (((((clsT).getD (r 0 : ℕ) []).getD (r 1 : ℕ) []).getD (r 2 : ℕ) []).getD (r 3 : ℕ) []).getD (r 4 : ℕ) 0

/-- Mt i j: the number of successors in class j of a line of class i. -/
noncomputable def Mt (i j : ℕ) : ℕ :=
  (([[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1],
    [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1],
    [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 2, 1, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 8, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 12, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 12, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 9, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 5, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD i []).getD j 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- V n c: the number of walks of n + 1 lines starting at a given line of class c. -/
noncomputable def V : ℕ → ℕ → ℕ
  | 0, c => ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℕ).getD c 0
  | n + 1, c => ([0 + V n 0 + V n 11 + 14 * V n 14 + V n 40 + V n 55 + 2 * V n 60 + V n 68,
0 + V n 0 + V n 1 + V n 11 + 20 * V n 14 + V n 27 + V n 40 + V n 41 + V n 55 + 2 * V n 60 + V n 61 + V n 68,
0 + V n 0 + V n 1 + V n 2 + V n 11 + 28 * V n 14 + V n 27 + V n 28 + V n 40 + V n 41 + V n 42 + V n 55 + V n 56 + 2 * V n 60 + 2 * V n 61 + V n 62 + V n 68,
0 + V n 3 + V n 11 + 8 * V n 14 + V n 43 + V n 60,
0 + V n 0 + V n 3 + 2 * V n 11 + 14 * V n 14 + V n 40 + V n 43 + 2 * V n 60,
0 + V n 0 + V n 1 + V n 3 + V n 4 + 2 * V n 11 + 24 * V n 14 + 2 * V n 27 + V n 40 + V n 41 + V n 43 + V n 44 + V n 55 + 3 * V n 60 + V n 61 + V n 63,
0 + V n 6 + V n 11 + 6 * V n 14 + V n 43 + V n 60,
0 + V n 0 + V n 3 + V n 6 + 3 * V n 11 + 18 * V n 14 + V n 40 + 2 * V n 43 + 3 * V n 60,
0 + V n 8 + 6 * V n 14 + V n 47 + V n 60,
0 + V n 8 + V n 9 + 10 * V n 14 + V n 47 + V n 48 + V n 60 + V n 61,
0 + V n 8 + V n 9 + V n 10 + 15 * V n 14 + V n 47 + V n 48 + V n 49 + V n 60 + V n 61 + V n 62,
0 + V n 14,
0 + V n 0 + V n 8 + V n 11 + 7 * V n 14 + V n 40 + V n 47 + 2 * V n 60,
0 + V n 0 + V n 1 + V n 8 + V n 9 + V n 11 + 14 * V n 14 + V n 27 + V n 40 + V n 41 + V n 47 + V n 48 + 2 * V n 60 + 2 * V n 61,
0,
0 + V n 0 + V n 3 + V n 8 + 3 * V n 11 + 14 * V n 14 + V n 40 + V n 43 + V n 47 + 3 * V n 60,
0 + 3 * V n 14 + V n 16 + V n 47 + V n 60,
0 + 6 * V n 14 + V n 16 + V n 17 + V n 47 + V n 48 + V n 60 + V n 61,
0 + 9 * V n 14 + V n 16 + V n 17 + V n 18 + V n 47 + V n 48 + V n 49 + V n 60 + V n 61 + V n 62,
0 + V n 0 + V n 8 + V n 11 + 8 * V n 14 + V n 16 + V n 40 + 2 * V n 47 + 3 * V n 60,
0 + V n 11 + 5 * V n 14 + V n 20,
0 + V n 11 + 8 * V n 14 + V n 20 + V n 21 + V n 27,
0 + V n 11 + 12 * V n 14 + V n 20 + V n 21 + V n 22 + V n 27 + V n 28,
0 + V n 11 + 3 * V n 14 + V n 23,
0 + 2 * V n 11 + 6 * V n 14 + V n 20 + V n 23,
0 + 2 * V n 11 + 12 * V n 14 + V n 20 + V n 21 + V n 23 + V n 24 + 2 * V n 27,
0 + 3 * V n 11 + 9 * V n 14 + V n 20 + 2 * V n 23,
0 + 2 * V n 14,
0 + 3 * V n 14,
0 + V n 0 + V n 11 + 3 * V n 14 + V n 20 + V n 40 + V n 60,
0 + V n 0 + V n 1 + V n 11 + 6 * V n 14 + V n 20 + V n 21 + V n 27 + V n 40 + V n 41 + V n 60 + V n 61,
0 + V n 0 + V n 3 + 2 * V n 11 + 6 * V n 14 + V n 20 + V n 23 + V n 40 + V n 43 + 2 * V n 60,
0 + V n 0 + V n 8 + 2 * V n 11 + 5 * V n 14 + V n 20 + V n 40 + V n 47 + 2 * V n 60,
0 + 2 * V n 14 + V n 33,
0 + 4 * V n 14 + V n 33 + V n 34,
0 + 6 * V n 14 + V n 33 + V n 34 + V n 35,
0 + 4 * V n 14 + 2 * V n 33,
0 + 8 * V n 14 + 2 * V n 33 + V n 34 + V n 36,
0 + 6 * V n 14 + 3 * V n 33,
0 + V n 0 + V n 11 + 3 * V n 14 + V n 20 + V n 33 + V n 40 + V n 60,
0 + 3 * V n 14 + V n 40 + 2 * V n 60,
0 + 5 * V n 14 + V n 40 + V n 41 + 2 * V n 60 + V n 61,
0 + 7 * V n 14 + V n 40 + V n 41 + V n 42 + 2 * V n 60 + 2 * V n 61 + V n 62,
0 + 2 * V n 14 + V n 43 + V n 60,
0 + 4 * V n 14 + V n 40 + V n 43 + 2 * V n 60,
0 + 7 * V n 14 + V n 40 + V n 41 + V n 43 + V n 44 + 3 * V n 60 + V n 61 + V n 63,
0 + 6 * V n 14 + V n 40 + 2 * V n 43 + 3 * V n 60,
0 + V n 14 + V n 47 + V n 60,
0 + 2 * V n 14 + V n 47 + V n 48 + V n 60 + V n 61,
0 + 3 * V n 14 + V n 47 + V n 48 + V n 49 + V n 60 + V n 61 + V n 62,
0 + 2 * V n 14 + V n 40 + V n 47 + 2 * V n 60,
0 + 4 * V n 14 + V n 40 + V n 41 + V n 47 + V n 48 + 2 * V n 60 + 2 * V n 61,
0 + 6 * V n 14 + V n 40 + V n 43 + V n 47 + 3 * V n 60,
0 + 3 * V n 14 + V n 40 + 2 * V n 47 + 3 * V n 60,
0 + 4 * V n 14,
0 + V n 0 + V n 14 + V n 40 + V n 60,
0 + V n 0 + V n 1 + 2 * V n 14 + V n 40 + V n 41 + V n 60 + V n 61,
0 + V n 0 + V n 3 + 2 * V n 14 + V n 40 + V n 43 + 2 * V n 60,
0 + V n 0 + V n 8 + 2 * V n 14 + V n 40 + V n 47 + 2 * V n 60,
0 + V n 0 + V n 11 + V n 14 + V n 20 + V n 40 + V n 60,
0 + V n 60,
0 + V n 60 + V n 61,
0 + V n 60 + V n 61 + V n 62,
0 + 2 * V n 60,
0 + 2 * V n 60 + V n 61 + V n 63,
0 + 3 * V n 60,
0 + 2 * V n 60 + 2 * V n 61,
0 + V n 14 + 3 * V n 60,
0 + V n 0 + V n 40 + V n 60] : List ℕ).getD c 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s0 (n : ℕ) : V (n + 1) 0 = V n 0 + V n 11 + 14 * V n 14 + V n 40 + V n 55 + 2 * V n 60 + V n 68 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s1 (n : ℕ) : V (n + 1) 1 = V n 0 + V n 1 + V n 11 + 20 * V n 14 + V n 27 + V n 40 + V n 41 + V n 55 + 2 * V n 60 + V n 61 + V n 68 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s2 (n : ℕ) : V (n + 1) 2 = V n 0 + V n 1 + V n 2 + V n 11 + 28 * V n 14 + V n 27 + V n 28 + V n 40 + V n 41 + V n 42 + V n 55 + V n 56 + 2 * V n 60 + 2 * V n 61 + V n 62 + V n 68 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s3 (n : ℕ) : V (n + 1) 3 = V n 3 + V n 11 + 8 * V n 14 + V n 43 + V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s4 (n : ℕ) : V (n + 1) 4 = V n 0 + V n 3 + 2 * V n 11 + 14 * V n 14 + V n 40 + V n 43 + 2 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s5 (n : ℕ) : V (n + 1) 5 = V n 0 + V n 1 + V n 3 + V n 4 + 2 * V n 11 + 24 * V n 14 + 2 * V n 27 + V n 40 + V n 41 + V n 43 + V n 44 + V n 55 + 3 * V n 60 + V n 61 + V n 63 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s6 (n : ℕ) : V (n + 1) 6 = V n 6 + V n 11 + 6 * V n 14 + V n 43 + V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s7 (n : ℕ) : V (n + 1) 7 = V n 0 + V n 3 + V n 6 + 3 * V n 11 + 18 * V n 14 + V n 40 + 2 * V n 43 + 3 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s8 (n : ℕ) : V (n + 1) 8 = V n 8 + 6 * V n 14 + V n 47 + V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s9 (n : ℕ) : V (n + 1) 9 = V n 8 + V n 9 + 10 * V n 14 + V n 47 + V n 48 + V n 60 + V n 61 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s10 (n : ℕ) : V (n + 1) 10 = V n 8 + V n 9 + V n 10 + 15 * V n 14 + V n 47 + V n 48 + V n 49 + V n 60 + V n 61 + V n 62 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s11 (n : ℕ) : V (n + 1) 11 = V n 14 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s12 (n : ℕ) : V (n + 1) 12 = V n 0 + V n 8 + V n 11 + 7 * V n 14 + V n 40 + V n 47 + 2 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s13 (n : ℕ) : V (n + 1) 13 = V n 0 + V n 1 + V n 8 + V n 9 + V n 11 + 14 * V n 14 + V n 27 + V n 40 + V n 41 + V n 47 + V n 48 + 2 * V n 60 + 2 * V n 61 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s14 (n : ℕ) : V (n + 1) 14 = 0 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s15 (n : ℕ) : V (n + 1) 15 = V n 0 + V n 3 + V n 8 + 3 * V n 11 + 14 * V n 14 + V n 40 + V n 43 + V n 47 + 3 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s16 (n : ℕ) : V (n + 1) 16 = 3 * V n 14 + V n 16 + V n 47 + V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s17 (n : ℕ) : V (n + 1) 17 = 6 * V n 14 + V n 16 + V n 17 + V n 47 + V n 48 + V n 60 + V n 61 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s18 (n : ℕ) : V (n + 1) 18 = 9 * V n 14 + V n 16 + V n 17 + V n 18 + V n 47 + V n 48 + V n 49 + V n 60 + V n 61 + V n 62 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s19 (n : ℕ) : V (n + 1) 19 = V n 0 + V n 8 + V n 11 + 8 * V n 14 + V n 16 + V n 40 + 2 * V n 47 + 3 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s20 (n : ℕ) : V (n + 1) 20 = V n 11 + 5 * V n 14 + V n 20 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s21 (n : ℕ) : V (n + 1) 21 = V n 11 + 8 * V n 14 + V n 20 + V n 21 + V n 27 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s22 (n : ℕ) : V (n + 1) 22 = V n 11 + 12 * V n 14 + V n 20 + V n 21 + V n 22 + V n 27 + V n 28 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s23 (n : ℕ) : V (n + 1) 23 = V n 11 + 3 * V n 14 + V n 23 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s24 (n : ℕ) : V (n + 1) 24 = 2 * V n 11 + 6 * V n 14 + V n 20 + V n 23 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s25 (n : ℕ) : V (n + 1) 25 = 2 * V n 11 + 12 * V n 14 + V n 20 + V n 21 + V n 23 + V n 24 + 2 * V n 27 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s26 (n : ℕ) : V (n + 1) 26 = 3 * V n 11 + 9 * V n 14 + V n 20 + 2 * V n 23 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s27 (n : ℕ) : V (n + 1) 27 = 2 * V n 14 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s28 (n : ℕ) : V (n + 1) 28 = 3 * V n 14 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s29 (n : ℕ) : V (n + 1) 29 = V n 0 + V n 11 + 3 * V n 14 + V n 20 + V n 40 + V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s30 (n : ℕ) : V (n + 1) 30 = V n 0 + V n 1 + V n 11 + 6 * V n 14 + V n 20 + V n 21 + V n 27 + V n 40 + V n 41 + V n 60 + V n 61 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s31 (n : ℕ) : V (n + 1) 31 = V n 0 + V n 3 + 2 * V n 11 + 6 * V n 14 + V n 20 + V n 23 + V n 40 + V n 43 + 2 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s32 (n : ℕ) : V (n + 1) 32 = V n 0 + V n 8 + 2 * V n 11 + 5 * V n 14 + V n 20 + V n 40 + V n 47 + 2 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s33 (n : ℕ) : V (n + 1) 33 = 2 * V n 14 + V n 33 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s34 (n : ℕ) : V (n + 1) 34 = 4 * V n 14 + V n 33 + V n 34 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s35 (n : ℕ) : V (n + 1) 35 = 6 * V n 14 + V n 33 + V n 34 + V n 35 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s36 (n : ℕ) : V (n + 1) 36 = 4 * V n 14 + 2 * V n 33 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s37 (n : ℕ) : V (n + 1) 37 = 8 * V n 14 + 2 * V n 33 + V n 34 + V n 36 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s38 (n : ℕ) : V (n + 1) 38 = 6 * V n 14 + 3 * V n 33 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s39 (n : ℕ) : V (n + 1) 39 = V n 0 + V n 11 + 3 * V n 14 + V n 20 + V n 33 + V n 40 + V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s40 (n : ℕ) : V (n + 1) 40 = 3 * V n 14 + V n 40 + 2 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s41 (n : ℕ) : V (n + 1) 41 = 5 * V n 14 + V n 40 + V n 41 + 2 * V n 60 + V n 61 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s42 (n : ℕ) : V (n + 1) 42 = 7 * V n 14 + V n 40 + V n 41 + V n 42 + 2 * V n 60 + 2 * V n 61 + V n 62 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s43 (n : ℕ) : V (n + 1) 43 = 2 * V n 14 + V n 43 + V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s44 (n : ℕ) : V (n + 1) 44 = 4 * V n 14 + V n 40 + V n 43 + 2 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s45 (n : ℕ) : V (n + 1) 45 = 7 * V n 14 + V n 40 + V n 41 + V n 43 + V n 44 + 3 * V n 60 + V n 61 + V n 63 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s46 (n : ℕ) : V (n + 1) 46 = 6 * V n 14 + V n 40 + 2 * V n 43 + 3 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s47 (n : ℕ) : V (n + 1) 47 = V n 14 + V n 47 + V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s48 (n : ℕ) : V (n + 1) 48 = 2 * V n 14 + V n 47 + V n 48 + V n 60 + V n 61 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s49 (n : ℕ) : V (n + 1) 49 = 3 * V n 14 + V n 47 + V n 48 + V n 49 + V n 60 + V n 61 + V n 62 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s50 (n : ℕ) : V (n + 1) 50 = 2 * V n 14 + V n 40 + V n 47 + 2 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s51 (n : ℕ) : V (n + 1) 51 = 4 * V n 14 + V n 40 + V n 41 + V n 47 + V n 48 + 2 * V n 60 + 2 * V n 61 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s52 (n : ℕ) : V (n + 1) 52 = 6 * V n 14 + V n 40 + V n 43 + V n 47 + 3 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s53 (n : ℕ) : V (n + 1) 53 = 3 * V n 14 + V n 40 + 2 * V n 47 + 3 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s54 (n : ℕ) : V (n + 1) 54 = 4 * V n 14 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s55 (n : ℕ) : V (n + 1) 55 = V n 0 + V n 14 + V n 40 + V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s56 (n : ℕ) : V (n + 1) 56 = V n 0 + V n 1 + 2 * V n 14 + V n 40 + V n 41 + V n 60 + V n 61 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s57 (n : ℕ) : V (n + 1) 57 = V n 0 + V n 3 + 2 * V n 14 + V n 40 + V n 43 + 2 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s58 (n : ℕ) : V (n + 1) 58 = V n 0 + V n 8 + 2 * V n 14 + V n 40 + V n 47 + 2 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s59 (n : ℕ) : V (n + 1) 59 = V n 0 + V n 11 + V n 14 + V n 20 + V n 40 + V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s60 (n : ℕ) : V (n + 1) 60 = V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s61 (n : ℕ) : V (n + 1) 61 = V n 60 + V n 61 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s62 (n : ℕ) : V (n + 1) 62 = V n 60 + V n 61 + V n 62 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s63 (n : ℕ) : V (n + 1) 63 = 2 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s64 (n : ℕ) : V (n + 1) 64 = 2 * V n 60 + V n 61 + V n 63 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s65 (n : ℕ) : V (n + 1) 65 = 3 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s66 (n : ℕ) : V (n + 1) 66 = 2 * V n 60 + 2 * V n 61 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s67 (n : ℕ) : V (n + 1) 67 = V n 14 + 3 * V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem V_s68 (n : ℕ) : V (n + 1) 68 = V n 0 + V n 40 + V n 60 := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]

theorem V_z (c : ℕ) : V 0 c = ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℕ).getD c 0 := rfl

theorem cls_lt : ∀ t : R, cls t < 69 := by decide +kernel

theorem sum_cls (g : ℕ → ℕ) (P : R → Prop) [DecidablePred P] :
    (∑ t : R, if P t then g (cls t) else 0) =
      ∑ c ∈ Finset.range 69, (Finset.univ.filter (fun t : R => cls t = c ∧ P t)).card * g c := by
  have h1 : ∀ t : R, (if P t then g (cls t) else 0) =
      ∑ c ∈ Finset.range 69, if cls t = c ∧ P t then g c else 0 := by
    intro t
    rw [Finset.sum_eq_single (cls t)]
    · by_cases hp : P t <;> simp [hp]
    · intro c _ hc
      rw [if_neg]
      exact fun h => hc h.1.symm
    · intro h
      exact absurd (Finset.mem_range.mpr (cls_lt t)) h
  rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

/-- The lines, numbered by their base-3 digits. -/
abbrev E : R ≃ Fin (3 ^ 5) := finFunctionFinEquiv

/-- The line with digit code x. -/
def dec (x : ℕ) : R := fun i => ⟨x / 3 ^ (i : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩

theorem E_symm (a : Fin (3 ^ 5)) : E.symm a = dec a := by
  funext i
  exact Fin.ext rfl

theorem dec_E (t : R) : dec (E t : ℕ) = t := by
  rw [← E_symm, Equiv.symm_apply_apply]

/-- mem c: the codes of the lines of class c. -/
noncomputable def mem (c : ℕ) : List ℕ :=
  ([[0],
    [81],
    [162],
    [27],
    [108],
    [189],
    [54, 135],
    [216],
    [9],
    [90],
    [171],
    [4, 12, 31, 36, 58, 139],
    [117],
    [198],
    [5, 7, 8, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 32, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 86, 88, 89, 94, 95, 96, 97, 98, 102, 103, 104, 105, 106, 107, 113, 115, 116, 124, 125, 129, 130, 131, 132, 133, 134, 140, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 167, 169, 170, 175, 176, 177, 178, 179, 183, 184, 185, 186, 187, 188, 194, 196, 197, 205, 206, 210, 211, 212, 213, 214, 215, 221, 223, 224, 232, 233],
    [225],
    [18, 126],
    [99, 207],
    [180],
    [234],
    [3],
    [84],
    [165],
    [30, 57, 138],
    [111],
    [192],
    [219],
    [85, 93, 112],
    [166, 174, 220],
    [120],
    [201],
    [228],
    [237],
    [6, 33, 60, 123, 141],
    [87, 204],
    [168],
    [114, 231],
    [195],
    [222],
    [240],
    [1],
    [82],
    [163],
    [28, 55, 136],
    [109],
    [190],
    [217],
    [10, 19, 127],
    [91, 100, 208],
    [172, 181],
    [118],
    [199],
    [226],
    [235],
    [193],
    [121],
    [202],
    [229],
    [238],
    [241],
    [2, 11, 20, 29, 56, 122, 128, 137],
    [83, 92, 101, 203, 209],
    [164, 173, 182],
    [110, 119, 230, 239],
    [191],
    [218, 236],
    [200],
    [227],
    [242]] : List (List ℕ)).getD c []

theorem mem_nodup : ∀ c < 69, (mem c).Nodup := by decide +kernel

theorem mem_sound : ∀ c < 69, ∀ x ∈ mem c, x < 3 ^ 5 ∧ cls (dec x) = c := by decide +kernel

theorem mem_complete : ∀ x < 3 ^ 5, x ∈ mem (cls (dec x)) := by decide +kernel

theorem card_cls (c : ℕ) (hc : c < 69) (P : R → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun u : R => cls u = c ∧ P u)).card =
      ((mem c).filter (fun x => P (dec x))).length := by
  have hn := List.toFinset_card_of_nodup ((mem_nodup c hc).filter (fun x => decide (P (dec x))))
  rw [← hn]
  apply Finset.card_bij (fun u _ => ((E u : Fin (3 ^ 5)) : ℕ))
  · intro u hu
    rw [Finset.mem_filter] at hu
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨?_, ?_⟩
    · have h := mem_complete (E u : ℕ) (E u).isLt
      rw [dec_E, hu.2.1] at h
      exact h
    · rw [dec_E]
      exact decide_eq_true hu.2.2
  · intro u1 _ u2 _ h
    exact E.injective (Fin.ext h)
  · intro x hx
    rw [List.mem_toFinset, List.mem_filter] at hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hs1, hs2⟩ := mem_sound c hc x hx1
    have e : E.symm ⟨x, hs1⟩ = dec x := E_symm ⟨x, hs1⟩
    have he : E (dec x) = ⟨x, hs1⟩ := (congrArg E e).symm.trans (Equiv.apply_symm_apply E ⟨x, hs1⟩)
    refine ⟨dec x, ?_, congrArg Fin.val he⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hs2, of_decide_eq_true hx2⟩

theorem cntL_0 : ∀ a < 3 ^ 5, a / 96 = 0 → ∀ c < 69,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_1 : ∀ a < 3 ^ 5, a / 96 = 1 → ∀ c < 69,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem cntL_2 : ∀ a < 3 ^ 5, a / 96 = 2 → ∀ c < 69,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  decide +kernel

theorem chunk_lt : ∀ a < 3 ^ 5, a / 96 < 3 := by decide +kernel

theorem cntL (a : ℕ) (ha : a < 3 ^ 5) : ∀ c < 69,
    ((mem c).filter (fun x => ok (dec a) ∧ compat (dec a) (dec x))).length = Mt (cls (dec a)) c := by
  have h := chunk_lt a ha
  generalize hq : a / 96 = q at h
  interval_cases q
  · exact cntL_0 a ha hq
  · exact cntL_1 a ha hq
  · exact cntL_2 a ha hq

theorem cnt (s : R) (c : ℕ) (hc : c < 69) :
    (Finset.univ.filter (fun t : R => cls t = c ∧ (ok s ∧ compat s t))).card = Mt (cls s) c := by
  rw [card_cls c hc (fun t => ok s ∧ compat s t)]
  have h := cntL (E s : ℕ) (E s).isLt c hc
  rw [dec_E] at h
  exact h


theorem cnt0 : ∀ s : R, (if ok s then 1 else 0) = V 0 (cls s) := by decide +kernel

theorem tcntL : ∀ c < 69, ((mem c).filter (fun x => ini (dec x))).length =
    ([1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 6, 1, 1, 131, 1, 2, 2, 1, 1, 1, 1, 1, 3, 1, 1, 1, 3, 3, 1, 1, 1, 1, 5, 2, 1, 2, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8, 5, 3, 4, 1, 2, 1, 1, 1] : List ℕ).getD c 0 := by decide +kernel

theorem tcnt (c : ℕ) (hc : c < 69) : (Finset.univ.filter (fun t : R => cls t = c ∧ ini t)).card =
    ([1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 6, 1, 1, 131, 1, 2, 2, 1, 1, 1, 1, 1, 3, 1, 1, 1, 3, 3, 1, 1, 1, 1, 5, 2, 1, 2, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8, 5, 3, 4, 1, 2, 1, 1, 1] : List ℕ).getD c 0 := by
  rw [card_cls c hc (fun t => ini t)]
  exact tcntL c hc

/-- Left-nested sum f 0 + f 1 + ... + f (k-1), unfolding definitionally. -/
def sumTo : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => sumTo k f + f k

theorem sum_range_sumTo (f : ℕ → ℕ) (k : ℕ) : (∑ c ∈ Finset.range k, f c) = sumTo k f := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih => simp [sumTo, Finset.sum_range_succ, ih]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step (n : ℕ) : ∀ i < 69, (∑ c ∈ Finset.range 69, Mt i c * V n c) = V (n + 1) i := by
  intro i hi
  rw [sum_range_sumTo]
  interval_cases i <;>
    simp only [V, sumTo, Mt, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Nat.zero_mul, Nat.one_mul, Nat.zero_add,
      Nat.add_zero] <;>
    ring

theorem F_eq (n : ℕ) : ∀ s : R, F n s = V n (cls s) := by
  induction n with
  | zero => intro s; rw [F_zero]; exact cnt0 s
  | succ n ih =>
    intro s
    rw [F_succ]
    simp only [ih]
    rw [sum_cls (V n) (fun t => ok s ∧ compat s t), ← step n (cls s) (cls_lt s)]
    apply Finset.sum_congr rfl
    intro c hc
    rw [cnt s c (Finset.mem_range.mp hc)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- U n: the number of arrays with n + 1 lines. -/
noncomputable def U (n : ℕ) : ℕ := 0 + 1 * V n 0 + 1 * V n 1 + 1 * V n 2 + 1 * V n 3 + 1 * V n 4 + 1 * V n 5 + 2 * V n 6 + 1 * V n 7 + 1 * V n 8 + 1 * V n 9 + 1 * V n 10 + 6 * V n 11 + 1 * V n 12 + 1 * V n 13 + 131 * V n 14 + 1 * V n 15 + 2 * V n 16 + 2 * V n 17 + 1 * V n 18 + 1 * V n 19 + 1 * V n 20 + 1 * V n 21 + 1 * V n 22 + 3 * V n 23 + 1 * V n 24 + 1 * V n 25 + 1 * V n 26 + 3 * V n 27 + 3 * V n 28 + 1 * V n 29 + 1 * V n 30 + 1 * V n 31 + 1 * V n 32 + 5 * V n 33 + 2 * V n 34 + 1 * V n 35 + 2 * V n 36 + 1 * V n 37 + 1 * V n 38 + 1 * V n 39 + 1 * V n 40 + 1 * V n 41 + 1 * V n 42 + 3 * V n 43 + 1 * V n 44 + 1 * V n 45 + 1 * V n 46 + 3 * V n 47 + 3 * V n 48 + 2 * V n 49 + 1 * V n 50 + 1 * V n 51 + 1 * V n 52 + 1 * V n 53 + 1 * V n 54 + 1 * V n 55 + 1 * V n 56 + 1 * V n 57 + 1 * V n 58 + 1 * V n 59 + 8 * V n 60 + 5 * V n 61 + 3 * V n 62 + 4 * V n 63 + 1 * V n 64 + 2 * V n 65 + 1 * V n 66 + 1 * V n 67 + 1 * V n 68

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem usum (n : ℕ) : (∑ c ∈ Finset.range 69, ([1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 6, 1, 1, 131, 1, 2, 2, 1, 1, 1, 1, 1, 3, 1, 1, 1, 3, 3, 1, 1, 1, 1, 5, 2, 1, 2, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8, 5, 3, 4, 1, 2, 1, 1, 1] : List ℕ).getD c 0 * V n c) = U n := by
  rw [sum_range_sumTo]
  rfl

theorem a_eq (n : ℕ) : a n = U n := by
  unfold a
  rw [Nat.card_congr (Equiv.subtypeEquivRight (good_iff n)), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter]
  have h1 : (∑ x : Fin (n + 1) → R, if Walk x ∧ ini (x 0) then 1 else 0) =
      ∑ s : R, if ini s then F n s else 0 := by
    unfold F
    have h2 : ∀ s : R, (if ini s then ∑ y : Fin (n + 1) → R, (if Walk y ∧ y 0 = s then 1 else 0)
        else 0) = ∑ y : Fin (n + 1) → R, if y 0 = s then (if Walk y ∧ ini (y 0) then 1 else 0)
          else 0 := by
      intro s
      split_ifs with hs
      · apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y 0 = s
        · subst hy; simp [hs]
        · simp [hy]
      · symm
        apply Finset.sum_eq_zero
        intro y _
        by_cases hy : y 0 = s
        · subst hy; rw [if_pos rfl, if_neg (fun h => hs h.2)]
        · rw [if_neg hy]
    rw [Finset.sum_congr rfl (fun s _ => h2 s), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_ite_eq]
    simp
  rw [h1]
  simp only [F_eq]
  rw [sum_cls (V n) (fun t => ini t), ← usum n]
  apply Finset.sum_congr rfl
  intro c hc
  rw [tcnt c (Finset.mem_range.mp hc)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up0 (n : ℕ) : U n = V n 0 + V n 1 + V n 2 + V n 3 + V n 4 + V n 5 + 2 * V n 6 + V n 7 + V n 8 + V n 9 + V n 10 + 6 * V n 11 + V n 12 + V n 13 + 131 * V n 14 + V n 15 + 2 * V n 16 + 2 * V n 17 + V n 18 + V n 19 + V n 20 + V n 21 + V n 22 + 3 * V n 23 + V n 24 + V n 25 + V n 26 + 3 * V n 27 + 3 * V n 28 + V n 29 + V n 30 + V n 31 + V n 32 + 5 * V n 33 + 2 * V n 34 + V n 35 + 2 * V n 36 + V n 37 + V n 38 + V n 39 + V n 40 + V n 41 + V n 42 + 3 * V n 43 + V n 44 + V n 45 + V n 46 + 3 * V n 47 + 3 * V n 48 + 2 * V n 49 + V n 50 + V n 51 + V n 52 + V n 53 + V n 54 + V n 55 + V n 56 + V n 57 + V n 58 + V n 59 + 8 * V n 60 + 5 * V n 61 + 3 * V n 62 + 4 * V n 63 + V n 64 + 2 * V n 65 + V n 66 + V n 67 + V n 68 := by
  unfold U
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up1 (n : ℕ) : U (n + 1) = 21 * V n 0 + 6 * V n 1 + V n 2 + 7 * V n 3 + V n 4 + 3 * V n 6 + 9 * V n 8 + 3 * V n 9 + V n 10 + 40 * V n 11 + 471 * V n 14 + 6 * V n 16 + 3 * V n 17 + V n 18 + 12 * V n 20 + 4 * V n 21 + V n 22 + 8 * V n 23 + V n 24 + 10 * V n 27 + 2 * V n 28 + 18 * V n 33 + 4 * V n 34 + V n 35 + V n 36 + 31 * V n 40 + 10 * V n 41 + 2 * V n 42 + 18 * V n 43 + 2 * V n 44 + 28 * V n 47 + 12 * V n 48 + 4 * V n 49 + 4 * V n 55 + V n 56 + 122 * V n 60 + 35 * V n 61 + 9 * V n 62 + 3 * V n 63 + 3 * V n 68 := by
  rw [up0 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27, V_s28, V_s29, V_s30, V_s31, V_s32, V_s33, V_s34, V_s35, V_s36, V_s37, V_s38, V_s39, V_s40, V_s41, V_s42, V_s43, V_s44, V_s45, V_s46, V_s47, V_s48, V_s49, V_s50, V_s51, V_s52, V_s53, V_s54, V_s55, V_s56, V_s57, V_s58, V_s59, V_s60, V_s61, V_s62, V_s63, V_s64, V_s65, V_s66, V_s67, V_s68]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up2 (n : ℕ) : U (n + 2) = 37 * V n 0 + 8 * V n 1 + V n 2 + 8 * V n 3 + 3 * V n 6 + 13 * V n 8 + 4 * V n 9 + V n 10 + 67 * V n 11 + 1207 * V n 14 + 10 * V n 16 + 4 * V n 17 + V n 18 + 18 * V n 20 + 5 * V n 21 + V n 22 + 9 * V n 23 + 12 * V n 27 + 2 * V n 28 + 25 * V n 33 + 5 * V n 34 + V n 35 + 82 * V n 40 + 20 * V n 41 + 3 * V n 42 + 31 * V n 43 + 67 * V n 47 + 24 * V n 48 + 6 * V n 49 + 28 * V n 55 + V n 56 + 423 * V n 60 + 91 * V n 61 + 18 * V n 62 + 28 * V n 68 := by
  rw [show n + 2 = (n + 1) + 1 from rfl, up1 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s6, V_s8, V_s9, V_s10, V_s11, V_s14, V_s16, V_s17, V_s18, V_s20, V_s21, V_s22, V_s23, V_s24, V_s27, V_s28, V_s33, V_s34, V_s35, V_s36, V_s40, V_s41, V_s42, V_s43, V_s44, V_s47, V_s48, V_s49, V_s55, V_s56, V_s60, V_s61, V_s62, V_s63, V_s68]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up3 (n : ℕ) : U (n + 3) = 103 * V n 0 + 10 * V n 1 + V n 2 + 8 * V n 3 + 3 * V n 6 + 18 * V n 8 + 5 * V n 9 + V n 10 + 90 * V n 11 + 1918 * V n 14 + 15 * V n 16 + 5 * V n 17 + V n 18 + 24 * V n 20 + 6 * V n 21 + V n 22 + 9 * V n 23 + 15 * V n 27 + 2 * V n 28 + 31 * V n 33 + 6 * V n 34 + V n 35 + 208 * V n 40 + 33 * V n 41 + 4 * V n 42 + 42 * V n 43 + 130 * V n 47 + 40 * V n 48 + 8 * V n 49 + 46 * V n 55 + V n 56 + 1063 * V n 60 + 186 * V n 61 + 30 * V n 62 + 46 * V n 68 := by
  rw [show n + 3 = (n + 1) + 2 from rfl, up2 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s6, V_s8, V_s9, V_s10, V_s11, V_s14, V_s16, V_s17, V_s18, V_s20, V_s21, V_s22, V_s23, V_s27, V_s28, V_s33, V_s34, V_s35, V_s40, V_s41, V_s42, V_s43, V_s47, V_s48, V_s49, V_s55, V_s56, V_s60, V_s61, V_s62, V_s68]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up4 (n : ℕ) : U (n + 4) = 207 * V n 0 + 12 * V n 1 + V n 2 + 8 * V n 3 + 3 * V n 6 + 24 * V n 8 + 6 * V n 9 + V n 10 + 165 * V n 11 + 3617 * V n 14 + 21 * V n 16 + 6 * V n 17 + V n 18 + 31 * V n 20 + 7 * V n 21 + V n 22 + 9 * V n 23 + 18 * V n 27 + 2 * V n 28 + 38 * V n 33 + 7 * V n 34 + V n 35 + 452 * V n 40 + 49 * V n 41 + 5 * V n 42 + 53 * V n 43 + 223 * V n 47 + 60 * V n 48 + 10 * V n 49 + 114 * V n 55 + V n 56 + 2366 * V n 60 + 330 * V n 61 + 45 * V n 62 + 114 * V n 68 := by
  rw [show n + 4 = (n + 1) + 3 from rfl, up3 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s6, V_s8, V_s9, V_s10, V_s11, V_s14, V_s16, V_s17, V_s18, V_s20, V_s21, V_s22, V_s23, V_s27, V_s28, V_s33, V_s34, V_s35, V_s40, V_s41, V_s42, V_s43, V_s47, V_s48, V_s49, V_s55, V_s56, V_s60, V_s61, V_s62, V_s68]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up5 (n : ℕ) : U (n + 5) = 449 * V n 0 + 14 * V n 1 + V n 2 + 8 * V n 3 + 3 * V n 6 + 31 * V n 8 + 7 * V n 9 + V n 10 + 279 * V n 11 + 6373 * V n 14 + 28 * V n 16 + 7 * V n 17 + V n 18 + 39 * V n 20 + 8 * V n 21 + V n 22 + 9 * V n 23 + 21 * V n 27 + 2 * V n 28 + 46 * V n 33 + 8 * V n 34 + V n 35 + 955 * V n 40 + 68 * V n 41 + 6 * V n 42 + 64 * V n 43 + 352 * V n 47 + 84 * V n 48 + 12 * V n 49 + 220 * V n 55 + V n 56 + 4838 * V n 60 + 533 * V n 61 + 63 * V n 62 + 220 * V n 68 := by
  rw [show n + 5 = (n + 1) + 4 from rfl, up4 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s6, V_s8, V_s9, V_s10, V_s11, V_s14, V_s16, V_s17, V_s18, V_s20, V_s21, V_s22, V_s23, V_s27, V_s28, V_s33, V_s34, V_s35, V_s40, V_s41, V_s42, V_s43, V_s47, V_s48, V_s49, V_s55, V_s56, V_s60, V_s61, V_s62, V_s68]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up6 (n : ℕ) : U (n + 6) = 905 * V n 0 + 16 * V n 1 + V n 2 + 8 * V n 3 + 3 * V n 6 + 39 * V n 8 + 8 * V n 9 + V n 10 + 532 * V n 11 + 11990 * V n 14 + 36 * V n 16 + 8 * V n 17 + V n 18 + 48 * V n 20 + 9 * V n 21 + V n 22 + 9 * V n 23 + 24 * V n 27 + 2 * V n 28 + 55 * V n 33 + 9 * V n 34 + V n 35 + 1934 * V n 40 + 90 * V n 41 + 7 * V n 42 + 75 * V n 43 + 523 * V n 47 + 112 * V n 48 + 14 * V n 49 + 464 * V n 55 + V n 56 + 9459 * V n 60 + 805 * V n 61 + 84 * V n 62 + 464 * V n 68 := by
  rw [show n + 6 = (n + 1) + 5 from rfl, up5 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s6, V_s8, V_s9, V_s10, V_s11, V_s14, V_s16, V_s17, V_s18, V_s20, V_s21, V_s22, V_s23, V_s27, V_s28, V_s33, V_s34, V_s35, V_s40, V_s41, V_s42, V_s43, V_s47, V_s48, V_s49, V_s55, V_s56, V_s60, V_s61, V_s62, V_s68]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up7 (n : ℕ) : U (n + 7) = 1851 * V n 0 + 18 * V n 1 + V n 2 + 8 * V n 3 + 3 * V n 6 + 48 * V n 8 + 9 * V n 9 + V n 10 + 1000 * V n 11 + 22389 * V n 14 + 45 * V n 16 + 9 * V n 17 + V n 18 + 58 * V n 20 + 10 * V n 21 + V n 22 + 9 * V n 23 + 27 * V n 27 + 2 * V n 28 + 65 * V n 33 + 10 * V n 34 + V n 35 + 3882 * V n 40 + 115 * V n 41 + 8 * V n 42 + 86 * V n 43 + 742 * V n 47 + 144 * V n 48 + 16 * V n 49 + 922 * V n 55 + V n 56 + 18011 * V n 60 + 1156 * V n 61 + 108 * V n 62 + 922 * V n 68 := by
  rw [show n + 7 = (n + 1) + 6 from rfl, up6 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s6, V_s8, V_s9, V_s10, V_s11, V_s14, V_s16, V_s17, V_s18, V_s20, V_s21, V_s22, V_s23, V_s27, V_s28, V_s33, V_s34, V_s35, V_s40, V_s41, V_s42, V_s43, V_s47, V_s48, V_s49, V_s55, V_s56, V_s60, V_s61, V_s62, V_s68]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up8 (n : ℕ) : U (n + 8) = 3715 * V n 0 + 20 * V n 1 + V n 2 + 8 * V n 3 + 3 * V n 6 + 58 * V n 8 + 10 * V n 9 + V n 10 + 1959 * V n 11 + 43071 * V n 14 + 55 * V n 16 + 10 * V n 17 + V n 18 + 69 * V n 20 + 11 * V n 21 + V n 22 + 9 * V n 23 + 30 * V n 27 + 2 * V n 28 + 76 * V n 33 + 11 * V n 34 + V n 35 + 7720 * V n 40 + 143 * V n 41 + 9 * V n 42 + 97 * V n 43 + 1015 * V n 47 + 180 * V n 48 + 18 * V n 49 + 1870 * V n 55 + V n 56 + 33982 * V n 60 + 1596 * V n 61 + 135 * V n 62 + 1870 * V n 68 := by
  rw [show n + 8 = (n + 1) + 7 from rfl, up7 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s6, V_s8, V_s9, V_s10, V_s11, V_s14, V_s16, V_s17, V_s18, V_s20, V_s21, V_s22, V_s23, V_s27, V_s28, V_s33, V_s34, V_s35, V_s40, V_s41, V_s42, V_s43, V_s47, V_s48, V_s49, V_s55, V_s56, V_s60, V_s61, V_s62, V_s68]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up9 (n : ℕ) : U (n + 9) = 7477 * V n 0 + 22 * V n 1 + V n 2 + 8 * V n 3 + 3 * V n 6 + 69 * V n 8 + 11 * V n 9 + V n 10 + 3837 * V n 11 + 83349 * V n 14 + 66 * V n 16 + 11 * V n 17 + V n 18 + 81 * V n 20 + 12 * V n 21 + V n 22 + 9 * V n 23 + 33 * V n 27 + 2 * V n 28 + 88 * V n 33 + 12 * V n 34 + V n 35 + 15349 * V n 40 + 174 * V n 41 + 10 * V n 42 + 108 * V n 43 + 1348 * V n 47 + 220 * V n 48 + 20 * V n 49 + 3736 * V n 55 + V n 56 + 64126 * V n 60 + 2135 * V n 61 + 165 * V n 62 + 3736 * V n 68 := by
  rw [show n + 9 = (n + 1) + 8 from rfl, up8 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s6, V_s8, V_s9, V_s10, V_s11, V_s14, V_s16, V_s17, V_s18, V_s20, V_s21, V_s22, V_s23, V_s27, V_s28, V_s33, V_s34, V_s35, V_s40, V_s41, V_s42, V_s43, V_s47, V_s48, V_s49, V_s55, V_s56, V_s60, V_s61, V_s62, V_s68]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up10 (n : ℕ) : U (n + 10) = 14973 * V n 0 + 24 * V n 1 + V n 2 + 8 * V n 3 + 3 * V n 6 + 81 * V n 8 + 12 * V n 9 + V n 10 + 7614 * V n 11 + 163508 * V n 14 + 78 * V n 16 + 12 * V n 17 + V n 18 + 94 * V n 20 + 13 * V n 21 + V n 22 + 9 * V n 23 + 36 * V n 27 + 2 * V n 28 + 101 * V n 33 + 13 * V n 34 + V n 35 + 30506 * V n 40 + 208 * V n 41 + 11 * V n 42 + 119 * V n 43 + 1747 * V n 47 + 264 * V n 48 + 22 * V n 49 + 7500 * V n 55 + V n 56 + 121831 * V n 60 + 2783 * V n 61 + 198 * V n 62 + 7500 * V n 68 := by
  rw [show n + 10 = (n + 1) + 9 from rfl, up9 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s6, V_s8, V_s9, V_s10, V_s11, V_s14, V_s16, V_s17, V_s18, V_s20, V_s21, V_s22, V_s23, V_s27, V_s28, V_s33, V_s34, V_s35, V_s40, V_s41, V_s42, V_s43, V_s47, V_s48, V_s49, V_s55, V_s56, V_s60, V_s61, V_s62, V_s68]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem up11 (n : ℕ) : U (n + 11) = 29999 * V n 0 + 26 * V n 1 + V n 2 + 8 * V n 3 + 3 * V n 6 + 94 * V n 8 + 13 * V n 9 + V n 10 + 15126 * V n 11 + 322429 * V n 14 + 91 * V n 16 + 13 * V n 17 + V n 18 + 108 * V n 20 + 14 * V n 21 + V n 22 + 9 * V n 23 + 39 * V n 27 + 2 * V n 28 + 115 * V n 33 + 14 * V n 34 + V n 35 + 60724 * V n 40 + 245 * V n 41 + 12 * V n 42 + 130 * V n 43 + 2218 * V n 47 + 312 * V n 48 + 24 * V n 49 + 14998 * V n 55 + V n 56 + 233607 * V n 60 + 3550 * V n 61 + 234 * V n 62 + 14998 * V n 68 := by
  rw [show n + 11 = (n + 1) + 10 from rfl, up10 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s6, V_s8, V_s9, V_s10, V_s11, V_s14, V_s16, V_s17, V_s18, V_s20, V_s21, V_s22, V_s23, V_s27, V_s28, V_s33, V_s34, V_s35, V_s40, V_s41, V_s42, V_s43, V_s47, V_s48, V_s49, V_s55, V_s56, V_s60, V_s61, V_s62, V_s68]
  ring

theorem a_v1 : a 1 = 919 := by
  rw [show a 1 = U (0 + 1) from a_eq _, up1 0]
  decide +kernel

theorem a_v2 : a 2 = 2264 := by
  rw [show a 2 = U (0 + 2) from a_eq _, up2 0]
  decide +kernel

theorem a_v3 : a 3 = 4110 := by
  rw [show a 3 = U (0 + 3) from a_eq _, up3 0]
  decide +kernel

theorem a_v4 : a 4 = 8008 := by
  rw [show a 4 = U (0 + 4) from a_eq _, up4 0]
  decide +kernel

theorem a_v5 : a 5 = 14753 := by
  rw [show a 5 = U (0 + 5) from a_eq _, up5 0]
  decide +kernel

theorem a_v6 : a 6 = 27738 := by
  rw [show a 6 = U (0 + 6) from a_eq _, up6 0]
  decide +kernel

theorem a_v7 : a 7 = 51679 := by
  rw [show a 7 = U (0 + 7) from a_eq _, up7 0]
  decide +kernel

theorem a_v8 : a 8 = 97758 := by
  rw [show a 8 = U (0 + 8) from a_eq _, up8 0]
  decide +kernel

theorem a_v9 : a 9 = 186223 := by
  rw [show a 9 = U (0 + 9) from a_eq _, up9 0]
  decide +kernel

theorem a_v10 : a 10 = 359276 := by
  rw [show a 10 = U (0 + 10) from a_eq _, up10 0]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem a_rec : ∀ m : ℕ, 11 ≤ m → (a m : ℤ) = 6 * (a (m - 1) : ℤ) - 13 * (a (m - 2) : ℤ) + 10 * (a (m - 3) : ℤ) + 5 * (a (m - 4) : ℤ) - 14 * (a (m - 5) : ℤ) + 9 * (a (m - 6) : ℤ) - 2 * (a (m - 7) : ℤ) := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 11 := ⟨m - 11, by omega⟩
  rw [show k + 11 - 1 = k + 10 by omega, show k + 11 - 2 = k + 9 by omega, show k + 11 - 3 = k + 8 by omega, show k + 11 - 4 = k + 7 by omega, show k + 11 - 5 = k + 6 by omega, show k + 11 - 6 = k + 5 by omega, show k + 11 - 7 = k + 4 by omega]
  rw [a_eq (k + 11), a_eq (k + 10), a_eq (k + 9), a_eq (k + 8), a_eq (k + 7), a_eq (k + 6), a_eq (k + 5), a_eq (k + 4)]
  rw [up11 k, up10 k, up9 k, up8 k, up7 k, up6 k, up5 k, up4 k]
  push_cast
  ring

theorem gf_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  set F' := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  have e1 : F' * ((1 - PowerSeries.X) ^ 5 * (1 + PowerSeries.X) * (1 - 2 * PowerSeries.X)) = F' - PowerSeries.C (6 : ℚ) * (PowerSeries.X ^ 1 * F') + PowerSeries.C (13 : ℚ) * (PowerSeries.X ^ 2 * F') - PowerSeries.C (10 : ℚ) * (PowerSeries.X ^ 3 * F') - PowerSeries.C (5 : ℚ) * (PowerSeries.X ^ 4 * F') + PowerSeries.C (14 : ℚ) * (PowerSeries.X ^ 5 * F') - PowerSeries.C (9 : ℚ) * (PowerSeries.X ^ 6 * F') + PowerSeries.C (2 : ℚ) * (PowerSeries.X ^ 7 * F') := by
    simp only [map_ofNat]
    ring
  have e2 : (PowerSeries.X * (919 - 3250 * PowerSeries.X + 2473 * PowerSeries.X ^ 2 + 3590 * PowerSeries.X ^ 3 - 7100 * PowerSeries.X ^ 4 + 3770 * PowerSeries.X ^ 5 - 165 * PowerSeries.X ^ 6 - 290 * PowerSeries.X ^ 7 + 7 * PowerSeries.X ^ 8 + 2 * PowerSeries.X ^ 9) : PowerSeries ℚ) = PowerSeries.C (919 : ℚ) * PowerSeries.X ^ 1 - PowerSeries.C (3250 : ℚ) * PowerSeries.X ^ 2 + PowerSeries.C (2473 : ℚ) * PowerSeries.X ^ 3 + PowerSeries.C (3590 : ℚ) * PowerSeries.X ^ 4 - PowerSeries.C (7100 : ℚ) * PowerSeries.X ^ 5 + PowerSeries.C (3770 : ℚ) * PowerSeries.X ^ 6 - PowerSeries.C (165 : ℚ) * PowerSeries.X ^ 7 - PowerSeries.C (290 : ℚ) * PowerSeries.X ^ 8 + PowerSeries.C (7 : ℚ) * PowerSeries.X ^ 9 + PowerSeries.C (2 : ℚ) * PowerSeries.X ^ 10 := by
    simp only [map_ofNat]
    ring
  rw [e1, e2]
  ext n
  simp only [F', map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
  by_cases hn : n ≤ 10
  · interval_cases n <;> norm_num [a_v1, a_v2, a_v3, a_v4, a_v5, a_v6, a_v7, a_v8, a_v9, a_v10]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 11 := ⟨n - 11, by omega⟩
    have h := a_rec (j + 11) (by omega)
    rw [show j + 11 - 1 = j + 10 by omega, show j + 11 - 2 = j + 9 by omega, show j + 11 - 3 = j + 8 by omega, show j + 11 - 4 = j + 7 by omega, show j + 11 - 5 = j + 6 by omega, show j + 11 - 6 = j + 5 by omega, show j + 11 - 7 = j + 4 by omega] at h
    have q : (a (j + 11) : ℚ) = 6 * (a (j + 10) : ℚ) - 13 * (a (j + 9) : ℚ) + 10 * (a (j + 8) : ℚ) + 5 * (a (j + 7) : ℚ) - 14 * (a (j + 6) : ℚ) + 9 * (a (j + 5) : ℚ) - 2 * (a (j + 4) : ℚ) := by exact_mod_cast h
    simp
    linear_combination q

theorem closed0 : ∀ n : ℕ, 4 ≤ n → (a n : ℚ) = (3063 + 961 * (-1 : ℚ) ^ n + 121 * (2 : ℚ) ^ (5 + n) + 1726 * (n : ℚ) + 691 * (n : ℚ) ^ 2 + 146 * (n : ℚ) ^ 3 + 11 * (n : ℚ) ^ 4) / 12 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hlt : n < 11
    · interval_cases n <;> norm_num [a_v4, a_v5, a_v6, a_v7, a_v8, a_v9, a_v10]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
      have h1 := ih (k + 10) (by omega) (by omega)
      have h2 := ih (k + 9) (by omega) (by omega)
      have h3 := ih (k + 8) (by omega) (by omega)
      have h4 := ih (k + 7) (by omega) (by omega)
      have h5 := ih (k + 6) (by omega) (by omega)
      have h6 := ih (k + 5) (by omega) (by omega)
      have h7 := ih (k + 4) (by omega) (by omega)
      have hr := a_rec (k + 11) (by omega)
      rw [show k + 11 - 1 = k + 10 by omega, show k + 11 - 2 = k + 9 by omega, show k + 11 - 3 = k + 8 by omega, show k + 11 - 4 = k + 7 by omega, show k + 11 - 5 = k + 6 by omega, show k + 11 - 6 = k + 5 by omega, show k + 11 - 7 = k + 4 by omega] at hr
      have q : (a (k + 11) : ℚ) = 6 * (a (k + 10) : ℚ) - 13 * (a (k + 9) : ℚ) + 10 * (a (k + 8) : ℚ) + 5 * (a (k + 7) : ℚ) - 14 * (a (k + 6) : ℚ) + 9 * (a (k + 5) : ℚ) - 2 * (a (k + 4) : ℚ) := by exact_mod_cast hr
      rw [q, h1, h2, h3, h4, h5, h6, h7]
      push_cast
      ring

end OMAA251133Helpers

open OMA.S_oeis_a251133 OMAA251133Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a251133.main :=
  ⟨a_rec, gf_eq, closed0⟩
