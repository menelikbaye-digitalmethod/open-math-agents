import OMAStatements.S_mo_334560
import Mathlib

-- Exchange argument: utility (a :: b :: R) - utility (b :: a :: R) = p_a c_b - p_b c_a, which is
-- ≤ 0 when priority a ≤ priority b, and the factors 1 - p ≥ 0 keep later changes monotone.
-- Hence every list is beaten by any sorted rearrangement of it. A subperm of the rooms has a
-- rearrangement that is a sublist of the sorted list `ordered rooms`, and `best L n` is the
-- largest utility of a sublist of L of length at most n (attained by one of them).

namespace OMA.Proof_mo_334560

open OMA.S_mo_334560

theorem swap_le (a b : Room) (rest : List Room) (h : priority a ≤ priority b) :
    utility (a :: b :: rest) ≤ utility (b :: a :: rest) := by
  have key : a.p * b.c ≤ b.p * a.c := by
    have hpa := a.p_nonneg; have hca := a.c_nonneg
    have hpb := b.p_nonneg; have hcb := b.c_nonneg
    rcases (add_nonneg hpa hca).eq_or_lt with ha | ha
    · have e1 : a.p = 0 := by linarith
      have e2 : a.c = 0 := by linarith
      rw [e1, e2]; simp
    rcases (add_nonneg hpb hcb).eq_or_lt with hb | hb
    · have e1 : b.p = 0 := by linarith
      have e2 : b.c = 0 := by linarith
      rw [e1, e2]; simp
    unfold priority at h
    rw [div_le_div_iff₀ ha hb] at h
    nlinarith
  simp only [utility]
  nlinarith [key]

theorem mono (r : Room) (X Y : List Room) (h : utility X ≤ utility Y) :
    utility (r :: X) ≤ utility (r :: Y) := by
  simp only [utility]
  have : 0 ≤ 1 - r.p := by linarith [r.p_le_one]
  nlinarith

theorem prefix_le (a : Room) (C : List Room) : ∀ B : List Room,
    (∀ b ∈ B, priority a ≤ priority b) → utility (a :: (B ++ C)) ≤ utility (B ++ a :: C)
  | [], _ => le_refl _
  | b :: B, hB => by
    have h1 := swap_le a b (B ++ C) (hB b List.mem_cons_self)
    have h2 := mono b _ _ (prefix_le a C B (fun x hx => hB x (List.mem_cons_of_mem b hx)))
    simp only [List.cons_append] at h1 h2 ⊢
    exact h1.trans h2

theorem sort_le : ∀ (L S : List Room), S.Pairwise (fun x y => priority y ≤ priority x) →
    S.Perm L → utility L ≤ utility S
  | [], S, _, hp => by
    rw [List.perm_nil.mp hp]
  | a :: L, S, hs, hp => by
    have ha : a ∈ S := hp.symm.subset List.mem_cons_self
    obtain ⟨B, C, rfl⟩ := List.append_of_mem ha
    have hp' : (B ++ C).Perm L := (List.perm_middle.symm.trans hp).cons_inv
    have hs' : (B ++ C).Pairwise (fun x y => priority y ≤ priority x) :=
      hs.sublist ((List.sublist_cons_self a C).append_left B)
    have ih := sort_le L (B ++ C) hs' hp'
    have hB : ∀ b ∈ B, priority a ≤ priority b := fun b hb =>
      (List.pairwise_append.mp hs).2.2 b hb a List.mem_cons_self
    exact (mono a _ _ ih).trans (prefix_le a C B hB)

theorem best_ge : ∀ (L : List Room) (n : ℕ) (s : List Room), s.Sublist L → s.length ≤ n →
    utility s ≤ best L n
  | [], n, s, hs, _ => by
    rw [List.sublist_nil.mp hs]; cases n <;> simp [utility, best]
  | r :: L, 0, s, hs, hl => by
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)]; simp [utility, best]
  | r :: L, k + 1, s, hs, hl => by
    simp only [best]
    rcases List.sublist_cons_iff.mp hs with h | ⟨t, rfl, ht⟩
    · exact (best_ge L (k + 1) s h hl).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      simp only [List.length_cons] at hl
      have := best_ge L k t ht (by omega)
      simp only [utility]
      have : 0 ≤ 1 - r.p := by linarith [r.p_le_one]
      nlinarith

theorem best_attained : ∀ (L : List Room) (n : ℕ),
    ∃ s : List Room, s.Sublist L ∧ s.length ≤ n ∧ utility s = best L n
  | [], n => ⟨[], List.Sublist.slnil, by simp, by cases n <;> simp [utility, best]⟩
  | r :: L, 0 => ⟨[], List.nil_sublist _, by simp, by simp [utility, best]⟩
  | r :: L, k + 1 => by
    obtain ⟨s1, h1, l1, u1⟩ := best_attained L (k + 1)
    obtain ⟨s2, h2, l2, u2⟩ := best_attained L k
    simp only [best]
    rcases le_total (r.p - r.c + (1 - r.p) * best L k) (best L (k + 1)) with h | h
    · exact ⟨s1, h1.cons r, l1, by rw [max_eq_left h, u1]⟩
    · refine ⟨r :: s2, h2.cons₂ r, by simp; omega, ?_⟩
      rw [max_eq_right h, ← u2]
      rfl

theorem main_proof : ∀ (rooms : List Room) (n : ℕ),
    ∃ plan : List Room, plan.Subperm rooms ∧ plan.length ≤ n ∧
      utility plan = best (ordered rooms) n ∧
      ∀ other : List Room, other.Subperm rooms → other.length ≤ n →
        utility other ≤ utility plan := by
  intro rooms n
  have hperm : (ordered rooms).Perm rooms := List.mergeSort_perm _ _
  have hsorted : (ordered rooms).Pairwise (fun x y => priority y ≤ priority x) := by
    have := List.pairwise_mergeSort (le := fun x y : Room => decide (priority y ≤ priority x))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab)
      (fun a b => by
        rcases le_total (priority a) (priority b) with h | h <;> simp [h])
      rooms
    exact this.imp (fun h => by simpa using h)
  obtain ⟨plan, hs, hl, hu⟩ := best_attained (ordered rooms) n
  refine ⟨plan, (hs.subperm).trans hperm.subperm, hl, hu, ?_⟩
  intro other ho hlo
  have ho' : other.Subperm (ordered rooms) := ho.trans hperm.symm.subperm
  obtain ⟨S, hSp, hSs⟩ := ho'
  have h1 := sort_le other S (hsorted.sublist hSs) hSp
  have h2 := best_ge (ordered rooms) n S hSs (by rw [hSp.length_eq]; exact hlo)
  rw [hu]
  exact h1.trans h2

end OMA.Proof_mo_334560

open OMA.Proof_mo_334560 in
theorem OMA.solution : type_of% @OMA.S_mo_334560.main := main_proof
