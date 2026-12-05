import OMAStatements.S_arxiv_2009_10439
import Mathlib

-- Proposition 3.1 of arXiv:2009.10439. Deleting the smallest entry commutes with the stack-sorting
-- map, so it sends 3-stack-sortable permutations of size k + 1 to ones of size k; recording also
-- the position of the deleted entry gives w (k + 1) ≤ (k + 1) * w k. An induction then shows
-- w n < P for 1 ≤ n ≤ N.

namespace OMA.Proof_arxiv_2009_10439

open OMA.S_arxiv_2009_10439

theorem tw_filter (q p : ℕ → Bool) : ∀ l : List ℕ, (∀ a ∈ l, q a = false → p a = true) →
    (l.filter q).takeWhile p = (l.takeWhile p).filter q ∧
    (l.filter q).dropWhile p = (l.dropWhile p).filter q := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    intro h
    have ih2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a List.mem_cons_self
    by_cases hq : q a = true <;> by_cases hp : p a = true <;>
      simp_all [List.filter_cons, List.takeWhile_cons, List.dropWhile_cons]

theorem tw_congr (p q : ℕ → Bool) : ∀ l : List ℕ, (∀ a ∈ l, p a = q a) →
    l.takeWhile p = l.takeWhile q ∧ l.dropWhile p = l.dropWhile q := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    intro h
    have ih2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a List.mem_cons_self
    simp [List.takeWhile_cons, List.dropWhile_cons, ha, ih2.1, ih2.2]

theorem pass_filter (m : ℕ) : ∀ (xs st : List ℕ), (∀ a ∈ st, m ≤ a) → (∀ a ∈ xs, m ≤ a) →
    pass (st.filter (· ≠ m)) (xs.filter (· ≠ m)) = (pass st xs).filter (· ≠ m) := by
  intro xs
  induction xs with
  | nil => intro st _ _; simp [OMA.S_arxiv_2009_10439.pass]
  | cons x xs ih =>
    intro st hst hxs
    have hxs2 : ∀ a ∈ xs, m ≤ a := fun a ha => hxs a (List.mem_cons_of_mem _ ha)
    by_cases hx : x = m
    · subst hx
      have h1 : st.takeWhile (· < x) = [] ∧ st.dropWhile (· < x) = st := by
        cases st with
        | nil => simp
        | cons a t =>
          have := hst a List.mem_cons_self
          simp [List.takeWhile_cons, List.dropWhile_cons, Nat.not_lt.mpr this]
      have h2 := ih (x :: st) (by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact le_rfl
        · exact hst a ha) hxs2
      simp only [OMA.S_arxiv_2009_10439.pass, h1.1, h1.2, List.nil_append]
      rw [← h2]
      simp [List.filter_cons]
    · have hmx : m < x := lt_of_le_of_ne (hxs x List.mem_cons_self) (Ne.symm hx)
      have h1 := tw_filter (fun a => decide (a ≠ m)) (fun a => decide (a < x)) st (by
        intro a ha h
        have : a = m := by simpa using h
        simp [this, hmx])
      have h2 := ih (x :: st.dropWhile (· < x)) (by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hmx.le
        · exact hst a ((List.dropWhile_sublist _).subset ha)) hxs2
      have hf : (x :: xs).filter (· ≠ m) = x :: xs.filter (· ≠ m) := by
        simp [List.filter_cons, hx]
      rw [hf]
      simp only [OMA.S_arxiv_2009_10439.pass, List.filter_append]
      rw [h1.1, h1.2, ← h2]
      simp [List.filter_cons, hx]

theorem pass_map : ∀ (xs st : List ℕ), (∀ a ∈ st, 0 < a) → (∀ a ∈ xs, 0 < a) →
    pass (st.map Nat.pred) (xs.map Nat.pred) = (pass st xs).map Nat.pred := by
  intro xs
  induction xs with
  | nil => intro st _ _; simp [OMA.S_arxiv_2009_10439.pass]
  | cons x xs ih =>
    intro st hst hxs
    have hxs2 : ∀ a ∈ xs, 0 < a := fun a ha => hxs a (List.mem_cons_of_mem _ ha)
    have hx : 0 < x := hxs x List.mem_cons_self
    have h1 := tw_congr ((fun a => decide (a < Nat.pred x)) ∘ Nat.pred) (fun a => decide (a < x))
      st (by
        intro a ha
        have := hst a ha
        simp only [Function.comp, Nat.pred_eq_sub_one, decide_eq_decide]
        omega)
    have h2 := ih (x :: st.dropWhile (· < x)) (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hx
      · exact hst a ((List.dropWhile_sublist _).subset ha)) hxs2
    simp only [List.map_cons, OMA.S_arxiv_2009_10439.pass, List.map_append]
    rw [List.takeWhile_map, List.dropWhile_map, h1.1, h1.2, ← h2]
    simp

/-- Delete the entry 0 and lower every other entry by one. -/
def del (l : List ℕ) : List ℕ := (l.filter (· ≠ 0)).map Nat.pred

theorem s_del (l : List ℕ) : s (del l) = del (s l) := by
  unfold s del
  have h1 := pass_map (l.filter (· ≠ 0)) [] (by simp) (by
    intro a ha
    have := (List.mem_filter.mp ha).2
    have : a ≠ 0 := by simpa using this
    omega)
  have h2 := pass_filter 0 l [] (by simp) (by simp)
  simp only [List.map_nil, List.filter_nil] at h1 h2
  rw [h1, h2]

theorem del_range (k : ℕ) : del (List.range (k + 1)) = List.range k := by
  unfold del
  rw [List.range_succ_eq_map]
  simp [List.filter_cons, List.filter_map, Function.comp_def]

theorem del_pairwise (l : List ℕ) (h : l.Pairwise (· < ·)) : (del l).Pairwise (· < ·) := by
  unfold del
  rw [List.pairwise_map]
  refine (h.filter _).imp_of_mem ?_
  intro a b ha hb hab
  have ha2 : a ≠ 0 := by simpa using (List.mem_filter.mp ha).2
  simp only [Nat.pred_eq_sub_one]
  omega

/-- The set counted by `w n`. -/
def A (n : ℕ) : Set (List ℕ) :=
  {l : List ℕ | l.Perm (List.range n) ∧ (s (s (s l))).Pairwise (· < ·)}

theorem A_finite (n : ℕ) : (A n).Finite := by
  refine Set.Finite.subset (List.range n).permutations.toFinset.finite_toSet ?_
  intro l hl
  simpa using hl.1

theorem del_mem (k : ℕ) (l : List ℕ) (hl : l ∈ A (k + 1)) : del l ∈ A k := by
  refine ⟨?_, ?_⟩
  · rw [← del_range k]
    unfold del
    exact (hl.1.filter _).map _
  · rw [s_del, s_del, s_del]
    exact del_pairwise _ hl.2

/-- Reinsert the entry 0 at position `j` after raising every entry by one. -/
def ins (x : ℕ × List ℕ) : List ℕ :=
  (x.2.map Nat.succ).take x.1 ++ 0 :: (x.2.map Nat.succ).drop x.1

theorem w_succ_le (k : ℕ) : w (k + 1) ≤ (k + 1) * w k := by
  have hsub : A (k + 1) ⊆ ins '' ((Finset.range (k + 1) : Set ℕ) ×ˢ A k) := by
    intro l hl
    have hnd : l.Nodup := hl.1.nodup_iff.mpr List.nodup_range
    have h0 : 0 ∈ l := hl.1.mem_iff.mpr (by simp)
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem h0
    have hnd2 := hnd
    rw [List.nodup_append] at hnd2
    have h01 : (0 : ℕ) ∉ l1 := fun h => hnd2.2.2 0 h 0 List.mem_cons_self rfl
    have h02 : (0 : ℕ) ∉ l2 := (List.nodup_cons.mp hnd2.2.1).1
    have hdel : (del (l1 ++ 0 :: l2)).map Nat.succ = l1 ++ l2 := by
      unfold del
      have hf : (l1 ++ 0 :: l2).filter (· ≠ 0) = l1 ++ l2 := by
        rw [List.filter_append, List.filter_cons]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
        rw [List.filter_eq_self.mpr, List.filter_eq_self.mpr]
        · intro a ha; have : a ≠ 0 := (by rintro rfl; exact h02 ha); simpa using this
        · intro a ha; have : a ≠ 0 := (by rintro rfl; exact h01 ha); simpa using this
      rw [hf, List.map_map]
      conv_rhs => rw [← List.map_id (l1 ++ l2)]
      refine List.map_congr_left ?_
      intro a ha
      have : a ≠ 0 := by
        rintro rfl
        rcases List.mem_append.mp ha with h | h
        · exact h01 h
        · exact h02 h
      simp only [Function.comp, Nat.pred_eq_sub_one, Nat.succ_eq_add_one, id]
      omega
    refine ⟨(l1.length, del (l1 ++ 0 :: l2)), ⟨?_, del_mem k _ hl⟩, ?_⟩
    · have hlen := hl.1.length_eq
      simp only [List.length_append, List.length_cons, List.length_range] at hlen
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · unfold ins
      simp only [hdel]
      simp
  have h1 : w (k + 1) ≤ (ins '' ((Finset.range (k + 1) : Set ℕ) ×ˢ A k)).ncard :=
    Set.ncard_le_ncard hsub
      (((Finset.range (k + 1)).finite_toSet.prod (A_finite k)).image _)
  have h2 := Set.ncard_image_le (f := ins)
    ((Finset.range (k + 1)).finite_toSet.prod (A_finite k))
  have h3 : (((Finset.range (k + 1) : Set ℕ) ×ˢ A k)).ncard = (k + 1) * w k := by
    rw [Set.ncard_prod, Set.ncard_coe_finset, Finset.card_range]
    rfl
  omega

theorem w_zero_le : w 0 ≤ 1 := by
  have h : A 0 ⊆ {[]} := by
    intro l hl
    simpa using hl.1
  have := Set.ncard_le_ncard h (Set.finite_singleton _)
  rw [Set.ncard_singleton] at this
  exact this

theorem main_proof : ∀ N P : ℕ, 1 < P →
    (∀ n : ℕ, 1 ≤ n → n ≤ N → N * (w n % P) < P) →
    ∀ n : ℕ, 1 ≤ n → n ≤ N → w n % P = w n := by
  intro N P hP h
  have key : ∀ n : ℕ, n + 1 ≤ N → w (n + 1) < P := by
    intro n
    induction n with
    | zero =>
      intro _
      have h1 := w_succ_le 0
      have h2 := w_zero_le
      simp only [zero_add, one_mul] at h1 ⊢
      omega
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := h (n + 1) (by omega) (by omega)
      rw [Nat.mod_eq_of_lt h1] at h2
      have h3 := w_succ_le (n + 1)
      have h4 : (n + 1 + 1) * w (n + 1) ≤ N * w (n + 1) := Nat.mul_le_mul_right _ hn
      omega
  intro n hn hnN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact Nat.mod_eq_of_lt (key m hnN)

end OMA.Proof_arxiv_2009_10439

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10439.main :=
  @OMA.Proof_arxiv_2009_10439.main_proof
