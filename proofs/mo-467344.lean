import OMAStatements.S_mo_467344
import Mathlib

open OMA.S_mo_467344 in
theorem OMA.solution : type_of% @OMA.S_mo_467344.main := by
  have merge : ∀ (w : ℕ) (row : List Entry), row.Pairwise (fun x y : Entry => x.1 ≤ y.1) →
      ∀ n i j, row.length - i + (row.length - j) = n → ∃ xs, MergeTrace w row i j xs ∧
        xs.Perm (row.drop i ++ (row.drop j).map (includeItem w)) ∧
        xs.Pairwise (fun x y : Entry => x.1 ≤ y.1) := by
    intro w row hs n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro i j hn
    have dsome : ∀ k a, row[k]? = some a → row.drop k = a :: row.drop (k+1) := by
      intro k a ha
      obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp ha
      exact List.drop_eq_getElem_cons h
    have dge : ∀ k a, row[k]? = some a → ∀ z ∈ row.drop k, a.1 ≤ z.1 := by
      intro k a ha z hz
      have hp := hs.sublist (List.drop_sublist k row)
      rw [dsome k a ha] at hz hp
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_refl _
      · exact (List.pairwise_cons.mp hp).1 z hz
    have dnone : ∀ k, row[k]? = none → row.drop k = [] := fun k ha =>
      List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp ha)
    have lt : ∀ k a, row[k]? = some a → k < row.length := fun k a ha =>
      (List.getElem?_eq_some_iff.mp ha).1
    have stepL : ∀ x, row[i]? = some x → (∀ y, row[j]? = some y → x.1 ≤ w + y.1) →
        ∃ xs, MergeTrace w row i j xs ∧
          xs.Perm (row.drop i ++ (row.drop j).map (includeItem w)) ∧
          xs.Pairwise (fun x y : Entry => x.1 ≤ y.1) := by
      intro x hx hc
      obtain ⟨xs, hT, hP, hS⟩ := ih (row.length - (i+1) + (row.length - j))
        (by have := lt i x hx; omega) (i+1) j rfl
      refine ⟨x::xs, MergeTrace.left hx hc hT, ?_, ?_⟩
      · rw [dsome i x hx]; exact hP.cons x
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hS⟩
        rcases List.mem_append.mp (hP.mem_iff.mp hz) with hz | hz
        · exact dge i x hx z (by rw [dsome i x hx]; exact List.mem_cons_of_mem _ hz)
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
          cases hj : row[j]? with
          | none => rw [dnone j hj] at hu; simp at hu
          | some y =>
            have h1 := hc y hj
            have h2 := dge j y hj u hu
            show x.1 ≤ w + u.1
            omega
    have stepR : ∀ y, row[j]? = some y → (∀ x, row[i]? = some x → w + y.1 < x.1) →
        ∃ xs, MergeTrace w row i j xs ∧
          xs.Perm (row.drop i ++ (row.drop j).map (includeItem w)) ∧
          xs.Pairwise (fun x y : Entry => x.1 ≤ y.1) := by
      intro y hy hc
      obtain ⟨ys, hT, hP, hS⟩ := ih (row.length - i + (row.length - (j+1)))
        (by have := lt j y hy; omega) i (j+1) rfl
      refine ⟨includeItem w y :: ys, MergeTrace.right hy hc hT, ?_, ?_⟩
      · rw [dsome j y hy, List.map_cons]
        exact (hP.cons _).trans List.perm_middle.symm
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hS⟩
        rcases List.mem_append.mp (hP.mem_iff.mp hz) with hz | hz
        · cases hi' : row[i]? with
          | none => rw [dnone i hi'] at hz; simp at hz
          | some x =>
            have h1 := hc x hi'
            have h2 := dge i x hi' z hz
            show w + y.1 ≤ z.1
            omega
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
          have h2 := dge j y hy u (by rw [dsome j y hy]; exact List.mem_cons_of_mem _ hu)
          show w + y.1 ≤ w + u.1
          omega
    cases hx : row[i]? with
    | none =>
      cases hy : row[j]? with
      | none =>
        refine ⟨[], MergeTrace.done hx hy, ?_, List.Pairwise.nil⟩
        rw [dnone i hx, dnone j hy]; simp
      | some y => exact stepR y hy (fun x h => by simp [hx] at h)
    | some x =>
      cases hy : row[j]? with
      | none => exact stepL x hx (fun y h => by simp [hy] at h)
      | some y =>
        by_cases h : x.1 ≤ w + y.1
        · exact stepL x hx (fun y' h' => by
            rw [hy] at h'; obtain rfl := Option.some.inj h'; exact h)
        · exact stepR y hy (fun x' h' => by
            rw [hx] at h'; obtain rfl := Option.some.inj h'; omega)
  have key : ∀ ws : List ℕ, ∃ out earlier, Network ws (out::earlier) ∧
      out.Perm (subsets ws) ∧ out.Pairwise (fun x y : Entry => x.1 ≤ y.1) ∧
      (out::earlier).length = ws.length + 1 ∧ out.length = 2^ws.length ∧
      ((out::earlier).map List.length).sum = 2^(ws.length+1) - 1 := by
    intro ws
    induction ws with
    | nil =>
      exact ⟨[(0, [])], [], Network.seed, List.Perm.refl _,
        List.pairwise_singleton _ _, rfl, rfl, rfl⟩
    | cons w ws ih =>
      obtain ⟨lo, earlier, hN, hP, hS, hL, hlen, hsum⟩ := ih
      obtain ⟨hi, hT, hP2, hS2⟩ := merge w lo hS _ 0 0 rfl
      simp only [List.drop_zero] at hP2
      have hlen2 : hi.length = 2^(ws.length+1) := by
        rw [hP2.length_eq, List.length_append, List.length_map, hlen, pow_succ]; ring
      refine ⟨hi, lo::earlier, Network.stage hN hT, ?_, hS2, ?_, ?_, ?_⟩
      · show hi.Perm (subsets ws ++ (subsets ws).map (includeItem w))
        exact hP2.trans (hP.append (hP.map _))
      · simp only [List.length_cons] at hL ⊢; omega
      · simp only [List.length_cons]; exact hlen2
      · simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum ⊢
        have h1 := Nat.one_le_two_pow (n := ws.length + 1)
        have h2 : 2^(ws.length+1+1) = 2 * 2^(ws.length+1) := by rw [pow_succ]; ring
        rw [h2, hlen2]
        omega
  intro ws _ _
  obtain ⟨out, earlier, h1, h2, h3, h4, _, h6⟩ := key ws
  refine ⟨out, earlier, h1, h2, h3, fun t => ?_, h6⟩
  rw [← h4]
  exact List.length_filter_le _ _
