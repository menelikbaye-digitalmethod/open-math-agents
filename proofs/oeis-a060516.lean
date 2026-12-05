import OMAStatements.S_oeis_a060516

namespace OMA.S_oeis_a060516

private def candidates (n : ℕ) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a, b)).filter
    fun e => decide (e.1 ≤ e.2)

private theorem candidates_nodup (n : ℕ) : (candidates n).Nodup := by
  apply List.Nodup.filter
  change ((List.finRange n).product (List.finRange n)).Nodup
  exact List.Nodup.product (List.nodup_finRange n) (List.nodup_finRange n)

private theorem candidates_toFinset (n : ℕ) : (candidates n).toFinset = edges n := by
  ext e
  rcases e with ⟨a, b⟩
  simp [candidates, edges]

private def subsets {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: l => subsets l ++ (subsets l).map (List.cons a)

private theorem subsets_eq {α : Type*} (l : List α) : subsets l = l.sublists' := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [subsets, ih, List.sublists'_cons]

private def good {n : ℕ} (g : List (Fin n × Fin n)) : Bool :=
  (List.finRange n).all (fun v =>
    g.countP (fun e => e.1 == v) + g.countP (fun e => e.2 == v) != 2) &&
  (subsets (List.finRange n)).all (fun s =>
    s.isEmpty || (s.length == n) ||
      g.any (fun e => s.contains e.1 != s.contains e.2))

private theorem degree_list {n : ℕ} (g : List (Fin n × Fin n)) (hg : g.Nodup)
    (v : Fin n) : degree g.toFinset v =
      g.countP (fun e => e.1 == v) + g.countP (fun e => e.2 == v) := by
  have aux (p : (Fin n × Fin n) → Prop) [DecidablePred p] :
      (g.toFinset.filter p).card = g.countP (fun e => decide (p e)) := by
    rw [List.countP_eq_length_filter]
    have eq : g.toFinset.filter p = (g.filter (fun e => decide (p e))).toFinset := by
      ext e
      simp
    rw [eq, List.toFinset_card_of_nodup (hg.filter _)]
  simp only [degree, aux]
  congr 2

private theorem sublists_cover {α : Type*} [DecidableEq α] (l : List α) (s : Finset α)
    (hs : s ⊆ l.toFinset) :
    ∃ t ∈ l.sublists', t.toFinset = s := by
  refine ⟨l.filter (fun a => decide (a ∈ s)), List.mem_sublists'.2
    List.filter_sublist, ?_⟩
  ext a
  simpa using (and_iff_right_of_imp (fun ha => List.mem_toFinset.1 (hs ha)) :
    (a ∈ l ∧ a ∈ s) ↔ a ∈ s)

private theorem good_eq {n : ℕ} (g : List (Fin n × Fin n)) (hg : g.Nodup) :
    good g = true ↔
      (∀ v, degree g.toFinset v ≠ 2) ∧
      (∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ →
        ∃ e ∈ g.toFinset, ¬ (e.1 ∈ s ↔ e.2 ∈ s)) := by
  simp only [good, subsets_eq, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    bne_iff_ne, ne_eq, ← degree_list g hg]
  apply and_congr_right
  intro _
  have cut (s : List (Fin n)) (hs : s ∈ (List.finRange n).sublists') :
      (s.isEmpty || (s.length == n) ||
        g.any (fun e => s.contains e.1 != s.contains e.2)) = true ↔
      (s.toFinset.Nonempty → s.toFinset ≠ Finset.univ →
        ∃ e ∈ g.toFinset, ¬ (e.1 ∈ s.toFinset ↔ e.2 ∈ s.toFinset)) := by
    have hnodup := (List.nodup_finRange n).sublist (List.mem_sublists'.1 hs)
    have hcard : s.length = n ↔ s.toFinset = Finset.univ := by
      simpa only [List.toFinset_card_of_nodup hnodup, Fintype.card_fin] using
        (Finset.card_eq_iff_eq_univ (s := s.toFinset))
    have hne : s.isEmpty = true ↔ ¬s.toFinset.Nonempty := by simp
    simp only [Bool.or_eq_true, beq_iff_eq, hcard, hne, List.any_eq_true,
      List.mem_toFinset, bne_iff_ne]
    simp only [List.contains_eq_mem, ne_eq, decide_eq_decide]
    classical
    by_cases he : s.toFinset.Nonempty <;> by_cases hf : s.toFinset = Finset.univ <;> simp [he, hf]
  constructor
  · intro h s
    obtain ⟨t, ht, rfl⟩ := sublists_cover (List.finRange n) s (by simp)
    exact (cut t ht).mp (h t ht)
  · intro h s hs
    exact (cut s hs).mpr (h s.toFinset)

private def tally (n : ℕ) : ℕ := (candidates n).sublists'.countP good

-- A subset of the ordered edge list has a unique sublist representative.
private theorem connectedCount_eq (n : ℕ) : connectedCount n = tally n := by
  classical
  let l := candidates n
  have hl := candidates_nodup n
  have hlist (g : List (Fin n × Fin n)) (hg : g ∈ l.sublists') :
      g.toFinset ∈ (reducedGraphs n).filter (fun G =>
        ∀ s ∈ (Finset.univ : Finset (Fin n)).powerset, s.Nonempty → s ≠ Finset.univ →
          ∃ e ∈ G, ¬ (e.1 ∈ s ↔ e.2 ∈ s)) ↔ good g = true := by
    rw [good_eq g (hl.sublist (List.mem_sublists'.mp hg))]
    have hsub : g.toFinset ⊆ edges n := by
      rw [← candidates_toFinset n]
      intro e he
      exact List.mem_toFinset.mpr ((List.mem_sublists'.mp hg).subset (List.mem_toFinset.mp he))
    simp [reducedGraphs, hsub]
  unfold connectedCount tally
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_sublists'.mpr hl).filter good)]
  symm
  apply Finset.card_bij (fun g _ => g.toFinset)
  · intro g hg
    have hm := List.mem_filter.mp (List.mem_toFinset.mp hg)
    exact (hlist g hm.1).mpr hm.2
  · intro a ha b hb hab
    have ha' := (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
    have hb' := (List.mem_filter.mp (List.mem_toFinset.mp hb)).1
    apply (hl.perm_iff_eq_of_sublist (List.mem_sublists'.mp ha')
      (List.mem_sublists'.mp hb')).mp
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact hl.sublist (List.mem_sublists'.mp ha')
    · exact hl.sublist (List.mem_sublists'.mp hb')
    · exact hab
  · intro G hG
    have hsub : G ⊆ l.toFinset := by
      rw [candidates_toFinset n]
      exact Finset.mem_powerset.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hG).1).1
    obtain ⟨g, hg, rfl⟩ := sublists_cover l G hsub
    exact ⟨g, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hg, (hlist g hg).mp hG⟩), rfl⟩

-- Count the two choices for each edge without materializing the list of graphs.
private def countChoices {α : Type*} (p : List α → Bool) : List α → List α → ℕ
  | [], g => if p g then 1 else 0
  | a :: l, g => countChoices p l g + countChoices p l (g ++ [a])

private theorem countChoices_eq {α : Type*} (p : List α → Bool) (l g : List α) :
    countChoices p l g = l.sublists'.countP (fun t => p (g ++ t)) := by
  induction l generalizing g with
  | nil => cases h : p g <;> simp [countChoices, h]
  | cons a l ih =>
      simp [countChoices, ih, List.sublists'_cons, List.countP_append, List.countP_map,
        Function.comp_def, List.append_assoc]

private theorem tally_eq (n : ℕ) : tally n = countChoices good (candidates n) [] := by
  simp [tally, countChoices_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tally_values :
    (List.range 6).map tally = [1, 1, 4, 13, 203, 7754] := by
  change [tally 0, tally 1, tally 2, tally 3, tally 4, tally 5] = _
  simp only [tally_eq]
  decide +kernel

end OMA.S_oeis_a060516

theorem OMA.solution : type_of% @OMA.S_oeis_a060516.main := by
  rw [show OMA.S_oeis_a060516.connectedCount = OMA.S_oeis_a060516.tally from
    funext OMA.S_oeis_a060516.connectedCount_eq]
  exact OMA.S_oeis_a060516.tally_values
