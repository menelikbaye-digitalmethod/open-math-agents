import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R3

-- Step Erdos743.erdos_743.variants.bounded_degree.R3.H2: hypothesis H2 of reduction Erdos743.erdos_743.variants.bounded_degree.R3
-- Credit: @muhuuh

/-!
# The absorbing assignment (step H2 of reduction R3)

Hall's theorem for the indices `j ∈ J`, each offered the edges of `L` through its vertex `x j`.
For a set `S` of indices with vertex set `U` (`u = #U`, `a = #A`):

* if `16 (u - 1) ≤ 5 (a - 1)`, every vertex `v ∈ U` has at least `deg v - (u - 1)` edges leaving `U`,
  which is at least the number of indices at `v`; these edges are different for different `v`;
* otherwise `W = A \ U` has `16 #W < 11 (a - 1)`. The edges missing `U` lie inside `W`, so there are
  at most `#W (#W - 1) / 2` of them, while `W` carries at least `#W (7/16 (a - 1))` indices, which
  is more. Since `#J ≤ #L.edgeFinset`, the indices at `U` are at most the edges meeting `U`.
-/

open Finset SimpleGraph
open scoped Classical

/-- Hall's condition: a set `S ⊆ J` of indices meets at least `#S` edges of `L` through the
vertices of its indices. -/
private lemma r3h2_hall {n : ℕ} {ι : Type} (J : Finset ι) (A : Finset (Fin n))
    (L : SimpleGraph (Fin n)) (x : ι → Fin n) (hLA : ∀ u v, L.Adj u v → u ∈ A)
    (hdeg : ∀ u ∈ A, 7 * (#A - 1) ≤ 8 * #(L.neighborFinset u))
    (hxA : ∀ j ∈ J, x j ∈ A)
    (hlo : ∀ u ∈ A, 7 * (#A - 1) ≤ 16 * #{j ∈ J | x j = u})
    (hhi : ∀ u ∈ A, 16 * #{j ∈ J | x j = u} ≤ 9 * (#A - 1))
    (hJ : #J ≤ #L.edgeFinset) (S : Finset ι) (hS : S ⊆ J) :
    #S ≤ #(L.edgeFinset.filter (fun e => ∃ v ∈ S.image x, v ∈ e)) := by
  set U := S.image x with hU
  set E := L.edgeFinset.filter (fun e => ∃ v ∈ U, v ∈ e) with hE
  have hUA : U ⊆ A := by
    intro v hv
    rw [hU, mem_image] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    exact hxA j (hS hj)
  have hS_le : #S ≤ ∑ v ∈ U, #{j ∈ J | x j = v} := by
    calc #S ≤ #(U.biUnion (fun v => J.filter (fun j => x j = v))) := by
          apply card_le_card
          intro j hj
          rw [mem_biUnion]
          exact ⟨x j, mem_image_of_mem x hj, mem_filter.2 ⟨hS hj, rfl⟩⟩
      _ ≤ ∑ v ∈ U, #{j ∈ J | x j = v} := card_biUnion_le
  by_cases hcase : 16 * (#U - 1) ≤ 5 * (#A - 1)
  · -- a small vertex set: count the edges leaving `U`, vertex by vertex
    have hsub : U.biUnion (fun v => (L.neighborFinset v \ U).image (fun w => s(v, w))) ⊆ E := by
      intro e he
      rw [mem_biUnion] at he
      obtain ⟨v, hv, he⟩ := he
      rw [mem_image] at he
      obtain ⟨w, hw, rfl⟩ := he
      rw [mem_sdiff, mem_neighborFinset] at hw
      rw [hE, mem_filter, mem_edgeFinset, mem_edgeSet]
      exact ⟨hw.1, v, hv, Sym2.mem_mk_left v w⟩
    have hdisj : (U : Set (Fin n)).PairwiseDisjoint
        (fun v => (L.neighborFinset v \ U).image (fun w => s(v, w))) := by
      intro v hv v' hv' hvv'
      rw [Function.onFun, Finset.disjoint_left]
      intro e he he'
      rw [mem_image] at he he'
      obtain ⟨w, hw, rfl⟩ := he
      obtain ⟨w', hw', heq⟩ := he'
      rw [mem_sdiff] at hw hw'
      rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hvv' h1.symm
      · exact hw.2 (h1 ▸ (mem_coe.1 hv'))
    have hcard_bu : #(U.biUnion (fun v => (L.neighborFinset v \ U).image (fun w => s(v, w)))) =
        ∑ v ∈ U, #(L.neighborFinset v \ U) := by
      rw [card_biUnion hdisj]
      apply sum_congr rfl
      intro v _
      exact card_image_of_injective _ (fun w w' h => Sym2.congr_right.1 h)
    have hper : ∀ v ∈ U, #{j ∈ J | x j = v} ≤ #(L.neighborFinset v \ U) := by
      intro v hv
      have hvA := hUA hv
      have h1 := card_sdiff_add_card_inter (L.neighborFinset v) U
      have h2 : #(L.neighborFinset v ∩ U) ≤ #U - 1 := by
        have hsub' : L.neighborFinset v ∩ U ⊆ U.erase v := by
          intro w hw
          rw [mem_inter, mem_neighborFinset] at hw
          exact mem_erase.2 ⟨hw.1.ne.symm, hw.2⟩
        calc #(L.neighborFinset v ∩ U) ≤ #(U.erase v) := card_le_card hsub'
          _ = #U - 1 := card_erase_of_mem hv
      have h3 := hdeg v hvA
      have h4 := hhi v hvA
      omega
    calc #S ≤ ∑ v ∈ U, #{j ∈ J | x j = v} := hS_le
      _ ≤ ∑ v ∈ U, #(L.neighborFinset v \ U) := sum_le_sum hper
      _ = #(U.biUnion (fun v => (L.neighborFinset v \ U).image (fun w => s(v, w)))) :=
          hcard_bu.symm
      _ ≤ #E := card_le_card hsub
  · -- a large vertex set: the few vertices outside `U` carry more indices than edges
    push Not at hcase
    set W := A \ U with hW
    have hWcard : #W = #A - #U := card_sdiff_of_subset hUA
    have hUle : #U ≤ #A := card_le_card hUA
    -- indices at `U` and outside `U`
    have hJsplit : #(J.filter (fun j => x j ∈ U)) + #(J.filter (fun j => ¬ x j ∈ U)) = #J :=
      card_filter_add_card_filter_not _
    have hS_le2 : #S ≤ #(J.filter (fun j => x j ∈ U)) :=
      card_le_card (fun j hj => mem_filter.2 ⟨hS hj, mem_image_of_mem x hj⟩)
    have hfib : (W : Set (Fin n)).PairwiseDisjoint (fun v => J.filter (fun j => x j = v)) := by
      intro v _ v' _ hvv'
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj hj'
      rw [mem_filter] at hj hj'
      exact hvv' (hj.2.symm.trans hj'.2)
    have hWload : ∑ v ∈ W, #{j ∈ J | x j = v} ≤ #(J.filter (fun j => ¬ x j ∈ U)) := by
      rw [← card_biUnion hfib]
      apply card_le_card
      intro j hj
      rw [mem_biUnion] at hj
      obtain ⟨v, hv, hj⟩ := hj
      rw [mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      rw [hj.2]
      exact (mem_sdiff.1 hv).2
    have hWlo : #W * (7 * (#A - 1)) ≤ 16 * ∑ v ∈ W, #{j ∈ J | x j = v} := by
      rw [mul_sum]
      have := card_nsmul_le_sum W (fun v => 16 * #{j ∈ J | x j = v}) (7 * (#A - 1))
        (fun v hv => hlo v (mem_sdiff.1 hv).1)
      rw [smul_eq_mul] at this
      exact this
    -- edges missing `U` lie inside `W`
    set E' := L.edgeFinset.filter (fun e => ¬ ∃ v ∈ U, v ∈ e) with hE'
    have hEsplit : #E + #E' = #L.edgeFinset := card_filter_add_card_filter_not _
    have hE'sub : E' ∪ W.image Sym2.diag ⊆ W.sym2 := by
      intro e he
      rw [mem_union] at he
      rw [mem_sym2_iff]
      rcases he with he | he
      · rw [hE', mem_filter, mem_edgeFinset] at he
        obtain ⟨he, hnot⟩ := he
        intro v hv
        refine mem_sdiff.2 ⟨?_, fun hvU => hnot ⟨v, hvU, hv⟩⟩
        induction e using Sym2.ind with
        | _ a b =>
        rw [mem_edgeSet] at he
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact hLA _ _ he
        · exact hLA _ _ he.symm
      · rw [mem_image] at he
        obtain ⟨v, hv, rfl⟩ := he
        intro w hw
        rw [Sym2.diag, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl <;> exact hv
    have hE'disj : Disjoint E' (W.image Sym2.diag) := by
      rw [Finset.disjoint_left]
      intro e he he'
      rw [hE', mem_filter, mem_edgeFinset] at he
      rw [mem_image] at he'
      obtain ⟨v, _, rfl⟩ := he'
      exact L.not_isDiag_of_mem_edgeSet he.1 (Sym2.mk_isDiag_iff.2 rfl)
    have hE'bound : #E' + #W ≤ (#W + 1).choose 2 := by
      have h1 := card_le_card hE'sub
      rw [card_union_of_disjoint hE'disj, card_image_of_injective _ Sym2.diag_injective,
        card_sym2] at h1
      exact h1
    have hchoose : (#W + 1).choose 2 * 2 ≤ #W * #W + #W := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      calc (#W + 1) * #W / 2 * 2 ≤ (#W + 1) * #W := Nat.div_mul_le_self _ _
        _ = #W * #W + #W := by ring
    -- arithmetic
    have hw11 : 16 * #W < 11 * (#A - 1) := by omega
    have hkey : 16 * (#W * #W) ≤ 16 * #W + 14 * (#W * (#A - 1)) := by
      have h16 : 16 * #W ≤ 16 + 14 * (#A - 1) := by omega
      calc 16 * (#W * #W) = #W * (16 * #W) := by ring
        _ ≤ #W * (16 + 14 * (#A - 1)) := Nat.mul_le_mul_left _ h16
        _ = 16 * #W + 14 * (#W * (#A - 1)) := by ring
    have hE'le : #E' ≤ ∑ v ∈ W, #{j ∈ J | x j = v} := by
      have hWlo' : #W * (7 * (#A - 1)) = 7 * (#W * (#A - 1)) := by ring
      omega
    omega

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R3.H2 := by
  intro n ι J A L x hLA hdeg hxA hload hJ
  let t : J → Finset (Sym2 (Fin n)) := fun j => L.edgeFinset.filter (fun e => x j ∈ e)
  have hall : ∀ s : Finset J, #s ≤ #(s.biUnion t) := by
    intro s
    have h := r3h2_hall J A L x hLA
      (fun u hu => by rw [card_neighborFinset_eq_degree]; exact hdeg u hu) hxA
      (fun u hu => (hload u hu).1) (fun u hu => (hload u hu).2) hJ
      (s.map (Function.Embedding.subtype _))
      (by
        intro j hj
        rw [mem_map] at hj
        obtain ⟨j', _, rfl⟩ := hj
        exact j'.2)
    rw [card_map] at h
    refine h.trans (card_le_card ?_)
    intro e he
    rw [mem_filter] at he
    obtain ⟨he, v, hv, hve⟩ := he
    rw [mem_image] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    rw [mem_map] at hj
    obtain ⟨j', hj', rfl⟩ := hj
    rw [mem_biUnion]
    exact ⟨j', hj', mem_filter.2 ⟨he, hve⟩⟩
  obtain ⟨f, hfinj, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hmem : ∀ j : J, x j ∈ f j := fun j => (mem_filter.1 (hft j)).2
  have hedge : ∀ j : J, f j ∈ L.edgeSet := fun j => mem_edgeFinset.1 (mem_filter.1 (hft j)).1
  let y : ι → Fin n := fun j => if h : j ∈ J then Sym2.Mem.other (hmem ⟨j, h⟩) else x j
  have hy : ∀ j (h : j ∈ J), s(x j, y j) = f ⟨j, h⟩ := by
    intro j h
    simp only [y, dif_pos h]
    exact Sym2.other_spec (hmem ⟨j, h⟩)
  refine ⟨y, fun j hj => ?_, fun j hj j' hj' heq => ?_⟩
  · have h := hedge ⟨j, hj⟩
    rw [← hy j hj, mem_edgeSet] at h
    exact h
  · have h1 := hy j hj
    have h2 := hy j' hj'
    have h3 : f ⟨j, hj⟩ = f ⟨j', hj'⟩ := by
      rw [← h1, ← h2]
      exact heq
    exact congrArg Subtype.val (hfinj h3)
