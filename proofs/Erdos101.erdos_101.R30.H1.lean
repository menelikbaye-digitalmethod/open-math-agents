import OMAReductions.R_Erdos101_erdos_101_R30
open EuclideanGeometry OMA.R_Erdos101_erdos_101_R30 Finset
open scoped Classical

theorem pk {α β : Type*} {A : Finset α} {X : Finset β} {f : α → Finset β} {v : ℕ}
    (d : (A : Set α).PairwiseDisjoint f) (s : ∀ i ∈ A, f i ⊆ X) (c : ∀ i ∈ A, #(f i) = v) :
    #A * v ≤ #X := by
  rw [← sum_const_nat c, ← card_biUnion d]
  exact card_le_card (biUnion_subset.2 s)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R30.H1 := by
  intro S B hb
  have U : ∀ L ∈ B, ∀ M ∈ B, L ≠ M → ∀ w z : ℝ², w ∈ L → w ∈ M → z ∈ L → z ∈ M → w = z :=
    fun L hL M hM n w z a b c d => by_contra fun h =>
      n ((line_through (hb L hL) a c h).symm.trans (line_through (hb M hM) b d h))
  let X := (B ×ˢ B).filter fun q => ∃ z, (q.1 ∈ B ∧ q.2 ∈ B) ∧ q.1 ≠ q.2 ∧ z ∉ S ∧ z ∈ q.1 ∧ z ∈ q.2
  choose! g hX using fun q (h : q ∈ X) => (mem_filter.1 h).2
  refine ⟨X, g, X.image g, filter_subset .., disjoint_left.2 (forall_mem_image.2 fun q h => (hX q h).2.2.1),
    fun q h => let ⟨⟨a, b⟩, n, _, c, d⟩ := hX q h
      ⟨n, mem_image_of_mem g h, fun w => ⟨fun e => U _ a _ b n _ _ e.1 e.2 c d, fun e => e ▸ ⟨c, d⟩⟩⟩,
    fun L hL => ?_, forall_mem_image.2 fun q h => let ⟨⟨a, b⟩, n, _, c, d⟩ := hX q h
      one_lt_card.2 ⟨_, mem_filter.2 ⟨a, c⟩, _, mem_filter.2 ⟨b, d⟩, n⟩, ?_⟩
  · let P := S.filter (· ∈ L)
    let N := S.filter (· ∉ L)
    let A := B.filter fun M => ¬∃ z ∈ L, z ∈ M
    let Q := fun p => B.filter fun M => M ≠ L ∧ p ∈ M
    have F : ∀ M ∈ B, (M : Set ℝ²).Nonempty ∧ Module.finrank ℝ M.direction = 1 := fun M h => by
      obtain ⟨⟨a, -, b, -, n, rfl⟩, -⟩ := hb M h
      exact ⟨⟨a, left_mem_affineSpan_pair ..⟩, by
        rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.2 n)]⟩
    have D : ∀ M ∈ B, (¬∃ z ∈ L, z ∈ M) → M.direction = L.direction := fun M hM h => by
      have := Submodule.finrank_lt fun t => h (let ⟨z, a, b⟩ :=
        AffineSubspace.inter_nonempty_of_nonempty_of_sup_direction_eq_top (F M hM).1 (F L hL).1 t; ⟨z, b, a⟩)
      simp at this
      exact (Submodule.eq_of_le_of_finrank_le le_sup_left (by linarith [(F M hM).2])).trans
        (Submodule.eq_of_le_of_finrank_le le_sup_right (by linarith [(F L hL).2])).symm
    have hA : #A * 4 ≤ #N := by
      refine pk (f := fun M => S.filter (· ∈ M)) (fun M hM M' hM' n => disjoint_left.2 fun x a b => n ?_)
        (fun M hM x hx => ?_) fun M hM => ?_ <;> simp only [mem_coe, mem_filter, A] at *
      · exact AffineSubspace.ext_of_direction_eq ((D M hM.1 hM.2).trans (D M' hM'.1 hM'.2).symm) ⟨x, a.2, b.2⟩
      · exact mem_filter.2 ⟨hx.1, fun xL => hM.2 ⟨x, xL, hx.2⟩⟩
      · exact four_points (hb M hM.1)
    have hQ := card_biUnion_le_card_mul P Q (#N / 3) fun p hp => (Nat.le_div_iff_mul_le three_pos).2 (by
      obtain ⟨pS, pL⟩ := mem_filter.1 hp
      refine pk (f := fun M => (S.filter (· ∈ M)).erase p) (fun M hM M' hM' n => disjoint_left.2 fun x a b => ?_)
        (fun M hM x hx => ?_) fun M hM => ?_ <;> simp only [mem_coe, mem_erase, mem_filter, Q] at *
      · exact a.1 (U M hM.1 M' hM'.1 n x p a.2.2 b.2.2 hM.2.2 hM'.2.2)
      · exact mem_filter.2 ⟨hx.2.1, fun xL => hx.1 (U M hM.1 L hL hM.2.1 x p hx.2.2 xL hM.2.2 pL)⟩
      · rw [card_erase_of_mem (mem_filter.2 ⟨pS, hM.2.2⟩), four_points (hb M hM.1)]; rfl)
    have h4 : #P = 4 := four_points (hb L hL)
    have : #P + #N = #S := card_filter_add_card_filter_not _
    rw [h4] at hQ
    have := (card_le_card (show B ⊆ insert L (A ∪ P.biUnion Q ∪ B.filter fun M => (L, M) ∈ X) from fun M hM => by
      simp only [mem_insert, mem_union, mem_biUnion, mem_filter, A, P, Q, hM, true_and]
      by_cases e : M = L
      · exact .inl e
      by_cases h : ∃ z ∈ L, z ∈ M
      · obtain ⟨z, zL, zM⟩ := h
        by_cases zS : z ∈ S
        · exact .inr (.inl (.inr ⟨z, ⟨zS, zL⟩, e, zM⟩))
        exact .inr (.inr (mem_filter.2 ⟨mem_product.2 ⟨hL, hM⟩, z, ⟨hL, hM⟩, Ne.symm e, zS, zL, zM⟩))
      exact .inr (.inl (.inl h)))).trans ((card_insert_le _ _).trans
        (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
    omega
  · rw [card_eq_sum_card_image g X]
    refine sum_congr rfl (forall_mem_image.2 fun q hq => ?_)
    rw [Nat.mul_sub_one, ← offDiag_card]
    congr 1
    ext ⟨L, M⟩
    simp only [mem_offDiag, mem_filter]
    constructor
    · rintro ⟨⟨a, c⟩, ⟨b, d⟩, n⟩
      have r : (L, M) ∈ X := mem_filter.2 ⟨mem_product.2 ⟨a, b⟩, _, ⟨a, b⟩, n, (hX q hq).2.2.1, c, d⟩
      exact ⟨r, U L a M b n _ _ (hX _ r).2.2.2.1 (hX _ r).2.2.2.2 c d⟩
    · rintro ⟨r, e⟩
      obtain ⟨⟨a, b⟩, n, -, c, d⟩ := hX _ r
      exact ⟨⟨a, e ▸ c⟩, ⟨b, e ▸ d⟩, n⟩

