import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R2

/-! The ordered-centre extraction is due to @bennybuoy (#76474).
The two incidence averages adapt @futurum-dev (#67549). -/
open EuclideanGeometry
open scoped Classical Finset
namespace MarkedExtraction
noncomputable section
lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

theorem collinear_finset_of_subset_line {T : Finset ℝ²} {a b : ℝ²}
    (hT : ∀ p ∈ T, p ∈ line[ℝ, a, b]) : Collinear ℝ (T : Set ℝ²) := by
  have hgen : ∀ U : Finset ℝ², (∀ p ∈ U, p ∈ line[ℝ, a, b]) →
      Collinear ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      simpa using collinear_pair ℝ a b
    | @insert p U hp ih =>
      intro hU
      have hU' := ih (fun q hq => hU q (Finset.mem_insert_of_mem hq))
      have hpL : p ∈ line[ℝ, a, b] := hU p (Finset.mem_insert_self p U)
      have hsub : ({a, b} : Set ℝ²) ⊆ (U : Set ℝ²) ∪ ({a, b} : Set ℝ²) := Set.subset_union_right
      have hmem : p ∈ affineSpan ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) :=
        affineSpan_mono ℝ hsub hpL
      rw [Finset.coe_insert, Set.insert_union]
      exact (collinear_insert_iff_of_mem_affineSpan hmem).mpr hU'
  exact (hgen T hT).subset Set.subset_union_left

/-- Under `NonCollinearFor 5 S`, any line `line[R, a, b]` contains at most four points of `S`. -/
theorem line_card_le_four {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hcap (T : Set ℝ²) (Finset.coe_subset.mpr (hTsub.trans (Finset.filter_subset ..)))
    T.finite_toSet (by simpa using hTcard)
  exact collinear_finset_of_subset_line fun p hp => (Finset.mem_filter.mp (hTsub hp)).2


lemma average (T W : Finset ℝ²) (J : ℝ² → Finset ℝ²) (d e : ℝ)
    (hn : 0 < (T.card : ℝ)) (hd : 0 ≤ d) (hw : e*T.card ≤ W.card)
    (hj : ∀ w ∈ W, J w ⊆ T ∧ d*T.card ≤ (J w).card) :
    ∃ u ∈ T, e*d*T.card ≤ ((W.filter fun w => u ∈ J w).card : ℝ) := by
  classical
  have he := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := W) (t := T)
    (fun w u => u ∈ J w)
  simp only [Finset.bipartiteAbove,Finset.bipartiteBelow] at he
  have eq (w) (h : w ∈ W) : (T.filter fun u => u ∈ J w) = J w := by
    ext u
    exact Finset.mem_filter.trans ⟨And.right,fun a => ⟨(hj w h).1 a,a⟩⟩
  have hr := congrArg (Nat.cast : ℕ → ℝ) he
  push_cast at hr
  apply Finset.exists_le_of_sum_le (f := fun _ => e*d*(T.card : ℝ)) (g := fun u =>
    ((W.filter fun w => u ∈ J w).card : ℝ)) (Finset.card_pos.mp (by exact_mod_cast hn))
  rw [← hr,Finset.sum_const,nsmul_eq_mul]
  calc
    _ = (e*T.card)*(d*T.card) := by ring
    _ ≤ (W.card : ℝ)*(d*T.card) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = ∑ _ ∈ W, d*(T.card : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun w h => by rw [eq w h]; exact (hj w h).2

lemma thin (T W : Finset ℝ²) (u : ℝ²) (hs : W ⊆ T) (hc : NonCollinearFor 5 (T : Set ℝ²)) :
    ∃ Y ⊆ W, W.card ≤ 4*Y.card ∧ Set.InjOn (fun w => line[ℝ,u,w]) (Y : Set ℝ²) := by
  classical
  let f := fun w : ℝ² => line[ℝ,u,w]
  obtain ⟨Y,hY,hi,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (s := W) (t := W.image f) (f := f) (by
      intro q hq
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
      exact ⟨w,hw,rfl⟩)
  refine ⟨Y,hY,?_,hi⟩
  rw [← Finset.card_image_of_injOn hi,he]
  apply Finset.card_le_mul_card_image
  intro L hL
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hL
  apply le_trans (Finset.card_le_card ?_) (line_card_le_four hc u w)
  intro x hx
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hs hx,?_⟩
  change x ∈ f w
  rw [← he]
  exact right_mem_affineSpan_pair ..

lemma neighbors (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (w : ℝ²)
    (ha : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (A.filter fun L => w ∈ L).card ≤
      (T.filter fun u => u ≠ w ∧ line[ℝ,u,w] ∈ A).card := by
  classical
  let P := A.filter fun L => w ∈ L
  have pick (L) (h : L ∈ P) : ∃ u ∈ T, u ≠ w ∧ line[ℝ,u,w] = L := by
    obtain ⟨hA,hw⟩ := Finset.mem_filter.mp h
    have hc := four_points (ha L hA)
    obtain ⟨a,h1,b,h2,hn⟩ := Finset.one_lt_card.mp (show 1 < (T.filter fun x => x ∈ L).card by omega)
    have aux (u) (hu : u ∈ T.filter fun x => x ∈ L) (hn : u ≠ w) :=
      line_through (ha L hA) (Finset.mem_filter.mp hu).2 hw hn
    by_cases h : a = w
    · exact ⟨b,(Finset.mem_filter.mp h2).1,h ▸ hn.symm,aux _ h2 (h ▸ hn.symm)⟩
    · exact ⟨a,(Finset.mem_filter.mp h1).1,h,aux _ h1 h⟩
  let rep L := if h : L ∈ P then (pick L h).choose else w
  have spec L (h : L ∈ P) : rep L ∈ T ∧ rep L ≠ w ∧ line[ℝ,rep L,w] = L := by
    simpa [rep,h] using (pick L h).choose_spec
  apply Finset.card_le_card_of_injOn rep
  · intro L hL
    obtain ⟨ht,hn,he⟩ := spec L hL
    exact Finset.mem_filter.mpr ⟨ht,hn,by rw [he]; exact (Finset.mem_filter.mp hL).1⟩
  · intro L hL M hM h
    rw [← (spec L hL).2.2,← (spec M hM).2.2,h]

set_option maxHeartbeats 1500000 in
theorem result : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2.H1 := by
  classical
  intro C c hc
  obtain ⟨N,hN⟩ := exists_nat_gt (256*(C:ℝ)/c^2 + 16/c)
  refine ⟨c*(c/2)*(c/2)/16,by positivity,N,?_⟩
  intro T B W D A hn hcap hBT hB hWT hW hD hA hd
  have nn : (256*(C:ℝ)/c^2 + 16/c) < T.card := hN.trans_le (by exact_mod_cast hn)
  have npos : 0 < (T.card : ℝ) := lt_trans (by positivity) nn
  have cn : 16 < c*T.card := by
    have h : 16/c < (T.card:ℝ) := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) nn
    exact (div_lt_iff₀ hc).mp h |>.trans_eq (mul_comm ..)
  have bb : 16*(B.card:ℝ) ≤ c*T.card := by
    have h : 256*(C:ℝ)/c^2 < T.card := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) nn
    have hh := mul_le_mul_of_nonneg_right ((div_lt_iff₀ (sq_pos_of_pos hc)).mp h).le npos.le
    have hb : (B.card:ℝ)^2 ≤ C*(T.card:ℝ) := by exact_mod_cast hB
    by_contra! hlt
    have hf := mul_self_lt_mul_self (show 0 ≤ c*(T.card:ℝ) by positivity) hlt
    nlinarith
  let J (w : ℝ²) := T.filter fun u => u ≠ w ∧ line[ℝ,u,w] ∈ A
  have size w (h : w ∈ W) : c*T.card ≤ ((J w).card:ℝ) :=
    hD.trans (by exact_mod_cast (hd w h).trans (neighbors T A w hA))
  have rem (w : ℝ²) (hw : w ∈ W) (bad : Finset ℝ²) (hb : (bad.card:ℝ) ≤ c*T.card/2) :
      c/2*T.card ≤ (((J w \ bad).card):ℝ) := by
    have hh := Finset.card_le_card_sdiff_add_card (s := J w) (t := bad)
    have hh' : ((J w).card:ℝ) ≤ ((J w \ bad).card:ℝ) + bad.card := by exact_mod_cast hh
    linarith [size w hw]
  obtain ⟨u,hu,hU⟩ := average T W (fun w => J w \ B) (c/2) c npos (by positivity) hW
    (fun w hw => ⟨Finset.sdiff_subset.trans (Finset.filter_subset ..),rem w hw B (by linarith)⟩)
  let U := W.filter fun w => u ∈ J w \ B
  change c*(c/2)*T.card ≤ (U.card:ℝ) at hU
  have un : U.Nonempty := Finset.card_pos.mp (by exact_mod_cast (lt_of_lt_of_le (by positivity) hU : (0:ℝ)<U.card))
  obtain ⟨w0,hw0⟩ := un
  have ub : u ∉ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw0).2).2
  let blocked := B.biUnion fun b => T.filter fun v => v ∈ line[ℝ,u,b]
  have bcount : blocked.card ≤ B.card*4 := Finset.card_biUnion_le_card_mul _ _ _ (fun b _ => line_card_le_four hcap u b)
  let bad w := blocked ∪ (T.filter fun v => v ∈ line[ℝ,u,w])
  have bsize w : ((bad w).card:ℝ) ≤ c*T.card/2 := by
    have h : (bad w).card ≤ B.card*4+4 := (Finset.card_union_le ..).trans
      (Nat.add_le_add bcount (line_card_le_four hcap u w))
    have hh : ((bad w).card:ℝ) ≤ (B.card:ℝ)*4+4 := by exact_mod_cast h
    linarith
  obtain ⟨v,hv,hV⟩ := average T U (fun w => J w \ bad w) (c/2) (c*(c/2)) npos (by positivity) hU
    (fun w hw => ⟨Finset.sdiff_subset.trans (Finset.filter_subset ..),rem w (Finset.mem_filter.mp hw).1 _ (bsize w)⟩)
  let V := U.filter fun w => v ∈ J w \ bad w
  change c*(c/2)*(c/2)*T.card ≤ (V.card:ℝ) at hV
  have sub : V ⊆ W := (Finset.filter_subset ..).trans (Finset.filter_subset ..)
  have spec w (hw : w ∈ V) : u ≠ w ∧ line[ℝ,u,w] ∈ A ∧ line[ℝ,v,w] ∈ A ∧
      v ∉ line[ℝ,u,w] ∧ v ∉ blocked := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hw
    have h3 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).2).1).2
    have h4 := Finset.mem_sdiff.mp h2
    exact ⟨h3.1,h3.2,(Finset.mem_filter.mp h4.1).2.2,
      fun h => h4.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,h⟩)),
      fun h => h4.2 (Finset.mem_union_left _ h)⟩
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < V.card by exact_mod_cast
    (lt_of_lt_of_le (by positivity) hV : (0:ℝ)<V.card))
  have huv : u ≠ v := fun h => (spec w hw).2.2.2.1 (h ▸ left_mem_affineSpan_pair ..)
  obtain ⟨Z,hZ,hZc,hZi⟩ := thin T V u (sub.trans hWT) hcap
  obtain ⟨X,hX,hXc,hXi⟩ := thin T Z v (hZ.trans (sub.trans hWT)) hcap
  refine ⟨u,hu,v,hv,huv,?_,X,hX.trans (hZ.trans sub),?_,?_,hZi.mono hX,hXi⟩
  · intro b hb hL
    have he : line[ℝ,u,b] = line[ℝ,u,v] := affineSpan_pair_eq_of_mem_of_mem_of_ne
      (left_mem_affineSpan_pair ..) hL (fun h => ub (h ▸ hb))
    exact (spec w hw).2.2.2.2 (Finset.mem_biUnion.mpr ⟨b,hb,
      Finset.mem_filter.mpr ⟨hv,he ▸ right_mem_affineSpan_pair ..⟩⟩)
  · have hz : (V.card:ℝ) ≤ 4*Z.card := by exact_mod_cast hZc
    have hx : (Z.card:ℝ) ≤ 4*X.card := by exact_mod_cast hXc
    linarith
  · intro p hp
    have h := spec p (hZ (hX hp))
    refine ⟨?_,h.2.1,h.2.2.1⟩
    intro hL
    have he : line[ℝ,u,p] = line[ℝ,u,v] := affineSpan_pair_eq_of_mem_of_mem_of_ne
      (left_mem_affineSpan_pair ..) hL h.1
    exact h.2.2.2.1 (he ▸ right_mem_affineSpan_pair ..)
end
end MarkedExtraction
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2.H1 := MarkedExtraction.result
