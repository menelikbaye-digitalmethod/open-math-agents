import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3

/-! Double-count rich joins to a fourth focus, remove the three forbidden rays,
and choose one representative per ray for each of the four foci in succession. -/

open EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5 (four_points line_through)
open OMA.R_Erdos101_erdos_101_R5_H2_R3 (mem_line_origin_e1 mem_line_origin_e2 mem_line_e1_e2)

namespace OMA.QuadrangleExtraction

private abbrev O : ℝ² := !₂[0, 0]
private abbrev X : ℝ² := !₂[1, 0]
private abbrev Y : ℝ² := !₂[0, 1]
private noncomputable abbrev ray (a p : ℝ²) := line[ℝ, a, p]

private theorem cap {V : Finset ℝ²} (hc : NonCollinearFor 5 (V : Set ℝ²)) (a b : ℝ²) :
    (V.filter (fun p => p ∈ ray a b)).card ≤ 4 := by
  by_contra! many
  obtain ⟨T, hT, h5⟩ := exists_subset_card_eq (show 5 ≤ (V.filter (fun p => p ∈ ray a b)).card by omega)
  apply hc (T : Set ℝ²) (coe_subset.mpr (hT.trans (filter_subset ..))) T.finite_toSet (by simpa using h5)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (hT hp)).2
  exact ⟨t, ht.symm⟩

private theorem trim {T V : Finset ℝ²} (hTV : T ⊆ V) (hc : NonCollinearFor 5 (V : Set ℝ²))
    (a b c d e f : ℝ²) :
    T.card ≤ (T.filter (fun p => p ∉ ray a b ∧ p ∉ ray c d ∧ p ∉ ray e f)).card + 12 := by
  let cut (S : Finset ℝ²) (u v : ℝ²) := S.filter fun p => p ∉ ray u v
  have one (S : Finset ℝ²) (hs : S ⊆ V) (u v : ℝ²) : S.card ≤ (cut S u v).card + 4 := by
    have h := (card_le_card (filter_subset_filter (fun p => p ∈ ray u v) hs)).trans (cap hc u v)
    have eq := card_filter_add_card_filter_not (s := S) (fun p => p ∈ ray u v)
    dsimp [cut]
    omega
  have h₁ := one T hTV a b
  have h₂ := one (cut T a b) ((filter_subset ..).trans hTV) c d
  have h₃ := one (cut (cut T a b) c d) ((filter_subset ..).trans ((filter_subset ..).trans hTV)) e f
  have h : T.card ≤ (cut (cut (cut T a b) c d) e f).card + 12 := by omega
  simpa [cut, filter_filter, and_assoc] using h

private theorem neighbors {V A} {p : ℝ²} (hp : p ∈ (V : Finset ℝ²))
    (hA : ∀ L ∈ (A : Finset (AffineSubspace ℝ ℝ²)), p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    A.card ≤ (V.filter fun q => ray q p ∈ linesWithPointsFor 4 (V : Set ℝ²)).card := by
  let T := V.filter fun q => ray q p ∈ linesWithPointsFor 4 (V : Set ℝ²)
  have hsub : A ⊆ T.image (fun q => ray q p) := by
    intro L hL
    obtain ⟨hpL, h4⟩ := hA L hL
    have hn : ((V.filter (fun q => q ∈ L)).erase p).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_filter.mpr ⟨hp, hpL⟩), four_points h4]
      decide
    obtain ⟨q, hq⟩ := hn
    obtain ⟨hne, hmem⟩ := mem_erase.mp hq
    obtain ⟨hqV, hqL⟩ := mem_filter.mp hmem
    have he := line_through h4 hqL hpL hne
    exact mem_image.mpr ⟨q, mem_filter.mpr ⟨hqV, by change line[ℝ, q, p] ∈ _; rwa [he]⟩, he⟩
  exact (card_le_card hsub).trans card_image_le

private theorem thin {V T : Finset ℝ²} (hc : NonCollinearFor 5 (V : Set ℝ²))
    (hTV : T ⊆ V) (q : ℝ²) :
    ∃ D ⊆ T, Set.InjOn (ray q) (D : Set ℝ²) ∧ T.card ≤ 4 * D.card := by
  let I := T.image (ray q)
  have surj : Set.SurjOn (ray q) (T : Set ℝ²) (I : Set _) := by
    simpa [I] using (T : Set ℝ²).surjOn_image (ray q)
  obtain ⟨D, hDT, hinj, himg⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ surj
  refine ⟨D, hDT, hinj, ?_⟩
  have hcard : D.card = I.card := by rw [← himg, card_image_of_injOn hinj]
  rw [hcard]
  have hm : Set.MapsTo (ray q) (T : Set ℝ²) (I : Set _) := fun p hp => mem_image_of_mem _ hp
  calc
    T.card = ∑ L ∈ I, (T.filter (fun p => ray q p = L)).card := card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _L ∈ I, 4 := by
      apply sum_le_sum
      intro L hL
      obtain ⟨r, _, rfl⟩ := mem_image.mp hL
      apply le_trans (card_le_card ?_) (cap hc q r)
      intro p hp
      obtain ⟨hpT, he⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hTV hpT, he ▸ right_mem_affineSpan_pair ℝ q p⟩
    _ = 4 * I.card := by simp [mul_comm]


private theorem extract : OMA.R_Erdos101_erdos_101_R5_H2_R3.H1 := by
  intro η hη
  obtain ⟨N, hN⟩ := exists_nat_ge (max (24 / η) (48 / η ^ 2))
  refine ⟨η ^ 2 / 1024, by positivity, N, ?_⟩
  intro V W hNV hWV hc hO _ _ hW _ hdeg
  have hn : 0 < (V.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨_, hO⟩
  have hsize : max (24 / η) (48 / η ^ 2) ≤ (V.card : ℝ) :=
    hN.trans (by exact_mod_cast hNV)
  have hn₁ := (div_le_iff₀ hη).mp ((le_max_left ..).trans hsize)
  have hn₂ := (div_le_iff₀ (sq_pos_of_pos hη)).mp ((le_max_right ..).trans hsize)
  let R (p q : ℝ²) := ray q p ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
    q ∉ ray O X ∧ q ∉ ray O Y ∧ q ∉ ray X Y
  have rows (p) (hp : p ∈ W) : η * V.card / 2 ≤ ((V.bipartiteAbove R p).card : ℝ) := by
    obtain ⟨A, ha, hA⟩ := hdeg p hp
    let S := V.filter fun q => ray q p ∈ linesWithPointsFor 4 (V : Set ℝ²)
    have hs : (A.card : ℝ) ≤ S.card := by exact_mod_cast neighbors (hWV hp) hA
    have ht := trim (T := S) (filter_subset ..) hc O X O Y X Y
    have ht' : S.card ≤ (V.bipartiteAbove R p).card + 12 := by
      simpa only [S, filter_filter, bipartiteAbove, R] using ht
    have htR : (S.card : ℝ) ≤ (V.bipartiteAbove R p).card + 12 := by exact_mod_cast ht'
    linarith
  obtain ⟨q, hq, hmax⟩ := exists_max_image V (fun q => (W.bipartiteBelow R q).card) ⟨_, hO⟩
  let B := W.bipartiteBelow R q
  have havg := card_nsmul_le_card_nsmul (R := ℝ) R rows
    (show ∀ r ∈ V, ((W.bipartiteBelow R r).card : ℝ) ≤ B.card from
      fun r hr => by exact_mod_cast hmax r hr)
  simp only [nsmul_eq_mul] at havg
  have hb : η ^ 2 * V.card / 2 ≤ (B.card : ℝ) := by
    apply le_of_mul_le_mul_left (a := (V.card : ℝ)) _ hn
    calc
      _ = (η * V.card) * (η * V.card / 2) := by ring
      _ ≤ (W.card : ℝ) * (η * V.card / 2) := mul_le_mul_of_nonneg_right hW (by positivity)
      _ ≤ _ := havg
  have hbpos : 0 < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hb
  obtain ⟨p₀, hp₀⟩ := card_pos.mp (show 0 < B.card by exact_mod_cast hbpos)
  obtain ⟨_, _, hOX, hOY, hXY⟩ := (mem_bipartiteBelow R).mp hp₀
  refine ⟨q, hq, fun h => hOY ((mem_line_origin_e2 q).2 h),
    fun h => hOX ((mem_line_origin_e1 q).2 h), fun h => hXY ((mem_line_e1_e2 q).2 h), ?_⟩
  let T := B.filter fun p => p ∉ ray O q ∧ p ∉ ray X q ∧ p ∉ ray Y q
  have hBW : B ⊆ W := filter_subset ..
  have hTB : T ⊆ B := filter_subset ..
  have hTV := hTB.trans (hBW.trans hWV)
  have htrim : B.card ≤ T.card + 12 := trim (hBW.trans hWV) hc O q X q Y q
  obtain ⟨D₁, s₁, i₁, c₁⟩ := thin hc hTV O
  obtain ⟨D₂, s₂, i₂, c₂⟩ := thin hc (s₁.trans hTV) X
  obtain ⟨D₃, s₃, i₃, c₃⟩ := thin hc (s₂.trans (s₁.trans hTV)) Y
  obtain ⟨D₄, s₄, i₄, c₄⟩ := thin hc (s₃.trans (s₂.trans (s₁.trans hTV))) q
  have s₄₁ := (s₄.trans s₃).trans s₂
  have s₄T := s₄₁.trans s₁
  refine ⟨D₄, s₄T.trans (hTB.trans hBW), ?_, ?_, i₁.mono s₄₁,
    i₂.mono (s₄.trans s₃), i₃.mono s₄, i₄⟩
  · have hbound : B.card ≤ 256 * D₄.card + 12 := by omega
    have hbound' : (B.card : ℝ) ≤ 256 * D₄.card + 12 := by exact_mod_cast hbound
    linarith
  · intro p hp
    obtain ⟨hpB, ho, hx, hy⟩ := mem_filter.mp (s₄T hp)
    exact ⟨ho, hx, hy, ((mem_bipartiteBelow R).mp hpB).2.1⟩

end OMA.QuadrangleExtraction

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3.H1 :=
  OMA.QuadrangleExtraction.extract
