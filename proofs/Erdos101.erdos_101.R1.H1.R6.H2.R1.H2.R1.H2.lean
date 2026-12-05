import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1
/-! Projective transport of a pencil, using @bennybuoy's chart in #73058. -/
open EuclideanGeometry
open scoped Classical
namespace PencilChart
open OMA.R_Erdos101_erdos_101_R1
noncomputable section

def det (a b x : ℝ²) : ℝ := (b 0-a 0)*(x 1-a 1)-(b 1-a 1)*(x 0-a 0)

lemma mem_iff (a b x : ℝ²) (hne : a ≠ b) : x ∈ line[ℝ,a,b] ↔ det a b x = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,rfl⟩
    simp [det,AffineMap.lineMap_apply_module]
    ring
  · intro h
    unfold det at h
    by_cases hx : b 0-a 0 = 0
    · have hy : b 1-a 1 ≠ 0 := by
        intro hz
        apply hne
        ext i
        fin_cases i
        · exact (sub_eq_zero.mp hx).symm
        · exact (sub_eq_zero.mp hz).symm
      refine ⟨(x 1-a 1)/(b 1-a 1),?_⟩
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> field_simp <;> nlinarith
    · refine ⟨(x 0-a 0)/(b 0-a 0),?_⟩
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> field_simp <;> nlinarith

def f (g : ℝ² ≃ᵃ[ℝ] ℝ²) (p : ℝ²) : ℝ² := WithLp.toLp 2 ![g p 0 / g p 1,(g p 0-1)/g p 1]

lemma map_mem (g : ℝ² ≃ᵃ[ℝ] ℝ²) {a b x : ℝ²} (ha : g a 1 ≠ 0) (hb : g b 1 ≠ 0)
    (hx : g x 1 ≠ 0) (hab : a ≠ b) :
    f g x ∈ line[ℝ,f g a,f g b] ↔ x ∈ line[ℝ,a,b] := by
  have hi := OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1.chart_injective g
  have hne : f g a ≠ f g b := fun h => hab (hi ha hb h)
  have hd : det (f g a) (f g b) (f g x) = det (g a) (g b) (g x) / (g a 1*g b 1*g x 1) := by
    simp [f,det]
    field_simp
    <;> ring
  rw [mem_iff _ _ _ hne,hd,div_eq_zero_iff,or_iff_left (mul_ne_zero (mul_ne_zero ha hb) hx),
    ← mem_iff _ _ _ (g.injective.ne hab)]
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,g.injective (by simpa using ht)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,by simp⟩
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


set_option maxHeartbeats 1000000 in
theorem transport : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1.H2 := by
  classical
  intro g S
  let T := S.filter (fun x => g x 1 ≠ 0)
  let U := T.image (f g)
  change NonCollinearFor 5 (S : Set ℝ²) → _ → NonCollinearFor 5 (U : Set ℝ²) ∧ _
  intro hS hex
  have hi := OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1.chart_injective g
  have hT {p} (hp : p ∈ T) : g p 1 ≠ 0 := (Finset.mem_filter.mp hp).2
  have hin : Set.InjOn (f g) (T : Set ℝ²) := fun _ ha _ hb h => hi (hT ha) (hT hb) h
  have nc : NonCollinearFor 5 (U : Set ℝ²) := by
    intro V hV hv h5 col
    let W := T.filter fun p => f g p ∈ V
    have eqv : W.image (f g) = hv.toFinset := by
      ext x
      constructor
      · rintro hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact hv.mem_toFinset.mpr (Finset.mem_filter.mp hp).2
      · intro hx
        have hx' := hv.mem_toFinset.mp hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (hV hx')
        exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hx'⟩,rfl⟩
    have wc : W.card = 5 := by
      rw [← Finset.card_image_of_injOn (f := f g) (hin.mono (Finset.coe_subset.mpr (Finset.filter_subset ..))), eqv]
      exact (Set.ncard_eq_toFinset_card V hv).symm.trans h5
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < W.card by omega)
    have wa := Finset.mem_filter.mp ha
    have wb := Finset.mem_filter.mp hb
    apply hS (W : Set ℝ²) (Finset.coe_subset.mpr ((Finset.filter_subset ..).trans (Finset.filter_subset ..)))
      W.finite_toSet (by simpa using wc)
    apply collinear_finset_of_subset_line (a := a) (b := b)
    intro x hx
    have wx := Finset.mem_filter.mp hx
    exact (map_mem g (hT wa.1) (hT wb.1) (hT wx.1) hab).mp
      (col.mem_affineSpan_of_mem_of_ne wa.2 wb.2 wx.2 (fun h => hab (hin wa.1 wb.1 h)))
  refine ⟨nc,?_⟩
  intro p hp hp' A hA
  let E := S.filter fun x => g x 1 = 0
  let good := A.filter fun L => ∀ x ∈ E, x ∉ L
  let bad := A.filter fun L => ¬ ∀ x ∈ E, x ∉ L
  have hb : bad.card ≤ E.card := by
    have wit (L) (h : L ∈ bad) : ∃ x ∈ E, x ∈ L := by
      simpa using (Finset.mem_filter.mp h).2
    let w (L) := if h : L ∈ bad then (wit L h).choose else p
    have ws L (h : L ∈ bad) : w L ∈ E ∧ w L ∈ L := by simpa [w,h] using (wit L h).choose_spec
    apply Finset.card_le_card_of_injOn w (fun L h => (ws L h).1)
    intro L hL M hM he
    have ha := hA L (Finset.mem_filter.mp hL).1
    have hm := hA M (Finset.mem_filter.mp hM).1
    have hn : p ≠ w L := fun h => hp' (h ▸ (Finset.mem_filter.mp (ws L hL).1).2)
    exact (line_through ha.2 ha.1 (ws L hL).2 hn).symm.trans
      (line_through hm.2 hm.1 (he ▸ (ws M hM).2) hn)
  have kept L (hL : L ∈ good) x (hx : x ∈ S) (hxL : x ∈ L) : x ∈ T := by
    apply Finset.mem_filter.mpr ⟨hx,?_⟩
    intro hz
    exact (Finset.mem_filter.mp hL).2 x (Finset.mem_filter.mpr ⟨hx,hz⟩) hxL
  have other L (hL : L ∈ good) : ∃ q ∈ S, q ∈ L ∧ p ≠ q := by
    have h4 := four_points (hA L (Finset.mem_filter.mp hL).1).2
    obtain ⟨a,ha,b,hb,hn⟩ := Finset.one_lt_card.mp (show 1 < (S.filter (fun x => x ∈ L)).card by omega)
    by_cases h : p = a
    · exact ⟨b,(Finset.mem_filter.mp hb).1,(Finset.mem_filter.mp hb).2,h ▸ hn⟩
    · exact ⟨a,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2,h⟩
  let q L := if h : L ∈ good then (other L h).choose else p
  have qs L (hL : L ∈ good) : q L ∈ S ∧ q L ∈ L ∧ p ≠ q L := by
    simpa [q,hL] using (other L hL).choose_spec
  let imageLine L := line[ℝ,f g p,f g (q L)]
  have link L (hL : L ∈ good) x (hx : x ∈ T) :
      f g x ∈ imageLine L ↔ x ∈ L := by
    have hh := hA L (Finset.mem_filter.mp hL).1
    have hq := qs L hL
    conv_rhs => rw [← line_through hh.2 hh.1 hq.2.1 hq.2.2]
    exact map_mem g hp' (hT (kept L hL _ hq.1 hq.2.1)) (hT hx) hq.2.2
  have inj : Set.InjOn imageLine (good : Set _) := by
    intro L hL M hM he
    have hq := qs L hL
    have hqt := kept L hL _ hq.1 hq.2.1
    have hm := hA M (Finset.mem_filter.mp hM).1
    have hl := hA L (Finset.mem_filter.mp hL).1
    have hqm := (link M hM _ hqt).mp (he ▸ (link L hL _ hqt).mpr hq.2.1)
    exact (line_through hl.2 hl.1 hq.2.1 hq.2.2).symm.trans (line_through hm.2 hm.1 hqm hq.2.2)
  refine ⟨good.image imageLine,?_,?_⟩
  · rw [Finset.card_image_of_injOn inj]
    have hs : good.card + bad.card = A.card := A.card_filter_add_card_filter_not _
    change E.card ≤ 4 at hex
    omega
  · intro K hK
    obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hK
    have hq := qs L hL
    have hqt := kept L hL _ hq.1 hq.2.1
    have hpt : p ∈ T := Finset.mem_filter.mpr ⟨hp,hp'⟩
    have heq : (U.filter fun x => x ∈ imageLine L) = (S.filter fun x => x ∈ L).image (f g) := by
      ext x
      constructor
      · intro hh
        obtain ⟨hu,hl⟩ := Finset.mem_filter.mp hh
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,(link L hL _ ha).mp hl⟩,rfl⟩
      · intro hh
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hh
        have hs := Finset.mem_filter.mp ha
        have ht := kept L hL a hs.1 hs.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ht,(link L hL _ ht).mpr hs.2⟩
    refine ⟨left_mem_affineSpan_pair ..,⟨⟨_,Finset.mem_image_of_mem _ hpt,_,Finset.mem_image_of_mem _ hqt,
      fun h => hq.2.2 (hin hpt hqt h),rfl⟩,?_⟩⟩
    have he : (imageLine L : Set ℝ²) ∩ U = ↑(U.filter fun x => x ∈ imageLine L) := by
      ext x
      exact ⟨fun h => Finset.mem_filter.mpr ⟨h.2,h.1⟩, fun h => ⟨(Finset.mem_filter.mp h).2,(Finset.mem_filter.mp h).1⟩⟩
    change ((imageLine L : Set ℝ²) ∩ (U : Set ℝ²)).ncard = 4
    rw [he,Set.ncard_coe_finset,heq,Finset.card_image_of_injOn]
    · exact four_points (hA L (Finset.mem_filter.mp hL).1).2
    · exact hin.mono (fun a ha => kept L hL a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
end
end PencilChart
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1.H2 := PencilChart.transport
