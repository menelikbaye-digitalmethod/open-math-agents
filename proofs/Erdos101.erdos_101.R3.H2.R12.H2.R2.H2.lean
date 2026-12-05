import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R2

/-! The two-centre chart follows @bennybuoy (#73058, #67278) and the marked
construction of #76474. The affine frame is adapted from @Dolcruz (R4.H2.R2).
The finite pencil transport is adapted from our #73058.H2 proof. -/
open EuclideanGeometry
open scoped Classical Finset
namespace MarkedPencil
noncomputable section
lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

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

lemma chart_injective (g : ℝ² ≃ᵃ[ℝ] ℝ²) :
    Set.InjOn (fun p : ℝ² =>
      (WithLp.toLp 2 ![g p 0 / g p 1, (g p 0 - 1) / g p 1] : ℝ²))
      {p | g p 1 ≠ 0} := by
  intro p hp q hq he
  change g p 1 ≠ 0 at hp
  change g q 1 ≠ 0 at hq
  have hx := congrArg (fun v : ℝ² => v 0) he
  have hy := congrArg (fun v : ℝ² => v 1) he
  change g p 0 / g p 1 = g q 0 / g q 1 at hx
  change (g p 0 - 1) / g p 1 = (g q 0 - 1) / g q 1 at hy
  rw [div_eq_div_iff hp hq] at hx hy
  have hd : g p 1 = g q 1 := by linarith only [hx, hy]
  apply g.injective
  ext i
  fin_cases i
  · rw [hd] at hx
    exact mul_right_cancel₀ hq hx
  · exact hd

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
  have hi := chart_injective g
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
theorem transport : ∀ (g : ℝ² ≃ᵃ[ℝ] ℝ²) (S : Finset ℝ²),
    let f : ℝ² → ℝ² := fun p =>
      WithLp.toLp 2 ![g p 0 / g p 1, (g p 0 - 1) / g p 1]
    let U := (S.filter (fun p => g p 1 ≠ 0)).image f
    NonCollinearFor 5 (S : Set ℝ²) → (S.filter (fun p => g p 1 = 0)).card ≤ 4 →
    NonCollinearFor 5 (U : Set ℝ²) ∧
      ∀ p ∈ S, g p 1 ≠ 0 → ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ∃ D : Finset (AffineSubspace ℝ ℝ²), A.card ≤ D.card + 4 ∧
          ∀ L ∈ D, f p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
  classical
  intro g S
  let T := S.filter (fun x => g x 1 ≠ 0)
  let U := T.image (f g)
  change NonCollinearFor 5 (S : Set ℝ²) → _ → NonCollinearFor 5 (U : Set ℝ²) ∧ _
  intro hS hex
  have hi := chart_injective g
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
lemma coords_eq {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma exists_frame_affineEquiv {q1 q2 q3 : ℝ²}
    (hnc : det q1 q2 q3 ≠ 0) :
    ∃ e : ℝ² ≃ᵃ[ℝ] ℝ²,
      e q1 = (0 : ℝ²) ∧
      e q2 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∧
      e q3 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  let u : ℝ² := q2 - q1
  let v : ℝ² := q3 - q1
  let D : ℝ := u 0 * v 1 - u 1 * v 0
  have hD : D ≠ 0 := by simpa [D,u,v,det] using hnc
  let L : ℝ² ≃ₗ[ℝ] ℝ² :=
    { toFun := fun p =>
        WithLp.toLp 2 ![(v 1 * p 0 - v 0 * p 1) / D, (-u 1 * p 0 + u 0 * p 1) / D]
      invFun := fun p => p 0 • u + p 1 • v
      map_add' := fun x y => by
        apply coords_eq <;> simp [PiLp.add_apply] <;> ring
      map_smul' := fun r x => by
        apply coords_eq <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring
      left_inv := fun x => by
        apply coords_eq
        · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have : D = u 0 * v 1 - u 1 * v 0 := rfl
          field_simp [hD]
          rw [this]
          ring
        · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have : D = u 0 * v 1 - u 1 * v 0 := rfl
          field_simp [hD]
          rw [this]
          ring
      right_inv := fun x => by
        apply coords_eq
        · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have : D = u 0 * v 1 - u 1 * v 0 := rfl
          field_simp [hD]
          rw [this]
          ring
        · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have : D = u 0 * v 1 - u 1 * v 0 := rfl
          field_simp [hD]
          rw [this]
          ring }
  let e : ℝ² ≃ᵃ[ℝ] ℝ² := (AffineEquiv.constVAdd ℝ ℝ² (-q1)).trans L.toAffineEquiv
  refine ⟨e, ?_, ?_, ?_⟩
  · have hsub : (-q1) +ᵥ q1 = (0 : ℝ²) := by simp [vadd_eq_add]
    change L ((-q1) +ᵥ q1) = 0
    rw [hsub, map_zero]
  · have hsub : (-q1) +ᵥ q2 = u := by
      simp [u, vadd_eq_add, sub_eq_add_neg, add_comm]
    change L ((-q1) +ᵥ q2) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    rw [hsub]
    apply coords_eq
    · simp [L]
      have : D = u 0 * v 1 - u 1 * v 0 := rfl
      field_simp [hD]
      rw [this]
      ring
    · simp [L]
      exact Or.inl (by ring)
  · have hsub : (-q1) +ᵥ q3 = v := by
      simp [v, vadd_eq_add, sub_eq_add_neg, add_comm]
    change L ((-q1) +ᵥ q3) = EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    rw [hsub]
    apply coords_eq
    · simp [L]
      exact Or.inl (by ring)
    · simp [L]
      have : D = u 0 * v 1 - u 1 * v 0 := rfl
      field_simp [hD]
      rw [this]
      ring


lemma equiv_line (g : ℝ² ≃ᵃ[ℝ] ℝ²) (a b x : ℝ²) :
    g x ∈ line[ℝ,g a,g b] ↔ x ∈ line[ℝ,a,b] := by
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,g.injective (by simpa using ht)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,by simp⟩

set_option maxHeartbeats 1800000 in
theorem result : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2.H2 := by
  classical
  intro T B X D A u v hcap hBT hXT hrec hA hD hu hv huv hB hX hiu hiv
  by_cases hem : X = ∅
  · subst X
    refine ⟨T,B,∅,∅,le_rfl,by omega,rfl,rfl,hcap,hBT,by simp,hrec,?_,?_,?_,?_⟩ <;> simp
  obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr hem
  obtain ⟨g,gu,gv,_⟩ := exists_frame_affineEquiv
    (fun h => (hX z hz).1 ((mem_iff u v z huv).mpr h))
  have zero_iff (x : ℝ²) : g x 1 = 0 ↔ x ∈ line[ℝ,u,v] := by
    rw [← equiv_line g,mem_iff _ _ _ (g.injective.ne huv),gu,gv]
    simp [det,EuclideanSpace.single_apply]
  let K := T.filter fun x => g x 1 ≠ 0
  let S := K.image (f g)
  have den {x} (h : x ∈ K) : g x 1 ≠ 0 := (Finset.mem_filter.mp h).2
  have Bsub : B ⊆ K := fun x hx => Finset.mem_filter.mpr
    ⟨hBT hx,fun h => hB x hx ((zero_iff x).mp h)⟩
  have Xsub : X ⊆ K := fun x hx => Finset.mem_filter.mpr
    ⟨hXT hx,fun h => (hX x hx).1 ((zero_iff x).mp h)⟩
  have hij : Set.InjOn (f g) (K : Set ℝ²) := fun _ ha _ hb h =>
    chart_injective g (den ha) (den hb) h
  have hex : (T.filter fun x => g x 1 = 0).card ≤ 4 := by
    simpa only [zero_iff] using line_card_le_four hcap u v
  obtain ⟨nc,rich⟩ := transport g T hcap hex
  let F := (four_lines_finite S).toFinset
  let c (i : Fin 2) := if i = 0 then u else v
  have cmem (i : Fin 2) : c i ∈ T := by fin_cases i <;> simp [c,hu,hv]
  have cz (i : Fin 2) : g (c i) 1 = 0 := by
    fin_cases i <;> simp [c,gu,gv,EuclideanSpace.single_apply]
  have sep {p : ℝ²} (hp : p ∈ K) (i : Fin 2) : c i ≠ p :=
    fun h => den hp (h ▸ cz i)
  have fiber {x p : ℝ²} (hx : x ∈ K) (hp : p ∈ K) (i : Fin 2) :
      f g x i = f g p i ↔ x ∈ line[ℝ,c i,p] := by
    rw [← equiv_line g,mem_iff _ _ _ (g.injective.ne (sep hp i))]
    fin_cases i <;> simp [c,f,gu,gv,det,EuclideanSpace.single_apply,
      div_eq_div_iff (den hx) (den hp)] <;> constructor <;> intro h <;> linarith
  have full {p} (hp : p ∈ X) (i : Fin 2) : line[ℝ,c i,p] ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
    apply hA
    fin_cases i
    · exact (hX p hp).2.1
    · exact (hX p hp).2.2
  have hsc : S.card = K.card := Finset.card_image_of_injOn hij
  have htotal := T.card_filter_add_card_filter_not (fun x => g x 1 = 0)
  refine ⟨S,B.image (f g),X.image (f g),F,hsc.le.trans (Finset.card_le_card (Finset.filter_subset ..)),
    by dsimp [K] at hsc; omega,Finset.card_image_of_injOn (hij.mono Bsub),
    Finset.card_image_of_injOn (hij.mono Xsub),nc,Finset.image_subset_image Bsub,
    Finset.image_subset_image Xsub,?_,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    rcases hrec p (Finset.mem_filter.mp hp).1 with h | ⟨a,ha,b,hb,e,he,k,hk,hab,hek,hl,hp1,hp2⟩
    · exact Or.inl (Finset.mem_image_of_mem _ h)
    have ma := map_mem g (den (Bsub ha)) (den (Bsub hb)) (den hp) hab
    have me := map_mem g (den (Bsub he)) (den (Bsub hk)) (den hp) hek
    refine Or.inr ⟨_,Finset.mem_image_of_mem _ ha,_,Finset.mem_image_of_mem _ hb,
      _,Finset.mem_image_of_mem _ he,_,Finset.mem_image_of_mem _ hk,
      fun h => hab (hij (Bsub ha) (Bsub hb) h),fun h => hek (hij (Bsub he) (Bsub hk) h),
      ?_,ma.mpr hp1,me.mpr hp2⟩
    intro h
    apply hl
    apply affineSpan_pair_eq_of_mem_of_mem_of_ne _ _ hab
    · apply (map_mem g (den (Bsub he)) (den (Bsub hk)) (den (Bsub ha)) hek).mp
      rw [← h]
      exact left_mem_affineSpan_pair ..
    · apply (map_mem g (den (Bsub he)) (den (Bsub hk)) (den (Bsub hb)) hek).mp
      rw [← h]
      exact right_mem_affineSpan_pair ..
  · intro i y hy w hw h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
    have hl : line[ℝ,c i,p] = line[ℝ,c i,q] := affineSpan_pair_eq_of_mem_of_mem_of_ne
      (left_mem_affineSpan_pair ..) ((fiber (Xsub hp) (Xsub hq) i).mp h) (sep (Xsub hp) i)
    apply congrArg (f g)
    fin_cases i
    · exact hiu hp hq hl
    · exact hiv hp hq hl
  · intro y hy i
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    let J := T.filter fun x => x ∈ line[ℝ,c i,p]
    have hcJ : c i ∈ J := Finset.mem_filter.mpr ⟨cmem i,left_mem_affineSpan_pair ..⟩
    have good {x} (hx : x ∈ J.erase (c i)) : x ∈ K := by
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hx
      obtain ⟨ht,hl⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨ht,?_⟩
      intro hzero
      have cc : c i ∈ line[ℝ,u,v] := (zero_iff _).mp (cz i)
      have h1 : line[ℝ,c i,x] = line[ℝ,u,v] := affineSpan_pair_eq_of_mem_of_mem_of_ne cc
        ((zero_iff _).mp hzero) (Ne.symm hne)
      have h2 : line[ℝ,c i,x] = line[ℝ,c i,p] := affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ..) hl (Ne.symm hne)
      apply (hX p hp).1
      rw [← h1,h2]
      exact right_mem_affineSpan_pair ..
    have eq : (S.filter fun q => q i = f g p i) = (J.erase (c i)).image (f g) := by
      ext y
      constructor
      · intro hy
        obtain ⟨hs,he⟩ := Finset.mem_filter.mp hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
        exact Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨(sep hx i).symm,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(fiber hx (Xsub hp) i).mp he⟩⟩,rfl⟩
      · intro hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (good hx),
          (fiber (good hx) (Xsub hp) i).mpr (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2⟩
    rw [eq,Finset.card_image_of_injOn (hij.mono (fun _ h => good h)),
      Finset.card_erase_of_mem hcJ]
    have hj : J.card = 4 := four_points (full hp i)
    omega
  · exact fun L hL => (four_lines_finite S).mem_toFinset.mp hL
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨G,hG,hGL⟩ := rich p (hXT hp) (den (Xsub hp)) (A.filter fun L => p ∈ L)
      (fun L h => ⟨(Finset.mem_filter.mp h).2,hA L (Finset.mem_filter.mp h).1⟩)
    have hsub : G ⊆ F.filter fun L => f g p ∈ L := fun L h =>
      Finset.mem_filter.mpr ⟨(four_lines_finite S).mem_toFinset.mpr (hGL L h).2,(hGL L h).1⟩
    exact (hD p hp).trans (hG.trans (Nat.add_le_add_right (Finset.card_le_card hsub) 4))
end
end MarkedPencil
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2.H2 := MarkedPencil.result
