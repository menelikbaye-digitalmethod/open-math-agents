import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R1

/-!
A four-point pencil at a point off the axes loses at most eleven lines under
coordinate inversion. At most eight exceptions account for configuration points on
the axes. The horizontal line, the vertical line and the join to the origin
are the only remaining exceptions. The R1 affine charts give a unique
normalized equation on each surviving line.
-/

open EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R1 (charts four_points line_through)
open OMA.R_Erdos101_erdos_101_R1_H1_R4 (standard_frame_sides_iff)
open OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1 (cremona_line_iff_hyperbola)

namespace OMA.CremonaPencils

abbrev torus (p : ℝ²) : Prop := p 0 ≠ 0 ∧ p 1 ≠ 0
private noncomputable def axisX (t : ℝ) : ℝ² := t • EuclideanSpace.single 0 (1 : ℝ)
private noncomputable def axisY (t : ℝ) : ℝ² := t • EuclideanSpace.single 1 (1 : ℝ)
noncomputable def invert (p : ℝ²) : ℝ² := axisX (p 0)⁻¹ + axisY (p 1)⁻¹
private abbrev straight (ab : ℝ × ℝ) (p : ℝ²) : Prop := ab.1 * p 0 + ab.2 * p 1 = 1
abbrev curve (ab : ℝ × ℝ) (p : ℝ²) : Prop := p 0 * p 1 = ab.1 * p 1 + ab.2 * p 0

private theorem invert_injective : Function.Injective invert := by
  apply Function.LeftInverse.injective (g := invert)
  intro p
  ext i
  fin_cases i <;> simp [invert,axisX,axisY]

private theorem stays_off_axes {p : ℝ²} (hp : torus p) : torus (invert p) := by
  obtain ⟨hx,hy⟩ := hp
  simpa [torus,invert,axisX,axisY] using And.intro hx hy

/-- The inversion bijection preserves the count on a normalized line. -/
private theorem curve_count (S : Finset ℝ²) (ab : ℝ × ℝ) :
    (((S.filter torus).image invert).filter (curve ab)).card =
      ((S.filter torus).filter (straight ab)).card := by
  rw [filter_image,card_image_of_injective _ invert_injective]
  apply congrArg Finset.card
  apply filter_congr
  intro p hp
  obtain ⟨hx,hy⟩ := (mem_filter.mp hp).2
  exact (cremona_line_iff_hyperbola hx hy ab.1 ab.2).symm

/-- The no-five condition caps the intersection with any spanned line. -/
private theorem cap_line (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! many
  obtain ⟨V,sub,five⟩ := exists_subset_card_eq (show 5 ≤ (S.filter (fun p => p ∈ line[ℝ,a,b])).card by omega)
  apply cap (V : Set ℝ²) (coe_subset.mpr (sub.trans (filter_subset ..))) V.finite_toSet (by simpa using five)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (sub hp)).2
  exact ⟨t,ht.symm⟩

private theorem axis_count (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²)) :
    (S.filter (fun p => p 0 = 0 ∨ p 1 = 0)).card ≤ 8 := by
  have xcap : (S.filter (fun p => p 0 = 0)).card ≤ 4 :=
    (card_le_card (monotone_filter_right S (fun p _ hp => (standard_frame_sides_iff p).2.1.mpr hp))).trans
      (cap_line S cap _ _)
  have ycap : (S.filter (fun p => p 1 = 0)).card ≤ 4 :=
    (card_le_card (monotone_filter_right S (fun p _ hp => (standard_frame_sides_iff p).1.mpr hp))).trans
      (cap_line S cap _ _)
  rw [filter_or]
  exact (card_union_le _ _).trans (Nat.add_le_add xcap ycap)

private theorem hyperbola_cap (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (((S.filter torus).image invert).filter (curve (a,b))).card ≤ 4 := by
  rw [curve_count]
  apply le_trans (card_le_card _) (cap_line S cap (axisX a⁻¹) (axisY b⁻¹))
  intro p hp
  obtain ⟨hpT,he⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨(mem_filter.mp hpT).1,?_⟩
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨b * p 1,?_⟩
  change a * p 0 + b * p 1 = 1 at he
  ext i
  fin_cases i
  · simp [axisX,axisY,AffineMap.lineMap_apply_module]
    field_simp [ha]
    linarith
  · simp [axisX,axisY,AffineMap.lineMap_apply_module]
    field_simp [hb]

/-- A nonexceptional pencil line has two nonzero normalized coefficients. -/
private theorem normalized {S : Finset ℝ²} {p : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hp : p ∈ L)
    (hO : (0 : ℝ²) ∉ L) (hX : axisX (p 0) ∉ L) (hY : axisY (p 1) ∉ L) :
    ∃ ab : ℝ × ℝ, ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ ∀ z : ℝ², z ∈ L ↔ straight ab z := by
  obtain ⟨b,level⟩ | ⟨m,b,graph⟩ := charts hL
  · exact (hY ((level _).mpr (by simpa [axisY] using (level p).mp hp))).elim
  · have hb : b ≠ 0 := by
      rintro rfl
      exact hO ((graph _).mpr (by simp))
    have hm : m ≠ 0 := by
      rintro rfl
      exact hX ((graph _).mpr (by simpa [axisX] using (graph p).mp hp))
    refine ⟨(b⁻¹,-m/b),inv_ne_zero hb,div_ne_zero (neg_ne_zero.mpr hm) hb,?_⟩
    intro z
    rw [graph]
    change z 0 = m * z 1 + b ↔ b⁻¹ * z 0 + (-m/b) * z 1 = 1
    rw [show b⁻¹ * z 0 + (-m/b) * z 1 = (z 0 - m * z 1)/b by ring, div_eq_iff hb]
    constructor <;> intro he <;> linarith

/-- Each configuration point on an axis costs at most one line through p.
There are at most three additional exceptions for any finite configuration. -/
theorem pencil_loss {S : Finset ℝ²} {p : ℝ²} (off : torus p)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (rich : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ H : Finset (ℝ × ℝ), A.card ≤ H.card + (S.filter (fun z => z 0 = 0 ∨ z 1 = 0)).card + 3 ∧
      ∀ ab ∈ H, ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ curve ab (invert p) ∧
        4 ≤ (((S.filter torus).image invert).filter (curve ab)).card := by
  classical
  let axes := S.filter (fun z => z 0 = 0 ∨ z 1 = 0)
  let extra : Finset ℝ² := {0,axisX (p 0),axisY (p 1)}
  let D := axes ∪ extra
  have count : D.card ≤ axes.card + 3 := (card_union_le _ _).trans (Nat.add_le_add_left card_le_three _)
  have on_axes (z : ℝ²) (hz : z ∈ D) : z 0 = 0 ∨ z 1 = 0 := by
    rcases mem_union.mp hz with h | h
    · exact (mem_filter.mp h).2
    · simp only [extra,mem_insert,mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> simp [axisX,axisY]
  have distinct (z : ℝ²) (hz : z ∈ D) : p ≠ z := by
    rintro rfl
    exact (on_axes _ hz).elim off.1 off.2
  let bad := D.image (fun z => line[ℝ,p,z])
  let G := A \ bad
  have avoid (L : G) (z : ℝ²) (hz : z ∈ D) : z ∉ L.val := by
    intro h
    obtain ⟨hA,hbad⟩ := mem_sdiff.mp L.property
    exact hbad (mem_image.mpr ⟨z,hz,line_through (rich _ hA).2 (rich _ hA).1 h (distinct z hz)⟩)
  have code (L : G) : ∃ ab : ℝ × ℝ, ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧
      ∀ z : ℝ², z ∈ L.val ↔ straight ab z := by
    obtain ⟨hpL,hL⟩ := rich L.val (mem_sdiff.mp L.property).1
    exact normalized hL hpL (avoid L 0 (by simp [D,extra]))
      (avoid L _ (by simp [D,extra])) (avoid L _ (by simp [D,extra]))
  choose label hlabel using code
  have inj : Function.Injective label := by
    intro L M eq
    apply Subtype.ext
    ext z
    exact (hlabel L).2.2 z |>.trans (eq ▸ ((hlabel M).2.2 z).symm)
  let H := G.attach.image label
  have hcount : H.card = G.card := by simp [H,card_image_of_injective _ inj]
  refine ⟨H,?_,?_⟩
  · have hbad : bad.card ≤ axes.card + 3 := card_image_le.trans count
    have hsplit : A.card ≤ G.card + bad.card := card_le_card_sdiff_add_card
    change A.card ≤ H.card + axes.card + 3
    omega
  · intro ab hab
    obtain ⟨L,_,rfl⟩ := mem_image.mp hab
    obtain ⟨h₁,h₂,chart⟩ := hlabel L
    obtain ⟨hpL,hL⟩ := rich L.val (mem_sdiff.mp L.property).1
    refine ⟨h₁,h₂,(cremona_line_iff_hyperbola off.1 off.2 _ _).mp ((chart p).mp hpL),?_⟩
    rw [curve_count,← four_points hL]
    apply card_le_card
    intro z hz
    obtain ⟨hS,hzL⟩ := mem_filter.mp hz
    have htor : torus z := by
      constructor <;> intro eq
      · exact avoid L z (mem_union_left _ (mem_filter.mpr ⟨hS,Or.inl eq⟩)) hzL
      · exact avoid L z (mem_union_left _ (mem_filter.mpr ⟨hS,Or.inr eq⟩)) hzL
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hS,htor⟩,(chart z).mp hzL⟩

end OMA.CremonaPencils

open OMA.CremonaPencils in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1.H1 := by
  classical
  intro η hη
  obtain ⟨N,hN⟩ := exists_nat_ge (22/η)
  refine ⟨η/2,half_pos hη,N,?_⟩
  intro S W hn sub cap density off pencils
  let T := (S.filter torus).image invert
  let U := W.image invert
  change U ⊆ T ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have Woff : W ⊆ S.filter torus := fun p hp =>
    mem_filter.mpr ⟨sub hp,(off p hp).1,(off p hp).2.1⟩
  have hUT : U ⊆ T := image_subset_image Woff
  have hU : U.card = W.card := card_image_of_injective _ invert_injective
  have hT : T.card ≤ S.card := card_image_le.trans (card_filter_le ..)
  have hTU : W.card ≤ T.card := hU ▸ card_le_card hUT
  have hreal : (T.card : ℝ) ≤ S.card := by exact_mod_cast hT
  have hsubreal : (W.card : ℝ) ≤ T.card := by exact_mod_cast hTU
  refine ⟨hUT,?_,?_,?_,?_,?_⟩
  · change η/2 * (S.card : ℝ) ≤ T.card
    linarith [mul_nonneg hη.le (show 0 ≤ (S.card : ℝ) by positivity)]
  · change η/2 * (T.card : ℝ) ≤ U.card
    rw [hU]
    linarith [mul_le_mul_of_nonneg_left hreal hη.le,
      mul_nonneg hη.le (show 0 ≤ (T.card : ℝ) by positivity)]
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (show q ∈ T from hq)
    exact stays_off_axes (mem_filter.mp hp).2
  · exact hyperbola_cap S cap
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (show q ∈ U from hq)
    obtain ⟨A,many,rich⟩ := pencils p hp
    obtain ⟨H,loss,curves⟩ := pencil_loss
      (p := p) ⟨(off p hp).1,(off p hp).2.1⟩ A rich
    refine ⟨H,?_,curves⟩
    have hlarge : 22 ≤ η * (S.card : ℝ) := by
      have hsize : 22/η ≤ (S.card : ℝ) := hN.trans (by exact_mod_cast hn)
      simpa [mul_comm] using (div_le_iff₀ hη).mp hsize
    have loss11 : A.card ≤ H.card + 11 := by have := axis_count S cap; omega
    have hlose : (A.card : ℝ) ≤ (H.card : ℝ) + 11 := by exact_mod_cast loss11
    change η/2 * (T.card : ℝ) ≤ H.card
    linarith [mul_le_mul_of_nonneg_left hreal hη.le]
