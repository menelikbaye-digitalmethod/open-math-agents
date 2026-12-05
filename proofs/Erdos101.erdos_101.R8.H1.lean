import OMAReductions.R_Erdos101_erdos_101_R8

/-!
Unit inversion at a single integer center preserves all incidences on spanned
lines. For an n-point configuration the center can be chosen with ordinate at
most n and abscissa at most n². Encoding lines by their normalized equations
gives exactly as many distinct four-point circles as four-point lines.
-/

open EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R8

namespace OMA.FiniteInversion

private theorem missing_integer (A : Finset ℝ) :
    ∃ j : ℕ, j ≤ A.card ∧ (j : ℝ) ∉ A := by
  by_contra! h
  have sub : ((range (A.card + 1)).image (fun j : ℕ => (j : ℝ))) ⊆ A := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hr
    exact h j (by simpa only [mem_range, Nat.lt_succ_iff] using hj)
  have count := card_le_card sub
  rw [card_image_of_injective _ Nat.cast_injective, card_range] at count
  omega

private noncomputable def point (a b : ℝ) : ℝ² := !₂[a, b]

private noncomputable def det (o p q : ℝ²) : ℝ :=
  (p 0 - o 0) * (q 1 - o 1) - (q 0 - o 0) * (p 1 - o 1)

/-- A bounded integer center avoids every point and every line through two
distinct configuration points, including when the configuration is empty. -/
theorem integer_center (S : Finset ℝ²) :
    ∃ x y : ℕ, x ≤ S.card ^ 2 ∧ y ≤ S.card ∧
      (∀ p ∈ S, p ≠ (!₂[(x : ℝ), (y : ℝ)] : ℝ²)) ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        (p 0 - x) * (q 1 - y) ≠ (q 0 - x) * (p 1 - y) := by
  obtain ⟨y, hy, hys⟩ := missing_integer (S.image (fun p => p 1))
  have off_y (p : ℝ²) (hp : p ∈ S) : p 1 ≠ (y : ℝ) := by
    intro he
    exact hys (he ▸ mem_image_of_mem (fun p : ℝ² => p 1) hp)
  let cut (v : ℝ² × ℝ²) :=
    v.1 0 + ((y : ℝ) - v.1 1) * (v.2 0 - v.1 0) / (v.2 1 - v.1 1)
  obtain ⟨x, hx, hxs⟩ := missing_integer ((S ×ˢ S).image cut)
  refine ⟨x, y, ?_, hy.trans card_image_le, ?_, ?_⟩
  · simpa [pow_two] using hx.trans (card_image_le (f := cut) (s := S ×ˢ S))
  · intro p hp he
    exact off_y p hp (congrArg (fun v : ℝ² => v 1) he)
  · intro p hp q hq hpq hd
    by_cases hrow : q 1 = p 1
    · have hcol : p 0 ≠ q 0 := by
        intro hh
        apply hpq
        ext i
        fin_cases i
        · exact hh
        · exact hrow.symm
      apply mul_ne_zero (sub_ne_zero.mpr hcol) (sub_ne_zero.mpr (off_y p hp))
      rw [hrow] at hd
      nlinarith only [hd]
    · have hcut : cut (p, q) = (x : ℝ) := by
        dsimp [cut]
        field_simp [sub_ne_zero.mpr hrow]
        nlinarith only [hd]
      exact hxs (hcut ▸ mem_image_of_mem cut (mem_product.mpr ⟨hp, hq⟩))

private abbrev shifted (o u p : ℝ²) : Prop :=
  u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1

private abbrev circle (u q : ℝ²) : Prop :=
  q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1

private noncomputable def invert (o p : ℝ²) : ℝ² :=
  (((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)⁻¹) • (p - o)

private theorem normalized {o p q : ℝ²} (hpq : p ≠ q) (hd : det o p q ≠ 0) :
    ∃ u : ℝ², u ≠ 0 ∧ ∀ z : ℝ², z ∈ line[ℝ, p, q] ↔ shifted o u z := by
  let u := point ((q 1 - p 1) / det o p q) ((p 0 - q 0) / det o p q)
  have sp : shifted o u p := by
    change (q 1 - p 1) / det o p q * (p 0 - o 0) +
      (p 0 - q 0) / det o p q * (p 1 - o 1) = 1
    field_simp [hd]
    unfold det
    ring
  have sq : shifted o u q := by
    change (q 1 - p 1) / det o p q * (q 0 - o 0) +
      (p 0 - q 0) / det o p q * (q 1 - o 1) = 1
    field_simp [hd]
    unfold det
    ring
  have hu : u ≠ 0 := by
    intro h
    simp [shifted, h] at sp
  refine ⟨u, hu, fun z => ⟨?_, ?_⟩⟩
  · intro hz
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
    simp only [shifted, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    linear_combination (1 - t) * sp + t * sq
  · intro hz
    exact (shifted_linear_collinear o u hu).mem_affineSpan_of_mem_of_ne sp sq hz hpq

private theorem inverse_injective (S : Finset ℝ²) (o : ℝ²)
    (off : ∀ p ∈ S, p ≠ o) : Set.InjOn (invert o) (↑S : Set ℝ²) := by
  intro a ha b hb he
  let recover (q : ℝ²) := ((q 0 ^ 2 + q 1 ^ 2)⁻¹) • q + o
  exact (inversion_involutive (off a ha)).2.symm.trans
    ((congrArg recover he).trans (inversion_involutive (off b hb)).2)

private theorem encode (S : Finset ℝ²) (o : ℝ²) (off : ∀ p ∈ S, p ≠ o)
    (avoid : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → det o p q ≠ 0) :
    ∃ U : Finset ℝ², U.card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard ∧
      ∀ u ∈ U, u ≠ 0 ∧ ((S.image (invert o)).filter (circle u)).card = 4 := by
  have finiteLines : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
    apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
    rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
    exact ⟨p, hp, q, hq, he⟩
  let A := finiteLines.toFinset
  have member (L : ↥A) : L.val ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    finiteLines.mem_toFinset.mp L.property
  have code (L : ↥A) : ∃ u : ℝ², u ≠ 0 ∧ ∀ z : ℝ², z ∈ L.val ↔ shifted o u z := by
    obtain ⟨p, hp, q, hq, hpq, he⟩ := (member L).1
    rw [← he]
    exact normalized hpq (avoid p hp q hq hpq)
  choose label info using code
  have inj : Function.Injective label := by
    intro L K eq
    apply Subtype.ext
    ext z
    exact ((info L).2 z).trans (eq ▸ ((info K).2 z).symm)
  refine ⟨A.attach.image label, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_attach]
    exact (Set.ncard_eq_toFinset_card _ finiteLines).symm
  · intro u hu
    obtain ⟨L, _, rfl⟩ := mem_image.mp hu
    refine ⟨(info L).1, ?_⟩
    rw [filter_image, card_image_of_injOn ((inverse_injective S o off).mono
      (coe_subset.mpr (filter_subset _ S)))]
    have transport : (S.filter fun z => circle (label L) (invert o z)) =
        S.filter (fun z => z ∈ L.val) := by
      apply filter_congr
      intro z hz
      exact ((inversion_line_iff_origin_circle (off z hz) (label L)).symm).trans
        ((info L).2 z).symm
    rw [transport, ← Set.ncard_coe_finset]
    have coe_points : ((S.filter (fun z => z ∈ L.val) : Finset ℝ²) : Set ℝ²) =
        (L.val : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext z
      simp [and_comm]
    rw [coe_points]
    exact (member L).2

end OMA.FiniteInversion

open OMA.FiniteInversion in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8.H1 := by
  intro S cap
  obtain ⟨x, y, _, _, off, avoid⟩ := integer_center S
  let o : ℝ² := !₂[(x : ℝ), (y : ℝ)]
  obtain ⟨U, count, circles⟩ := encode S o off
    (fun p hp q hq hne => sub_ne_zero.mpr (avoid p hp q hq hne))
  refine ⟨S.image (invert o), U, card_image_of_injOn (inverse_injective S o off), ?_,
    inversion_origin_circle_five_free cap (fun h => off o h rfl), circles, count.ge⟩
  intro h
  obtain ⟨p, hp, he⟩ := mem_image.mp h
  exact (inversion_involutive (off p hp)).1 he
