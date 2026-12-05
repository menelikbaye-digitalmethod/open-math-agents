import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1

/-!
# Positive-quadrant reflection normalization and exact log-additive three-web transfer

Reduces `Erdos101.erdos_101.R5.H2.R1.H2` (multiplicative ratio grid `u 0 ∈ A, u 1 ∈ C,
u 1 / u 0 ∈ B`) to a strictly positive first-quadrant log-additive three-web
`Real.log (v 0) ∈ X, Real.log (v 1) ∈ Y, Real.log (v 1) - Real.log (v 0) ∈ Z`.

Unconditionally proved below:
1. Sign-reflection affine equivalence (`reflectEquiv`): for `s0, s1 ∈ {-1, 1}`,
   `(x, y) ↦ (s0 * x, s1 * y)` is an invertible affine equivalence preserving
   `NonCollinearFor 5`, `linesWithPointsFor 4`, cardinalities, and four-point-line degrees.
2. Exact log-additive identity and positivity (`log_sub_eq_log_div`, `pos_quadrant_log_web`):
   after reflecting the dense sign quadrant into `ℝ_{>0} × ℝ_{>0}`, every web point `v ∈ W1`
   satisfies `Real.log (v 0) ∈ X`, `Real.log (v 1) ∈ Y`, and
   `Real.log (v 1) - Real.log (v 0) ∈ Z` with `|X|, |Y|, |Z| ≤ |U1| + 4`.
3. Exact three-web fiber cardinality caps (`vertical_fiber_le_four`,
   `horizontal_fiber_le_four`, `log_diff_fiber_le_four`): every constant-`x`, constant-`y`,
   and constant-`log(y) - log(x)` fiber inside `W1` lies on an affine line (vertical,
   horizontal, or radial through the origin) and therefore contains at most 4 points of `W1`,
   implying `|W1| ≤ 4 * |X|`, `|W1| ≤ 4 * |Y|`, and `|W1| ≤ 4 * |Z|`.

This splits `OMA.R_Erdos101_erdos_101_R5_H2_R1.H2` into:
- `H1`: four-quadrant sign pigeonhole extraction on `{u ∈ W : u 0 ≠ 0 ∧ u 1 ≠ 0}`;
- `H2`: positive-quadrant log-additive three-web sparsity with fiber caps `≤ 4` and linear
  coordinate-set lower bounds `|X|, |Y|, |Z| ≥ (c / 16) |U1|`.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Four-quadrant sign pigeonhole: given `W ⊆ U` with `|W| ≥ c |U|` and `u 0 ≠ 0, u 1 ≠ 0`
for all `u ∈ W`, extract signs `s0, s1 ∈ {-1, 1}` and a subset `W' ⊆ W` of size at least
`(c / 4) |U|` such that `0 < s0 * u 0` and `0 < s1 * u 1` for every `u ∈ W'`. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c →
    ∀ U W : Finset ℝ², W ⊆ U →
      (∀ u ∈ W, u 0 ≠ 0 ∧ u 1 ≠ 0) →
      c * (U.card : ℝ) ≤ W.card →
      ∃ s0 s1 : ℝ, (s0 = 1 ∨ s0 = -1) ∧ (s1 = 1 ∨ s1 = -1) ∧
        ∃ W' : Finset ℝ², W' ⊆ W ∧ (c / 4) * (U.card : ℝ) ≤ W'.card ∧
          ∀ u ∈ W', 0 < s0 * u 0 ∧ 0 < s1 * u 1

/-- Positive-quadrant log-additive three-web sparsity: no sufficiently large five-free set
`U1` contains a strictly positive subset `W1 ⊆ U1` with `|W1| ≥ η |U1|` lying in a
log-additive three-web `Real.log (v 0) ∈ X, Real.log (v 1) ∈ Y,
Real.log (v 1) - Real.log (v 0) ∈ Z` where `|X|, |Y|, |Z| ∈ [η |U1| / 4, |U1| + 4]`, every
vertical, horizontal, and constant-log-difference fiber contains at most 4 points of `W1`,
and every `v ∈ W1` lies on at least `η |U1|` four-point lines of `U1`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ U1 W1 : Finset ℝ², N ≤ U1.card → W1 ⊆ U1 → NonCollinearFor 5 (U1 : Set ℝ²) →
      ∀ X Y Z : Finset ℝ,
        X.card ≤ U1.card + 4 → Y.card ≤ U1.card + 4 → Z.card ≤ U1.card + 4 →
        (η / 4) * (U1.card : ℝ) ≤ X.card →
        (η / 4) * (U1.card : ℝ) ≤ Y.card →
        (η / 4) * (U1.card : ℝ) ≤ Z.card →
        (∀ v ∈ W1, 0 < v 0 ∧ 0 < v 1 ∧
          Real.log (v 0) ∈ X ∧ Real.log (v 1) ∈ Y ∧
          Real.log (v 1) - Real.log (v 0) ∈ Z) →
        (∀ x : ℝ, (W1.filter (fun v => Real.log (v 0) = x)).card ≤ 4) →
        (∀ y : ℝ, (W1.filter (fun v => Real.log (v 1) = y)).card ≤ 4) →
        (∀ z : ℝ, (W1.filter (fun v => Real.log (v 1) - Real.log (v 0) = z)).card ≤ 4) →
        (∀ v ∈ W1, ∃ Lset : Finset (AffineSubspace ℝ ℝ²), η * (U1.card : ℝ) ≤ Lset.card ∧
          ∀ L ∈ Lset, v ∈ L ∧ L ∈ linesWithPointsFor 4 (U1 : Set ℝ²)) →
        (W1.card : ℝ) < η * (U1.card : ℝ)

lemma sq_eq_one_of_sign {s : ℝ} (hs : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- Existence of the sign-reflection affine equivalence `(x, y) ↦ (s0 * x, s1 * y)`. -/
theorem exists_reflectEquiv {s0 s1 : ℝ} (hs0 : s0 = 1 ∨ s0 = -1) (hs1 : s1 = 1 ∨ s1 = -1) :
    ∃ e : ℝ² ≃ᵃ[ℝ] ℝ², ∀ p : ℝ², e p 0 = s0 * p 0 ∧ e p 1 = s1 * p 1 := by
  let L : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun p =>
        (s0 * p 0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        (s1 * p 1) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
      map_add' := fun p q => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun a p => by ext i; fin_cases i <;> simp [mul_left_comm] }
  have hL0 : ∀ p : ℝ², L p 0 = s0 * p 0 := fun p => by simp [L]
  have hL1 : ∀ p : ℝ², L p 1 = s1 * p 1 := fun p => by simp [L]
  let e : ℝ² ≃ᵃ[ℝ] ℝ² :=
    (LinearEquiv.ofLinearMap L L
      (by
        ext p i; fin_cases i
        · simp [hL0, ← mul_assoc, sq_eq_one_of_sign hs0]
        · simp [hL1, ← mul_assoc, sq_eq_one_of_sign hs1])
      (by
        ext p i; fin_cases i
        · simp [hL0, ← mul_assoc, sq_eq_one_of_sign hs0]
        · simp [hL1, ← mul_assoc, sq_eq_one_of_sign hs1])).toAffineEquiv
  exact ⟨e, fun p => ⟨hL0 p, hL1 p⟩⟩

/-- Any affine equivalence preserves `NonCollinearFor 5`. -/
theorem affineEquiv_preserves_nonCollinearFor (e : ℝ² ≃ᵃ[ℝ] ℝ²) {U : Finset ℝ²}
    (hnc : NonCollinearFor 5 (U : Set ℝ²)) :
    NonCollinearFor 5 ((U.image e : Finset ℝ²) : Set ℝ²) := by
  intro B hBsub hBfin hBcard hBcol
  let A : Set ℝ² := e.symm '' B
  have hAsub : A ⊆ (U : Set ℝ²) := by
    rintro x ⟨y, hyB, rfl⟩
    have hyU : y ∈ ((U.image e : Finset ℝ²) : Set ℝ²) := hBsub hyB
    rw [Finset.coe_image] at hyU
    obtain ⟨u, huU, rfl⟩ := hyU
    simpa using huU
  have hAfin : A.Finite := hBfin.image e.symm
  have hAcard : A.ncard = 5 := by
    rw [Set.ncard_image_of_injective B e.symm.injective, hBcard]
  have hAcol : Collinear ℝ A := by
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hBcol ⊢
    obtain ⟨p0, v, hv⟩ := hBcol
    refine ⟨e.symm p0, e.symm.linear v, ?_⟩
    rintro _ ⟨y, hyB, rfl⟩
    obtain ⟨t, rfl⟩ := hv y hyB
    refine ⟨t, ?_⟩
    rw [AffineEquiv.map_vadd, LinearEquiv.map_smul]
  exact hnc A hAsub hAfin hAcard hAcol

/-- Any affine equivalence maps `linesWithPointsFor 4 U` into `linesWithPointsFor 4 (U.image e)`. -/
theorem affineEquiv_maps_four_line (e : ℝ² ≃ᵃ[ℝ] ℝ²) {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    L.map e.toAffineMap ∈ linesWithPointsFor 4 ((U.image e : Finset ℝ²) : Set ℝ²) := by
  rcases hL with ⟨⟨p, hpU, q, hqU, hpq, rfl⟩, hcard⟩
  refine ⟨⟨e p, ?_, e q, ?_, fun h => hpq (e.injective h), ?_⟩, ?_⟩
  · rw [Finset.coe_image]; exact ⟨p, hpU, rfl⟩
  · rw [Finset.coe_image]; exact ⟨q, hqU, rfl⟩
  · rw [AffineSubspace.map_span, Set.image_pair]
    rfl
  · have himg : ((line[ℝ, p, q].map e.toAffineMap : Set ℝ²) ∩
        ((U.image e : Finset ℝ²) : Set ℝ²)) =
        e '' ((line[ℝ, p, q] : Set ℝ²) ∩ (U : Set ℝ²)) := by
      ext y
      constructor
      · rintro ⟨hyL, hyU⟩
        rw [Finset.coe_image] at hyU
        obtain ⟨u, huU, rfl⟩ := hyU
        rcases hyL with ⟨x, hxL, hxe⟩
        have hxu : x = u := e.injective hxe
        exact ⟨u, ⟨hxu ▸ hxL, huU⟩, rfl⟩
      · rintro ⟨u, ⟨huL, huU⟩, rfl⟩
        exact ⟨⟨u, huL, rfl⟩, by rw [Finset.coe_image]; exact ⟨u, huU, rfl⟩⟩
    rw [himg, Set.ncard_image_of_injective _ e.injective]
    exact hcard

lemma affineSubspace_map_injective (e : ℝ² ≃ᵃ[ℝ] ℝ²) :
    Function.Injective (fun L : AffineSubspace ℝ ℝ² => L.map e.toAffineMap) := by
  intro L1 L2 hEq
  dsimp only at hEq
  ext x
  have hx : e x ∈ L1.map e.toAffineMap ↔ e x ∈ L2.map e.toAffineMap := by rw [hEq]
  constructor
  · intro hx1
    obtain ⟨y, hy2, hyEq⟩ := hx.mp ⟨x, hx1, rfl⟩
    exact e.injective hyEq ▸ hy2
  · intro hx2
    obtain ⟨y, hy1, hyEq⟩ := hx.mpr ⟨x, hx2, rfl⟩
    exact e.injective hyEq ▸ hy1

/-- Every collinear subset of a five-free set `U` has cardinality at most 4. -/
lemma collinear_subset_card_le_four {U F : Finset ℝ²} (hFU : F ⊆ U)
    (hnc : NonCollinearFor 5 (U : Set ℝ²)) (hcol : Collinear ℝ (F : Set ℝ²)) :
    F.card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ F.card := by omega
  obtain ⟨B, hBF, hBcard⟩ := Finset.exists_subset_card_eq h5
  exact hnc (B : Set ℝ²) (Finset.coe_subset.mpr (hBF.trans hFU)) B.finite_toSet
    (by simpa [Set.ncard_coe_finset] using hBcard)
    (hcol.subset (Finset.coe_subset.mpr hBF))

/-- Vertical log-coordinate fibers in `W1 ⊆ U1` contain at most 4 points. -/
theorem vertical_fiber_le_four {U1 W1 : Finset ℝ²} (hWU : W1 ⊆ U1)
    (hnc : NonCollinearFor 5 (U1 : Set ℝ²)) (hpos : ∀ v ∈ W1, 0 < v 0) (x : ℝ) :
    (W1.filter (fun v => Real.log (v 0) = x)).card ≤ 4 := by
  refine collinear_subset_card_le_four ((Finset.filter_subset _ W1).trans hWU) hnc ?_
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨(Real.exp x) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²),
    EuclideanSpace.single 1 (1 : ℝ), ?_⟩
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hx0 : p 0 = Real.exp x := by
    rw [← hp'.2, Real.exp_log (hpos p hp'.1)]
  refine ⟨p 1, ?_⟩
  ext i
  fin_cases i
  · simp [hx0]
  · simp

/-- Horizontal log-coordinate fibers in `W1 ⊆ U1` contain at most 4 points. -/
theorem horizontal_fiber_le_four {U1 W1 : Finset ℝ²} (hWU : W1 ⊆ U1)
    (hnc : NonCollinearFor 5 (U1 : Set ℝ²)) (hpos : ∀ v ∈ W1, 0 < v 1) (y : ℝ) :
    (W1.filter (fun v => Real.log (v 1) = y)).card ≤ 4 := by
  refine collinear_subset_card_le_four ((Finset.filter_subset _ W1).trans hWU) hnc ?_
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨(Real.exp y) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²),
    EuclideanSpace.single 0 (1 : ℝ), ?_⟩
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hy1 : p 1 = Real.exp y := by
    rw [← hp'.2, Real.exp_log (hpos p hp'.1)]
  refine ⟨p 0, ?_⟩
  ext i
  fin_cases i
  · simp
  · simp [hy1]

/-- Constant log-difference fibers `Real.log (v 1) - Real.log (v 0) = z` lie on the origin
ray `v 1 = exp(z) * v 0` and therefore contain at most 4 points of `W1`. -/
theorem log_diff_fiber_le_four {U1 W1 : Finset ℝ²} (hWU : W1 ⊆ U1)
    (hnc : NonCollinearFor 5 (U1 : Set ℝ²)) (hpos : ∀ v ∈ W1, 0 < v 0 ∧ 0 < v 1) (z : ℝ) :
    (W1.filter (fun v => Real.log (v 1) - Real.log (v 0) = z)).card ≤ 4 := by
  refine collinear_subset_card_le_four ((Finset.filter_subset _ W1).trans hWU) hnc ?_
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0, EuclideanSpace.single 0 (1 : ℝ) + (Real.exp z) • EuclideanSpace.single 1 (1 : ℝ), ?_⟩
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hp0 : 0 < p 0 := (hpos p hp'.1).1
  have hp1 : 0 < p 1 := (hpos p hp'.1).2
  have hratio : p 1 = p 0 * Real.exp z := by
    have hlog : Real.log (p 1 / p 0) = z := by
      rw [Real.log_div (ne_of_gt hp1) (ne_of_gt hp0)]
      exact hp'.2
    have hexp : p 1 / p 0 = Real.exp z := by
      rw [← hlog, Real.exp_log (div_pos hp1 hp0)]
    calc
      p 1 = (p 1 / p 0) * p 0 := (div_mul_cancel₀ _ (ne_of_gt hp0)).symm
      _ = p 0 * Real.exp z := by rw [hexp, mul_comm]
  refine ⟨p 0, ?_⟩
  ext i
  fin_cases i
  · simp
  · simp [hratio]

/-- Fiber-cap counting lower bound: if `f : ℝ² → ℝ` maps `W1` into `S` and every fiber has
cardinality at most 4, then `W1.card ≤ 4 * S.card`. -/
theorem card_le_four_mul_of_fiber_cap {W1 : Finset ℝ²} {S : Finset ℝ} (f : ℝ² → ℝ)
    (hmap : ∀ v ∈ W1, f v ∈ S) (hcap : ∀ s : ℝ, (W1.filter (fun v => f v = s)).card ≤ 4) :
    W1.card ≤ 4 * S.card := by
  have hpart : W1.card = ∑ s ∈ S, (W1.filter (fun v => f v = s)).card := by
    simpa [eq_comm] using Finset.card_eq_sum_card_fiberwise hmap
  rw [hpart]
  calc
    ∑ s ∈ S, (W1.filter (fun v => f v = s)).card ≤ ∑ _s ∈ S, 4 :=
      Finset.sum_le_sum (fun s _ => hcap s)
    _ = 4 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R1.H2 := by
  intro h1 h2 c hc
  have hη : 0 < c / 4 := by positivity
  obtain ⟨N, hsparse⟩ := h2 (c / 4) hη
  refine ⟨N, ?_⟩
  intro U W hUN hWU hUnc A B C hA hB hC hWgrid hWdeg
  by_contra hge
  push Not at hge
  obtain ⟨s0, s1, hs0, hs1, W', hW'W, hW'card, hW'pos⟩ :=
    h1 c hc U W hWU (fun u hu => ⟨(hWgrid u hu).1, (hWgrid u hu).2.1⟩) hge
  obtain ⟨e, he_coord⟩ := exists_reflectEquiv hs0 hs1
  let U1 : Finset ℝ² := U.image e
  let W1 : Finset ℝ² := W'.image e
  have hU1card : U1.card = U.card := Finset.card_image_of_injective U e.injective
  have hW1card : W1.card = W'.card := Finset.card_image_of_injective W' e.injective
  have hW1sub : W1 ⊆ U1 := Finset.image_subset_image (hW'W.trans hWU)
  have hU1nc : NonCollinearFor 5 (U1 : Set ℝ²) := affineEquiv_preserves_nonCollinearFor e hUnc
  let X : Finset ℝ := A.image (fun a => Real.log (s0 * a))
  let Y : Finset ℝ := C.image (fun y => Real.log (s1 * y))
  let Z : Finset ℝ := B.image (fun b => Real.log ((s1 * s0) * b))
  have hXcard : X.card ≤ U1.card + 4 := by
    rw [hU1card]
    exact Finset.card_image_le.trans hA
  have hYcard : Y.card ≤ U1.card + 4 := by
    rw [hU1card]
    exact Finset.card_image_le.trans hC
  have hZcard : Z.card ≤ U1.card + 4 := by
    rw [hU1card]
    exact Finset.card_image_le.trans hB
  have hW1log : ∀ v ∈ W1, 0 < v 0 ∧ 0 < v 1 ∧
      Real.log (v 0) ∈ X ∧ Real.log (v 1) ∈ Y ∧
      Real.log (v 1) - Real.log (v 0) ∈ Z := by
    intro v hv
    obtain ⟨u, huW', rfl⟩ := Finset.mem_image.mp hv
    have huW : u ∈ W := hW'W huW'
    have hpos := hW'pos u huW'
    have hgr := hWgrid u huW
    have hv0 : e u 0 = s0 * u 0 := (he_coord u).1
    have hv1 : e u 1 = s1 * u 1 := (he_coord u).2
    have hv0pos : 0 < e u 0 := hv0.symm ▸ hpos.1
    have hv1pos : 0 < e u 1 := hv1.symm ▸ hpos.2
    refine ⟨hv0pos, hv1pos, ?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨u 0, hgr.2.2.1, by rw [hv0]⟩
    · exact Finset.mem_image.mpr ⟨u 1, hgr.2.2.2.1, by rw [hv1]⟩
    · refine Finset.mem_image.mpr ⟨u 1 / u 0, hgr.2.2.2.2, ?_⟩
      have hs0sq : s0 * s0 = 1 := sq_eq_one_of_sign hs0
      have hs0ne : s0 ≠ 0 := by rcases hs0 with rfl | rfl <;> norm_num
      have hratio : (s1 * s0) * (u 1 / u 0) = e u 1 / e u 0 := by
        rw [hv0, hv1]
        have h1 : (s1 * s0) * (u 1 / u 0) = (s1 * u 1) * s0 / u 0 := by ring
        have h2 : (s1 * u 1) / (s0 * u 0) = (s1 * u 1) * s0 / ((s0 * s0) * u 0) := by
          field_simp [hs0ne, hgr.1]
        rw [h1, h2, hs0sq, one_mul]
      rw [hratio, Real.log_div (ne_of_gt hv1pos) (ne_of_gt hv0pos)]
  have hvfib : ∀ x : ℝ, (W1.filter (fun v => Real.log (v 0) = x)).card ≤ 4 :=
    vertical_fiber_le_four hW1sub hU1nc (fun v hv => (hW1log v hv).1)
  have hhfib : ∀ y : ℝ, (W1.filter (fun v => Real.log (v 1) = y)).card ≤ 4 :=
    horizontal_fiber_le_four hW1sub hU1nc (fun v hv => (hW1log v hv).2.1)
  have hdfib : ∀ z : ℝ, (W1.filter (fun v => Real.log (v 1) - Real.log (v 0) = z)).card ≤ 4 :=
    log_diff_fiber_le_four hW1sub hU1nc (fun v hv => ⟨(hW1log v hv).1, (hW1log v hv).2.1⟩)
  have hW1ge : (c / 4) * (U1.card : ℝ) ≤ (W1.card : ℝ) := by
    rw [hU1card, hW1card]
    exact hW'card
  have hXlb : (c / 4 / 4) * (U1.card : ℝ) ≤ (X.card : ℝ) := by
    have hnat : W1.card ≤ 4 * X.card :=
      card_le_four_mul_of_fiber_cap (fun v => Real.log (v 0)) (fun v hv => (hW1log v hv).2.2.1) hvfib
    have hR : (W1.card : ℝ) ≤ 4 * (X.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hYlb : (c / 4 / 4) * (U1.card : ℝ) ≤ (Y.card : ℝ) := by
    have hnat : W1.card ≤ 4 * Y.card :=
      card_le_four_mul_of_fiber_cap (fun v => Real.log (v 1)) (fun v hv => (hW1log v hv).2.2.2.1) hhfib
    have hR : (W1.card : ℝ) ≤ 4 * (Y.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hZlb : (c / 4 / 4) * (U1.card : ℝ) ≤ (Z.card : ℝ) := by
    have hnat : W1.card ≤ 4 * Z.card :=
      card_le_four_mul_of_fiber_cap (fun v => Real.log (v 1) - Real.log (v 0))
        (fun v hv => (hW1log v hv).2.2.2.2) hdfib
    have hR : (W1.card : ℝ) ≤ 4 * (Z.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hW1deg : ∀ v ∈ W1, ∃ Lset : Finset (AffineSubspace ℝ ℝ²),
      (c / 4) * (U1.card : ℝ) ≤ Lset.card ∧
      ∀ L ∈ Lset, v ∈ L ∧ L ∈ linesWithPointsFor 4 (U1 : Set ℝ²) := by
    intro v hv
    obtain ⟨u, huW', rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨Lset, hLcard, hLprop⟩ := hWdeg u (hW'W huW')
    refine ⟨Lset.image (fun L => L.map e.toAffineMap), ?_, ?_⟩
    · rw [Finset.card_image_of_injective Lset (affineSubspace_map_injective e), hU1card]
      have hUpos : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
      have : (c / 4) * (U.card : ℝ) ≤ c * (U.card : ℝ) := by nlinarith
      linarith
    · intro L' hL'
      obtain ⟨L, hLL, rfl⟩ := Finset.mem_image.mp hL'
      exact ⟨⟨u, (hLprop L hLL).1, rfl⟩, affineEquiv_maps_four_line e (hLprop L hLL).2⟩
  have hlt := hsparse U1 W1 (hU1card.symm ▸ hUN) hW1sub hU1nc X Y Z
    hXcard hYcard hZcard hXlb hYlb hZlb hW1log hvfib hhfib hdfib hW1deg
  exact hlt.not_ge hW1ge

end OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1
