import OMAReductions.R_Erdos101_erdos_101_R7

/-!
# Canonical four-direction linear normalization and oblique core reduction for `Erdos101.erdos_101.R7.H2`

Starting from a `NonCollinearFor 5` planar configuration `U` with four distinct slopes
`m : Fin 4 → ℝ` each supporting `η |U|` parallel 3-point lines (`Erdos101.erdos_101.R7.H2`),
we unconditionally prove inside `main`:

1. **Canonical four-direction linear equivalence (`slope_frame_equiv`)**: For any injective
   `m : Fin 4 → ℝ`, we construct an explicit linear equivalence `T : ℝ² ≃ₗ[ℝ] ℝ²` mapping
   - slope `m 0` lines (`q 1 = m 0 * q 0 + c`) onto horizontal lines (`p 1 = b`),
   - slope `m 1` lines (`q 1 = m 1 * q 0 + c`) onto vertical lines (`p 0 = a`),
   - slope `m 2` lines (`q 1 = m 2 * q 0 + c`) onto anti-diagonal lines (`p 0 + p 1 = s`),
   - slope `m 3` lines (`q 1 = m 3 * q 0 + c`) onto lines of exact cross-ratio slope
     `lam = ((m 3 - m 0) * (m 2 - m 1)) / ((m 3 - m 1) * (m 0 - m 2))` (`lam ≠ 0`, `lam ≠ -1`).
2. **Full affine invariance**: Pushing `U` forward along `T.toAffineEquiv` preserves cardinality,
   `NonCollinearFor 5`, all four parallel 3-point pencil sizes via injective intercept maps,
   and does not decrease `(linesWithPointsFor 4 U).ncard`.

This splits `OMA.R_Erdos101_erdos_101_R7.H2` into:
- `H1`: Oblique minimum-degree four-point-line core extraction (unconditionally provable by
  minimum-cardinality core pruning plus deleting at most `|W|` four-point lines in the four
  forbidden grid directions `{0, ∞, -1, lam}`).
- `H2`: Canonical four-direction parallel-grid and oblique minimum-degree core sparsity.
-/

namespace OMA.R_Erdos101_erdos_101_R7_H2_R2

open EuclideanGeometry
open scoped Classical Finset

/-- Oblique minimum-degree four-point-line core extraction: from any sufficiently large
`NonCollinearFor 5` point set `U` with at least `η |U|²` four-point lines and any slope
`lam ∉ {0, -1}`, extract a linear-sized minimum-degree core `W ⊆ U` carrying a quadratic
family `Lob` of four-point lines of `W` that are strictly oblique to all four canonical grid
directions (vertical, horizontal, slope `-1`, and slope `lam`). -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ U : Finset ℝ², N ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
      η * (U.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (U : Set ℝ²)).ncard : ℝ) →
      ∀ lam : ℝ, lam ≠ 0 → lam ≠ -1 →
        ∃ W : Finset ℝ², W ⊆ U ∧ δ * (U.card : ℝ) ≤ W.card ∧
          (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), δ * (W.card : ℝ) ≤ A.card ∧
            ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (W : Set ℝ²)) ∧
          ∃ Lob : Finset (AffineSubspace ℝ ℝ²), δ * (W.card : ℝ) ^ 2 ≤ Lob.card ∧
            ∀ L ∈ Lob, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
              ∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q →
                p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧ p 0 + p 1 ≠ q 0 + q 1 ∧
                p 1 - lam * p 0 ≠ q 1 - lam * q 0

/-- Canonical four-direction parallel-grid and oblique minimum-degree core sparsity:
no sufficiently large `NonCollinearFor 5` point set `U` carrying linear parallel 3-point
pencils in the four canonical directions `{vertical, horizontal, slope -1, slope lam}`
(`lam ≠ 0, -1`) and a linear-sized minimum-degree core `W ⊆ U` can support a quadratic
family `Lob` of strictly oblique four-point lines of `W`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ U W : Finset ℝ², N ≤ U.card → W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
      δ * (U.card : ℝ) ≤ W.card →
      ∀ lam : ℝ, lam ≠ 0 → lam ≠ -1 →
        (∃ A : Finset ℝ, δ * (U.card : ℝ) ≤ A.card ∧
          ∀ a ∈ A, 3 ≤ (U.filter (fun p => p 0 = a)).card) →
        (∃ B : Finset ℝ, δ * (U.card : ℝ) ≤ B.card ∧
          ∀ b ∈ B, 3 ≤ (U.filter (fun p => p 1 = b)).card) →
        (∃ S : Finset ℝ, δ * (U.card : ℝ) ≤ S.card ∧
          ∀ s ∈ S, 3 ≤ (U.filter (fun p => p 0 + p 1 = s)).card) →
        (∃ D : Finset ℝ, δ * (U.card : ℝ) ≤ D.card ∧
          ∀ d ∈ D, 3 ≤ (U.filter (fun p => p 1 = lam * p 0 + d)).card) →
        (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), δ * (W.card : ℝ) ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
        ∀ Lob : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ Lob, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
            ∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q →
              p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧ p 0 + p 1 ≠ q 0 + q 1 ∧
              p 1 - lam * p 0 ≠ q 1 - lam * q 0) →
          (Lob.card : ℝ) < δ * (W.card : ℝ) ^ 2

/-- Affine equivalences preserve collinearity of subsets of `ℝ²`. -/
lemma collinear_image_of_collinear (e : ℝ² ≃ᵃ[ℝ] ℝ²) {s : Set ℝ²} (hs : Collinear ℝ s) :
    Collinear ℝ (e '' s) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hs ⊢
  obtain ⟨p₀, v, hv⟩ := hs
  refine ⟨e p₀, e.linear v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := hv p hp
  refine ⟨r, ?_⟩
  rw [e.map_vadd, map_smul]

/-- Affine equivalences preserve `NonCollinearFor n`. -/
lemma nonCollinearFor_image (e : ℝ² ≃ᵃ[ℝ] ℝ²) {n : ℕ} {S : Set ℝ²}
    (hS : NonCollinearFor n S) : NonCollinearFor n (e '' S) := by
  intro A hA hFin hCard hCol
  let B : Set ℝ² := e.symm '' A
  have hBS : B ⊆ S := by
    rintro _ ⟨x, hxA, rfl⟩
    obtain ⟨y, hyS, rfl⟩ := hA hxA
    simpa using hyS
  exact hS B hBS (hFin.image _) (by rw [Set.ncard_image_of_injective _ e.symm.injective, hCard])
    (collinear_image_of_collinear e.symm hCol)

/-- Mapping an affine line by an affine equivalence yields the line through the image endpoints. -/
lemma map_line (e : ℝ² ≃ᵃ[ℝ] ℝ²) (a b : ℝ²) :
    (line[ℝ, a, b]).map e.toAffineMap = line[ℝ, e a, e b] := by
  rw [AffineSubspace.map_span, Set.image_pair]
  rfl

/-- Point membership is preserved by pushing an affine subspace forward along an affine equivalence. -/
lemma mem_map_iff (e : ℝ² ≃ᵃ[ℝ] ℝ²) (L : AffineSubspace ℝ ℝ²) (p : ℝ²) :
    e p ∈ L.map e.toAffineMap ↔ p ∈ L := by
  constructor
  · intro h
    obtain ⟨q, hq, hqp⟩ := AffineSubspace.mem_map.mp h
    exact (e.injective hqp) ▸ hq
  · intro hp
    exact AffineSubspace.mem_map.mpr ⟨p, hp, rfl⟩

/-- Pushing affine subspaces forward along an affine equivalence is injective. -/
lemma map_subspace_injective (e : ℝ² ≃ᵃ[ℝ] ℝ²) :
    Function.Injective (fun L : AffineSubspace ℝ ℝ² => L.map e.toAffineMap) := by
  intro L1 L2 hEq
  dsimp only at hEq
  ext p
  rw [← mem_map_iff e L1 p, hEq, mem_map_iff e L2 p]

/-- Affine equivalences preserve `linesWithPointsFor k`. -/
lemma line_map_mem_linesWithPointsFor (e : ℝ² ≃ᵃ[ℝ] ℝ²) {k : ℕ} {S : Set ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor k S) :
    L.map e.toAffineMap ∈ linesWithPointsFor k (e '' S) := by
  obtain ⟨⟨p, hp, q, hq, hne, rfl⟩, hcard⟩ := hL
  refine ⟨⟨e p, ⟨p, hp, rfl⟩, e q, ⟨q, hq, rfl⟩, e.injective.ne hne, (map_line e p q).symm⟩, ?_⟩
  have hinter : ((line[ℝ, p, q].map e.toAffineMap : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ (e '' S) =
      e '' (((line[ℝ, p, q] : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ S) := by
    ext x
    constructor
    · rintro ⟨hxL, y, hyS, rfl⟩
      exact ⟨y, ⟨(mem_map_iff e _ y).mp hxL, hyS⟩, rfl⟩
    · rintro ⟨y, ⟨hyL, hyS⟩, rfl⟩
      exact ⟨(mem_map_iff e _ y).mpr hyL, y, hyS, rfl⟩
  rw [hinter, Set.ncard_image_of_injective _ e.injective, hcard]

/-- Pushing a finite point set through an affine equivalence preserves the number of
four-point lines (in particular, does not decrease it). -/
lemma four_lines_ncard_le_image (e : ℝ² ≃ᵃ[ℝ] ℝ²) (U : Finset ℝ²) :
    (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 ((U.image e : Finset ℝ²) : Set ℝ²)).ncard := by
  let f : AffineSubspace ℝ ℝ² → AffineSubspace ℝ ℝ² := fun L => L.map e.toAffineMap
  have hsub : f '' linesWithPointsFor 4 (U : Set ℝ²) ⊆
      linesWithPointsFor 4 ((U.image e : Finset ℝ²) : Set ℝ²) := by
    rintro _ ⟨L, hL, rfl⟩
    rw [Finset.coe_image]
    exact line_map_mem_linesWithPointsFor e hL
  calc
    (linesWithPointsFor 4 (U : Set ℝ²)).ncard
      = (f '' linesWithPointsFor 4 (U : Set ℝ²)).ncard :=
        (Set.ncard_image_of_injective _ (map_subspace_injective e)).symm
    _ ≤ (linesWithPointsFor 4 ((U.image e : Finset ℝ²) : Set ℝ²)).ncard :=
        Set.ncard_le_ncard hsub (OMA.R_Erdos101_erdos_101_R7.four_lines_finite (U.image e))

/-- Canonical four-direction linear normalization: any four distinct slopes `m : Fin 4 → ℝ`
admit an explicit linear equivalence `T : ℝ² ≃ₗ[ℝ] ℝ²` and a cross-ratio slope `lam ∉ {0, -1}`
mapping the four slope families onto vertical, horizontal, anti-diagonal, and `lam`-slope lines,
with explicit injective intercept reparametrizations. -/
lemma slope_frame_equiv {m : Fin 4 → ℝ} (hm : Function.Injective m) :
    ∃ (T : ℝ² ≃ₗ[ℝ] ℝ²) (lam : ℝ), lam ≠ 0 ∧ lam ≠ -1 ∧
      (∃ φ0 : ℝ → ℝ, Function.Injective φ0 ∧
        ∀ q c, q 1 = m 0 * q 0 + c ↔ (T q) 1 = φ0 c) ∧
      (∃ φ1 : ℝ → ℝ, Function.Injective φ1 ∧
        ∀ q c, q 1 = m 1 * q 0 + c ↔ (T q) 0 = φ1 c) ∧
      (∃ φ2 : ℝ → ℝ, Function.Injective φ2 ∧
        ∀ q c, q 1 = m 2 * q 0 + c ↔ (T q) 0 + (T q) 1 = φ2 c) ∧
      (∃ φ3 : ℝ → ℝ, Function.Injective φ3 ∧
        ∀ q c, q 1 = m 3 * q 0 + c ↔ (T q) 1 = lam * (T q) 0 + φ3 c) := by
  have h01 : m 0 - m 1 ≠ 0 := sub_ne_zero.mpr (hm.ne (by decide))
  have h02 : m 0 - m 2 ≠ 0 := sub_ne_zero.mpr (hm.ne (by decide))
  have h21 : m 2 - m 1 ≠ 0 := sub_ne_zero.mpr (hm.ne (by decide))
  have h30 : m 3 - m 0 ≠ 0 := sub_ne_zero.mpr (hm.ne (by decide))
  have h31 : m 3 - m 1 ≠ 0 := sub_ne_zero.mpr (hm.ne (by decide))
  have h32 : m 3 - m 2 ≠ 0 := sub_ne_zero.mpr (hm.ne (by decide))
  let T : ℝ² ≃ₗ[ℝ] ℝ² :=
    { toFun := fun q => !₂[(q 1 - m 1 * q 0) / (m 2 - m 1), (q 1 - m 0 * q 0) / (m 0 - m 2)]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring
      invFun := fun p =>
        !₂[((m 2 - m 1) * p 0 - (m 0 - m 2) * p 1) / (m 0 - m 1),
           (m 0 * (m 2 - m 1) * p 0 - m 1 * (m 0 - m 2) * p 1) / (m 0 - m 1)]
      left_inv := fun q => by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [h01, h02, h21]; ring
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [h01, h02, h21]; ring
      right_inv := fun p => by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [h01, h02, h21]; ring
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [h01, h02, h21]; ring }
  let lam : ℝ := ((m 3 - m 0) * (m 2 - m 1)) / ((m 3 - m 1) * (m 0 - m 2))
  have hlam0 : lam ≠ 0 := by
    dsimp only [lam]
    exact div_ne_zero (mul_ne_zero h30 h21) (mul_ne_zero h31 h02)
  have hlam1 : lam ≠ -1 := by
    intro heq
    have hsum : lam + 1 = 0 := by linarith
    have hnum : (m 3 - m 2) * (m 0 - m 1) = 0 := by
      have hd : (m 3 - m 1) * (m 0 - m 2) ≠ 0 := mul_ne_zero h31 h02
      have hmul : (lam + 1) * ((m 3 - m 1) * (m 0 - m 2)) = 0 := by rw [hsum, zero_mul]
      dsimp only [lam] at hmul
      have hsimp : ((m 3 - m 0) * (m 2 - m 1) / ((m 3 - m 1) * (m 0 - m 2)) + 1) *
          ((m 3 - m 1) * (m 0 - m 2)) = (m 3 - m 2) * (m 0 - m 1) := by
        field_simp [hd]; ring
      linarith
    exact mul_ne_zero h32 h01 hnum
  refine ⟨T, lam, hlam0, hlam1, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun c => c / (m 0 - m 2), fun a b hab => by
        have := congrArg (· * (m 0 - m 2)) hab
        simpa [div_mul_cancel₀ _ h02] using this, ?_⟩
    intro q c
    simp only [T, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_one, Matrix.cons_val_zero, WithLp.ofLp_toLp]
    constructor
    · intro h; rw [h]; field_simp [h02]; ring
    · intro h
      have hmul : q 1 - m 0 * q 0 = c := by
        have := congrArg (· * (m 0 - m 2)) h
        simpa [div_mul_cancel₀ _ h02] using this
      linarith
  · refine ⟨fun c => c / (m 2 - m 1), fun a b hab => by
        have := congrArg (· * (m 2 - m 1)) hab
        simpa [div_mul_cancel₀ _ h21] using this, ?_⟩
    intro q c
    simp only [T, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, WithLp.ofLp_toLp]
    constructor
    · intro h; rw [h]; field_simp [h21]; ring
    · intro h
      have hmul : q 1 - m 1 * q 0 = c := by
        have := congrArg (· * (m 2 - m 1)) h
        simpa [div_mul_cancel₀ _ h21] using this
      linarith
  · let k2 : ℝ := (m 0 - m 1) / ((m 2 - m 1) * (m 0 - m 2))
    have hk2 : k2 ≠ 0 := div_ne_zero h01 (mul_ne_zero h21 h02)
    refine ⟨fun c => c * k2, fun a b hab => mul_right_cancel₀ hk2 hab, ?_⟩
    intro q c
    simp only [T, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_one, Matrix.cons_val_zero, WithLp.ofLp_toLp]
    have hid : (q 1 - m 1 * q 0) / (m 2 - m 1) + (q 1 - m 0 * q 0) / (m 0 - m 2) =
        (q 1 - m 2 * q 0) * k2 := by
      dsimp only [k2]; field_simp [h21, h02]; ring
    rw [hid]
    constructor
    · intro h; rw [h]; ring
    · intro h
      have hsub := mul_right_cancel₀ hk2 h
      linarith
  · let k3 : ℝ := (m 0 - m 1) / ((m 3 - m 1) * (m 0 - m 2))
    have hk3 : k3 ≠ 0 := div_ne_zero h01 (mul_ne_zero h31 h02)
    refine ⟨fun c => c * k3, fun a b hab => mul_right_cancel₀ hk3 hab, ?_⟩
    intro q c
    simp only [T, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_one, Matrix.cons_val_zero, WithLp.ofLp_toLp]
    have hid : (q 1 - m 0 * q 0) / (m 0 - m 2) - lam * ((q 1 - m 1 * q 0) / (m 2 - m 1)) =
        (q 1 - m 3 * q 0) * k3 := by
      dsimp only [lam, k3]; field_simp [h02, h21, h31]; ring
    constructor
    · intro h
      have h0 : (q 1 - m 0 * q 0) / (m 0 - m 2) - lam * ((q 1 - m 1 * q 0) / (m 2 - m 1)) =
          c * k3 := by rw [hid, h]; ring
      linarith
    · intro h
      have h0 : (q 1 - m 3 * q 0) * k3 = c * k3 := by linarith
      have hsub := mul_right_cancel₀ hk3 h0
      linarith

/-- Pulling a predicate filter through an injective image on a `Finset` preserves cardinality. -/
lemma card_filter_image_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (e : α → β) (he : Function.Injective e)
    (P : α → Prop) (Q : β → Prop) (hPQ : ∀ q, P q ↔ Q (e q)) :
    ((U.image e).filter Q).card = (U.filter P).card := by
  have heq : (U.image e).filter Q = (U.filter P).image e := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨q, hqU, rfl⟩, hQx⟩
      exact ⟨q, ⟨hqU, (hPQ q).mpr hQx⟩, rfl⟩
    · rintro ⟨q, ⟨hqU, hPq⟩, rfl⟩
      exact ⟨⟨q, hqU, rfl⟩, (hPQ q).mp hPq⟩
  rw [heq, Finset.card_image_of_injective _ he]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7.H2 := by
  intro h1 h2 η hη
  obtain ⟨δ, hδ, N1, hextract⟩ := h1 η hη
  let δ' : ℝ := min δ η
  have hδ' : 0 < δ' := lt_min hδ hη
  obtain ⟨N2, hsparse⟩ := h2 δ' hδ'
  refine ⟨max N1 N2, ?_⟩
  intro U hUN hUnc m hm hpencils
  by_contra! hUdense
  obtain ⟨T, lam, hlam0, hlam1, ⟨φ0, hφ0inj, hφ0⟩, ⟨φ1, hφ1inj, hφ1⟩,
    ⟨φ2, hφ2inj, hφ2⟩, ⟨φ3, hφ3inj, hφ3⟩⟩ := slope_frame_equiv hm
  let e : ℝ² ≃ᵃ[ℝ] ℝ² := T.toAffineEquiv
  let U' : Finset ℝ² := U.image e
  have he_eq : ∀ q : ℝ², e q = T q := fun _ => rfl
  have hU'card : U'.card = U.card := Finset.card_image_of_injective U e.injective
  have hU'nc : NonCollinearFor 5 (U' : Set ℝ²) := by
    rw [Finset.coe_image]
    exact nonCollinearFor_image e hUnc
  have hU'dense : η * (U'.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (U' : Set ℝ²)).ncard : ℝ) := by
    rw [hU'card]
    have hle : ((linesWithPointsFor 4 (U : Set ℝ²)).ncard : ℝ) ≤
        ((linesWithPointsFor 4 (U' : Set ℝ²)).ncard : ℝ) := by
      exact_mod_cast four_lines_ncard_le_image e U
    exact hUdense.trans hle
  have hN1_le : N1 ≤ U'.card := hU'card.symm ▸ (le_max_left N1 N2).trans hUN
  have hN2_le : N2 ≤ U'.card := hU'card.symm ▸ (le_max_right N1 N2).trans hUN
  obtain ⟨W, hWU', hWcard, hWdeg, Lob, hLobcard, hLob⟩ :=
    hextract U' hN1_le hU'nc hU'dense lam hlam0 hlam1
  have hδ'leδ : δ' ≤ δ := min_le_left δ η
  have hδ'leη : δ' ≤ η := min_le_right δ η
  have hU'0 : (0 : ℝ) ≤ (U'.card : ℝ) := Nat.cast_nonneg _
  have hW0 : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
  have hA : ∃ A : Finset ℝ, δ' * (U'.card : ℝ) ≤ A.card ∧
      ∀ a ∈ A, 3 ≤ (U'.filter (fun p => p 0 = a)).card := by
    obtain ⟨C, hCcard, hC⟩ := hpencils 1
    refine ⟨C.image φ1, ?_, ?_⟩
    · rw [Finset.card_image_of_injective C hφ1inj, hU'card]
      exact (mul_le_mul_of_nonneg_right hδ'leη (Nat.cast_nonneg _)).trans hCcard
    · intro a ha
      obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp ha
      rw [card_filter_image_iff U e e.injective (fun q => q 1 = m 1 * q 0 + c)
        (fun p => p 0 = φ1 c) (fun q => by simpa [he_eq] using hφ1 q c)]
      exact hC c hcC
  have hB : ∃ B : Finset ℝ, δ' * (U'.card : ℝ) ≤ B.card ∧
      ∀ b ∈ B, 3 ≤ (U'.filter (fun p => p 1 = b)).card := by
    obtain ⟨C, hCcard, hC⟩ := hpencils 0
    refine ⟨C.image φ0, ?_, ?_⟩
    · rw [Finset.card_image_of_injective C hφ0inj, hU'card]
      exact (mul_le_mul_of_nonneg_right hδ'leη (Nat.cast_nonneg _)).trans hCcard
    · intro b hb
      obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp hb
      rw [card_filter_image_iff U e e.injective (fun q => q 1 = m 0 * q 0 + c)
        (fun p => p 1 = φ0 c) (fun q => by simpa [he_eq] using hφ0 q c)]
      exact hC c hcC
  have hS : ∃ S : Finset ℝ, δ' * (U'.card : ℝ) ≤ S.card ∧
      ∀ s ∈ S, 3 ≤ (U'.filter (fun p => p 0 + p 1 = s)).card := by
    obtain ⟨C, hCcard, hC⟩ := hpencils 2
    refine ⟨C.image φ2, ?_, ?_⟩
    · rw [Finset.card_image_of_injective C hφ2inj, hU'card]
      exact (mul_le_mul_of_nonneg_right hδ'leη (Nat.cast_nonneg _)).trans hCcard
    · intro s hs
      obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp hs
      rw [card_filter_image_iff U e e.injective (fun q => q 1 = m 2 * q 0 + c)
        (fun p => p 0 + p 1 = φ2 c) (fun q => by simpa [he_eq] using hφ2 q c)]
      exact hC c hcC
  have hD : ∃ D : Finset ℝ, δ' * (U'.card : ℝ) ≤ D.card ∧
      ∀ d ∈ D, 3 ≤ (U'.filter (fun p => p 1 = lam * p 0 + d)).card := by
    obtain ⟨C, hCcard, hC⟩ := hpencils 3
    refine ⟨C.image φ3, ?_, ?_⟩
    · rw [Finset.card_image_of_injective C hφ3inj, hU'card]
      exact (mul_le_mul_of_nonneg_right hδ'leη (Nat.cast_nonneg _)).trans hCcard
    · intro d hd
      obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp hd
      rw [card_filter_image_iff U e e.injective (fun q => q 1 = m 3 * q 0 + c)
        (fun p => p 1 = lam * p 0 + φ3 c) (fun q => by simpa [he_eq] using hφ3 q c)]
      exact hC c hcC
  have hWcard' : δ' * (U'.card : ℝ) ≤ W.card :=
    (mul_le_mul_of_nonneg_right hδ'leδ hU'0).trans hWcard
  have hWdeg' : ∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), δ' * (W.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (W : Set ℝ²) := by
    intro p hpW
    obtain ⟨A, hAcard, hAL⟩ := hWdeg p hpW
    exact ⟨A, (mul_le_mul_of_nonneg_right hδ'leδ hW0).trans hAcard, hAL⟩
  have hlt := hsparse U' W hN2_le hWU' hU'nc hWcard' lam hlam0 hlam1 hA hB hS hD hWdeg' Lob hLob
  have hLob' : δ' * (W.card : ℝ) ^ 2 ≤ Lob.card :=
    (mul_le_mul_of_nonneg_right hδ'leδ (sq_nonneg _)).trans hLobcard
  linarith

end OMA.R_Erdos101_erdos_101_R7_H2_R2
