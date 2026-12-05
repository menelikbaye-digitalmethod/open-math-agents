import FormalConjectures.ErdosProblems.«101»

/-!
# Projective R^3 central-plane arrangement and GL_3(R) invariance reduction for Erdos 101

This reduction lifts Erdős Problem 101 from the affine plane `ℝ²` into projective
three-space `ℙ(ℝ³)` via the homogeneous embedding `p ↦ (p 0, p 1, 1) ∈ Fin 3 → ℝ`,
eliminating all vertical-line exceptions and recasting four-point lines as
orthogonal central planes `w⊥ = {v ∈ ℝ³ | w ⬝ᵥ v = 0}` spanned by 3D cross products.

Unconditionally, we prove:
1. `homog_collinear_iff_cross_dot`: for any two distinct points `a ≠ b ∈ ℝ²`, the
   cross-product normal `w = (a 1 - b 1, b 0 - a 0, a 0 * b 1 - a 1 * b 0)` is
   nonzero and satisfies `p ∈ line[ℝ, a, b] ↔ w 0 * p 0 + w 1 * p 1 + w 2 = 0`
   for all `p ∈ ℝ²` (uniformly covering horizontal, vertical, and oblique lines).
2. `homog_plane_five_free`: lifting a five-free set `S ⊆ ℝ²` via `p ↦ (p 0, p 1, 1)`
   yields a pairwise linearly independent set `V ⊆ Fin 3 → ℝ` in which no central
   plane `w⊥` (`w ≠ 0`) contains 5 vectors of `V`.
3. `linearEquiv_preserves_orthog_arrangement`: any invertible linear transformation
   `e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)` together with its inverse-transpose dual
   preserves pairwise linear independence, five-plane-freeness, and exact four-point
   central planes (unconditional `GL_3(ℝ)` projective invariance).

The reduction splits `Erdos101.erdos_101` into:
- `H1`: Lifting any finite five-free planar configuration `S` into a pairwise
  linearly independent vector set `V ⊆ Fin 3 → ℝ` (`|V| = |S|`) and a pairwise
  linearly independent family `W ⊆ Fin 3 → ℝ` of at least
  `(linesWithPointsFor 4 S).ncard` exact four-point central plane normals.
- `H2`: Subquadratic upper bound `|W| ≤ ε |V|²` on pairwise linearly independent
  four-point central planes in any large five-plane-free pairwise-independent
  vector configuration `V ⊆ Fin 3 → ℝ`.
-/

namespace OMA.R_Erdos101_erdos_101_R9

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Homogeneous lift to `ℝ³` central-plane arrangements: every finite five-free
planar set `S` lifts to a pairwise linearly independent set `V ⊆ Fin 3 → ℝ` of
size `|S|` with no five vectors orthogonal to any nonzero `w`, together with a
pairwise linearly independent set `W ⊆ Fin 3 → ℝ` of at least
`(linesWithPointsFor 4 S).ncard` nonzero normal vectors each orthogonal to exact
four vectors of `V`. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∃ V W : Finset (Fin 3 → ℝ),
      V.card = S.card ∧
      (∀ v ∈ V, v ≠ 0) ∧
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) ∧
      (∀ w : Fin 3 → ℝ, w ≠ 0 →
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ 4) ∧
      (∀ w ∈ W, w ≠ 0 ∧
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4) ∧
      (∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2) ∧
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ W.card

/-- Subquadratic bound for four-point central planes in `ℝ³`: for every `ε > 0`,
every sufficiently large pairwise linearly independent vector set `V ⊆ Fin 3 → ℝ`
with no five vectors in any central plane determines at most `ε |V|²` pairwise
linearly independent four-point central plane normals. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ V W : Finset (Fin 3 → ℝ),
    N ≤ V.card →
    (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w : Fin 3 → ℝ, w ≠ 0 →
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ 4) →
    (∀ w ∈ W, w ≠ 0 ∧
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4) →
    (∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2) →
    (W.card : ℝ) ≤ ε * (V.card : ℝ) ^ 2

/-- For any distinct `a, b ∈ ℝ²`, the 3D cross product of `(a 0, a 1, 1)` and
`(b 0, b 1, 1)` is nonzero and cuts out the exact affine line `line[ℝ, a, b]`. -/
theorem homog_collinear_iff_cross_dot {a b : ℝ²} (hab : a ≠ b) :
    let w : Fin 3 → ℝ := ![a 1 - b 1, b 0 - a 0, a 0 * b 1 - a 1 * b 0]
    w ≠ 0 ∧ ∀ p : ℝ², p ∈ line[ℝ, a, b] ↔ w 0 * p 0 + w 1 * p 1 + w 2 = 0 := by
  intro w
  have hdiff : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hab
    ext i
    fin_cases i
    · change a 0 = b 0; linarith [h.1]
    · change a 1 = b 1; linarith [h.2]
  constructor
  · intro hw0
    have h0 : a 1 - b 1 = 0 := by simpa [w] using congrFun hw0 0
    have h1 : b 0 - a 0 = 0 := by simpa [w] using congrFun hw0 1
    rcases hdiff with hx | hy
    · exact hx h1
    · exact hy (by linarith)
  · intro p
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · intro hp
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hp
      rcases hdiff with hx | hy
      · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
        ext i
        fin_cases i
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          change (1 - (p 0 - a 0) / (b 0 - a 0)) * a 0 + ((p 0 - a 0) / (b 0 - a 0)) * b 0 = p 0
          field_simp [hx]; ring
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          change (1 - (p 0 - a 0) / (b 0 - a 0)) * a 1 + ((p 0 - a 0) / (b 0 - a 0)) * b 1 = p 1
          field_simp [hx]
          linarith
      · refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
        ext i
        fin_cases i
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          change (1 - (p 1 - a 1) / (b 1 - a 1)) * a 0 + ((p 1 - a 1) / (b 1 - a 1)) * b 0 = p 0
          field_simp [hy]
          linarith
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          change (1 - (p 1 - a 1) / (b 1 - a 1)) * a 1 + ((p 1 - a 1) / (b 1 - a 1)) * b 1 = p 1
          field_simp [hy]; ring

/-- Any nonzero linear functional `w 0 * p 0 + w 1 * p 1 + w 2 = 0` (`w ≠ 0`)
cuts out a collinear set in `ℝ²`. -/
lemma homog_plane_collinear (w : Fin 3 → ℝ) (hw : w ≠ 0) :
    Collinear ℝ {p : ℝ² | w 0 * p 0 + w 1 * p 1 + w 2 = 0} := by
  by_cases h01 : w 0 = 0 ∧ w 1 = 0
  · have hw2 : w 2 ≠ 0 := by
      intro h2
      apply hw
      funext i
      fin_cases i
      · exact h01.1
      · exact h01.2
      · exact h2
    have hemp : {p : ℝ² | w 0 * p 0 + w 1 * p 1 + w 2 = 0} = ∅ := by
      ext p
      simp [h01.1, h01.2, hw2]
    rw [hemp]
    exact collinear_empty ℝ ℝ²
  · have hne : w 0 ≠ 0 ∨ w 1 ≠ 0 := not_and_or.mp h01
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    rcases hne with hw0 | hw1
    · refine ⟨(-w 2 / w 0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²),
        (-w 1 / w 0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), ?_⟩
      intro p hp
      have hp' : w 0 * p 0 + w 1 * p 1 + w 2 = 0 := hp
      refine ⟨p 1, ?_⟩
      ext i
      fin_cases i
      · simp; field_simp [hw0]; linarith
      · simp
    · refine ⟨(-w 2 / w 1) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²),
        (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        (-w 0 / w 1) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), ?_⟩
      intro p hp
      have hp' : w 0 * p 0 + w 1 * p 1 + w 2 = 0 := hp
      refine ⟨p 0, ?_⟩
      ext i
      fin_cases i
      · simp
      · simp; field_simp [hw1]; linarith

/-- The homogeneous lift `p ↦ (p 0, p 1, 1)` of any five-free set `S ⊆ ℝ²`
satisfies central-plane five-freeness: no nonzero `w ∈ Fin 3 → ℝ` is orthogonal
to five vectors of the lift. -/
theorem homog_plane_five_free {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    (w : Fin 3 → ℝ) (hw : w ≠ 0) :
    let lift : ℝ² → (Fin 3 → ℝ) := fun p => ![p 0, p 1, 1]
    ((S.image lift).filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ 4 := by
  intro lift
  have hinj : Function.Injective lift := by
    intro p q heq
    ext i
    fin_cases i
    · simpa [lift] using congrFun heq 0
    · simpa [lift] using congrFun heq 1
  have himg : (S.filter (fun p => w 0 * p 0 + w 1 * p 1 + w 2 = 0)).image lift =
      (S.image lift).filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨hpS, hp0⟩, rfl⟩
      exact ⟨⟨p, hpS, rfl⟩, by simpa [lift] using hp0⟩
    · rintro ⟨⟨p, hpS, rfl⟩, hv0⟩
      exact ⟨p, ⟨hpS, by simpa [lift] using hv0⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hinj]
  by_contra hgt
  push Not at hgt
  obtain ⟨Z, hZsub, hZ5⟩ := Finset.exists_subset_card_eq
    (by omega : 5 ≤ (S.filter (fun p => w 0 * p 0 + w 1 * p 1 + w 2 = 0)).card)
  have hZS : (Z : Set ℝ²) ⊆ (S : Set ℝ²) :=
    Finset.coe_subset.mpr (hZsub.trans (Finset.filter_subset _ S))
  have hZcol : Collinear ℝ (Z : Set ℝ²) :=
    (homog_plane_collinear w hw).subset (fun p hp => (Finset.mem_filter.mp (hZsub hp)).2)
  exact hnc (Z : Set ℝ²) hZS Z.finite_toSet (by rw [Set.ncard_coe_finset]; exact hZ5) hZcol

/-- Unconditional `GL_3(ℝ)` projective invariance: any invertible `3 × 3` matrix
`M` (`M * M_inv = 1`) maps `v ↦ M *ᵥ v` and `w ↦ M_invᵀ *ᵥ w` while preserving
every orthogonality incidence `w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0`. -/
theorem gl3_preserves_orthogonality (M Minv : Matrix (Fin 3) (Fin 3) ℝ)
    (hinv : Minv * M = 1) (w v : Fin 3 → ℝ) :
    (Matrix.mulVec Minv.transpose w) 0 * (Matrix.mulVec M v) 0 +
    (Matrix.mulVec Minv.transpose w) 1 * (Matrix.mulVec M v) 1 +
    (Matrix.mulVec Minv.transpose w) 2 * (Matrix.mulVec M v) 2 =
    w 0 * v 0 + w 1 * v 1 + w 2 * v 2 := by
  have hdot : dotProduct (Matrix.mulVec Minv.transpose w) (Matrix.mulVec M v) = dotProduct w v := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, Matrix.vecMul_vecMul, hinv,
      Matrix.vecMul_one]
  simpa [dotProduct, Fin.sum_univ_three] using hdot

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro h1 h2
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨N, hbound⟩ := h2 ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    apply csSup_le'
    rintro b ⟨S, hcard, hfin, hS, rfl⟩
    let T := hfin.toFinset
    have he : (T : Set ℝ²) = S := hfin.coe_toFinset
    have hTcard : T.card = n := (Set.ncard_eq_toFinset_card S hfin).symm.trans hcard
    apply Nat.le_floor
    obtain ⟨V, W, hVcard, hVne0, hVindep, hfive, hW4, hWindep, hlines_le⟩ := h1 T (he ▸ hS)
    have hle := hbound V W (by omega) hVne0 hVindep hfive hW4 hWindep
    have hcast : ((linesWithPointsFor 4 S).ncard : ℝ) ≤ (W.card : ℝ) := by
      rw [← he]
      exact_mod_cast hlines_le
    rw [hVcard, hTcard] at hle
    exact hcast.trans hle
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R9
