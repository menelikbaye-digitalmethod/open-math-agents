import FormalConjectures.ErdosProblems.«101»

/-!
# Stereographic spherical projection onto S^2 and North-Pole circle sparsity

Reduces `Erdos101.erdos_101` via stereographic projection `σ : ℝ² → S² \ {N}` onto the
unit sphere in `ℝ³`, mapping `p = (x, y)` to
`((2 * x) / (x^2 + y^2 + 1), (2 * y) / (x^2 + y^2 + 1), (x^2 + y^2 - 1) / (x^2 + y^2 + 1))`.

Unconditionally proved below:
1. Global well-definedness on the punctured unit sphere (`stereo_on_sphere`):
   for every `p : ℝ²`, `(σ p 0)^2 + (σ p 1)^2 + (σ p 2)^2 = 1` and `σ p 2 < 1`
   (no exclusion of any origin or line is required since `p 0 ^ 2 + p 1 ^ 2 + 1 ≥ 1`).
2. Global injectivity with explicit rational inverse (`stereo_recover`, `stereo_injective`):
   `p 0 = σ p 0 / (1 - σ p 2)` and `p 1 = σ p 1 / (1 - σ p 2)`.
3. Exact line-to-North-Pole-circle equivalence (`stereo_line_iff_plane`):
   every planar line `a * x + b * y + c = 0` (`(a, b) ≠ (0, 0)`) corresponds bijectively to
   the spherical circle cut by the plane `a * u 0 + b * u 1 + c * (1 - u 2) = 0` passing
   through the North Pole `N = (0, 0, 1)`.
4. Exact preservation of five-freeness and four-point lines (`stereo_five_free`,
   `exists_unique_canon_plane_of_line`, `north_plane_unique_of_two_sphere_pts`):
   `NonCollinearFor 5 S` translates to no canonical North-Pole circle carrying 5 points of
   `U = S.image σ`, and any two distinct points on `S² \ {N}` determine at most one
   canonical North-Pole circle.

This splits `Erdos101.erdos_101` into:
- `H1`: minimum-degree spherical North-Pole circle core extraction on `S² \ {N}`;
- `H2`: subquadratic four-point North-Pole circle sparsity for minimum-degree configurations
  on the punctured unit sphere `S² \ {N}`.
-/

namespace OMA.R_Erdos101_erdos_101_R10

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset

/-- Spherical North-Pole circle minimum-degree core extraction: from any sufficiently large
five-free configuration `U ⊆ S² \ {N}` carrying `≥ δ |U|^2` canonical four-point North-Pole
circles `C`, extract a linear-sized core `(U', C')` in which every circle of `C'` still
contains 4 points of `U'` and every point of `U'` lies on `≥ η |U'|` circles of `C'`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (U C : Finset (Fin 3 → ℝ)), N ≤ U.card →
      (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
      (∀ n : Fin 3 → ℝ, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) →
        (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ≤ 4) →
      (∀ n ∈ C, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
        (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4) →
      δ * (U.card : ℝ) ^ 2 ≤ C.card →
      ∃ U' C' : Finset (Fin 3 → ℝ), U' ⊆ U ∧ C' ⊆ C ∧
        η * (U.card : ℝ) ≤ U'.card ∧
        η * (U'.card : ℝ) ^ 2 ≤ C'.card ∧
        (∀ n ∈ C', (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
          (U'.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4) ∧
        (∀ u ∈ U', η * (U'.card : ℝ) ≤
          (C'.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card)

/-- Spherical North-Pole circle four-point sparsity: no sufficiently large five-free subset
`U ⊆ S² \ {N}` supports `≥ η |U|^2` canonical four-point North-Pole circles with minimum
point degree `≥ η |U|`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ (U C : Finset (Fin 3 → ℝ)), N ≤ U.card →
      (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
      (∀ n : Fin 3 → ℝ, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) →
        (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ≤ 4) →
      (∀ n ∈ C, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
        (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4) →
      (∀ u ∈ U, η * (U.card : ℝ) ≤
        (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card) →
      (C.card : ℝ) < η * (U.card : ℝ) ^ 2

/-- Every stereographic image lies on the unit sphere `S²` strictly below the North Pole. -/
theorem stereo_on_sphere (p : ℝ²) :
    let d : ℝ := p 0 ^ 2 + p 1 ^ 2 + 1
    let u : Fin 3 → ℝ := ![2 * p 0 / d, 2 * p 1 / d, (p 0 ^ 2 + p 1 ^ 2 - 1) / d]
    u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1 := by
  intro d u
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdne : d ≠ 0 := ne_of_gt hd
  constructor
  · dsimp only [u, d]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hdne]
    ring
  · dsimp only [u, d]
    simp only [Matrix.cons_val]
    rw [div_lt_one hd]
    linarith

/-- Explicit rational inverse of stereographic projection. -/
theorem stereo_recover (p : ℝ²) :
    let d : ℝ := p 0 ^ 2 + p 1 ^ 2 + 1
    let u : Fin 3 → ℝ := ![2 * p 0 / d, 2 * p 1 / d, (p 0 ^ 2 + p 1 ^ 2 - 1) / d]
    p 0 = u 0 / (1 - u 2) ∧ p 1 = u 1 / (1 - u 2) := by
  intro d u
  have hd : d ≠ 0 := ne_of_gt (by dsimp only [d]; positivity)
  have h1 : 1 - u 2 = 2 / d := by
    dsimp only [u, d]
    simp only [Matrix.cons_val]
    field_simp [hd]
    ring
  constructor
  · rw [h1]
    dsimp only [u, d]
    simp only [Matrix.cons_val_zero]
    field_simp [hd]
  · rw [h1]
    dsimp only [u, d]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hd]

/-- Global injectivity of stereographic projection on `ℝ²`. -/
theorem stereo_injective :
    Function.Injective (fun p : ℝ² =>
      (![2 * p 0 / (p 0 ^ 2 + p 1 ^ 2 + 1), 2 * p 1 / (p 0 ^ 2 + p 1 ^ 2 + 1),
        (p 0 ^ 2 + p 1 ^ 2 - 1) / (p 0 ^ 2 + p 1 ^ 2 + 1)] : Fin 3 → ℝ)) := by
  intro p q h
  dsimp only at h
  have hp := stereo_recover p
  have hq := stereo_recover q
  ext i
  fin_cases i
  · change p 0 = q 0; rw [hp.1, hq.1, h]
  · change p 1 = q 1; rw [hp.2, hq.2, h]

/-- Exact equivalence between planar linear incidence and North-Pole spherical circle incidence. -/
theorem stereo_line_iff_plane (n : Fin 3 → ℝ) (p : ℝ²) :
    let d : ℝ := p 0 ^ 2 + p 1 ^ 2 + 1
    let u : Fin 3 → ℝ := ![2 * p 0 / d, 2 * p 1 / d, (p 0 ^ 2 + p 1 ^ 2 - 1) / d]
    (n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) ↔ (n 0 * p 0 + n 1 * p 1 + n 2 = 0) := by
  intro d u
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdne : d ≠ 0 := ne_of_gt hd
  have halg : n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) =
      2 * (n 0 * p 0 + n 1 * p 1 + n 2) / d := by
    dsimp only [u, d]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hdne]
    ring
  rw [halg, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h hdne
  · intro h
    left
    linarith

/-- Any linear zero locus `n 0 * p 0 + n 1 * p 1 + n 2 = 0` with `n 0 ^ 2 + n 1 ^ 2 = 1`
is collinear. -/
lemma linear_zero_locus_collinear {n : Fin 3 → ℝ} (hnorm : n 0 ^ 2 + n 1 ^ 2 = 1) :
    Collinear ℝ {p : ℝ² | n 0 * p 0 + n 1 * p 1 + n 2 = 0} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  let p0 : ℝ² :=
    (-n 2 * n 0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
    (-n 2 * n 1) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
  let v : ℝ² :=
    (-n 1) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
    (n 0) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
  refine ⟨p0, v, ?_⟩
  intro p hp
  have hp' : n 0 * p 0 + n 1 * p 1 + n 2 = 0 := hp
  refine ⟨n 0 * p 1 - n 1 * p 0, ?_⟩
  ext i
  fin_cases i
  · simp only [p0, v, Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero]
    linear_combination -p 0 * hnorm + n 0 * hp'
  · simp only [p0, v, Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_add]
    linear_combination -p 1 * hnorm + n 1 * hp'

/-- Five-freeness of `S` implies no canonical North-Pole circle carries 5 points of `S.image σ`. -/
theorem stereo_five_free {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 = 1) :
    let σ : ℝ² → Fin 3 → ℝ := fun p =>
      ![2 * p 0 / (p 0 ^ 2 + p 1 ^ 2 + 1), 2 * p 1 / (p 0 ^ 2 + p 1 ^ 2 + 1),
        (p 0 ^ 2 + p 1 ^ 2 - 1) / (p 0 ^ 2 + p 1 ^ 2 + 1)]
    ((S.image σ).filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ≤ 4 := by
  intro σ
  let F : Finset ℝ² := S.filter (fun p => n 0 * p 0 + n 1 * p 1 + n 2 = 0)
  have heq : (S.image σ).filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) = F.image σ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_image, F]
    constructor
    · rintro ⟨⟨p, hpS, rfl⟩, hon⟩
      exact ⟨p, ⟨hpS, (stereo_line_iff_plane n p).mp hon⟩, rfl⟩
    · rintro ⟨p, ⟨hpS, hlin⟩, rfl⟩
      exact ⟨⟨p, hpS, rfl⟩, (stereo_line_iff_plane n p).mpr hlin⟩
  rw [heq, Finset.card_image_of_injective F stereo_injective]
  by_contra hgt
  have h5 : 5 ≤ F.card := by omega
  obtain ⟨B, hBF, hBcard⟩ := Finset.exists_subset_card_eq h5
  have hBcol : Collinear ℝ (B : Set ℝ²) :=
    (linear_zero_locus_collinear hn).subset (fun p hp => (Finset.mem_filter.mp (hBF hp)).2)
  exact hnc (B : Set ℝ²) (Finset.coe_subset.mpr (hBF.trans (Finset.filter_subset _ S)))
    B.finite_toSet (by simpa [Set.ncard_coe_finset] using hBcard) hBcol

/-- Every affine line `line[ℝ, p, q]` (`p ≠ q`) admits a unique canonical unit normal
`n : Fin 3 → ℝ` whose zero locus equals `line[ℝ, p, q]`. -/
theorem exists_unique_canon_plane_of_line {p q : ℝ²} (hpq : p ≠ q) :
    ∃! n : Fin 3 → ℝ, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
      ∀ x : ℝ², x ∈ line[ℝ, p, q] ↔ n 0 * x 0 + n 1 * x 1 + n 2 = 0 := by
  let dx : ℝ := q 0 - p 0
  let dy : ℝ := q 1 - p 1
  have hpos : 0 < dy ^ 2 + dx ^ 2 := by
    by_contra hle
    have h0 : dy = 0 ∧ dx = 0 := ⟨by nlinarith, by nlinarith⟩
    apply hpq
    ext i
    fin_cases i
    · exact (sub_eq_zero.mp h0.2).symm
    · exact (sub_eq_zero.mp h0.1).symm
  let r : ℝ := Real.sqrt (dy ^ 2 + dx ^ 2)
  have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
  have hrsq : r ^ 2 = dy ^ 2 + dx ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  let sgn : ℝ := if (0 < -dy ∨ (-dy = 0 ∧ 0 < dx)) then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by
    dsimp only [sgn]; split_ifs <;> norm_num
  let a : ℝ := sgn * (-dy) / r
  let b : ℝ := sgn * dx / r
  let c : ℝ := -(a * p 0 + b * p 1)
  let n0 : Fin 3 → ℝ := ![a, b, c]
  have hnorm : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b]
    have hrne : r ≠ 0 := ne_of_gt hrpos
    field_simp [hrne]
    linear_combination (dy ^ 2 + dx ^ 2) * hsgn_sq - hrsq
  have hcanon : n0 0 ^ 2 + n0 1 ^ 2 = 1 ∧ (0 < n0 0 ∨ (n0 0 = 0 ∧ 0 < n0 1)) := by
    refine ⟨hnorm, ?_⟩
    dsimp only [n0, a, b, sgn]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hcnd : 0 < -dy ∨ (-dy = 0 ∧ 0 < dx)
    · rw [if_pos hcnd]
      rcases hcnd with h1 | ⟨h1, h2⟩
      · left; exact div_pos (by linarith) hrpos
      · right; exact ⟨by simp [h1], div_pos (by linarith) hrpos⟩
    · rw [if_neg hcnd]
      push Not at hcnd
      by_cases hdy0 : dy = 0
      · have hdx_neg : dx < 0 := by
          have hdx_ne : dx ≠ 0 := by
            intro hdx0; rw [hdy0, hdx0] at hpos; norm_num at hpos
          have hle := hcnd.2 (by linarith)
          exact lt_of_le_of_ne hle hdx_ne
        right
        exact ⟨by simp [hdy0], div_pos (by linarith) hrpos⟩
      · have hdy_pos : 0 < dy := lt_of_le_of_ne (by linarith [hcnd.1]) (Ne.symm hdy0)
        left
        exact div_pos (by linarith) hrpos
  have hiff : ∀ x : ℝ², x ∈ line[ℝ, p, q] ↔ n0 0 * x 0 + n0 1 * x 1 + n0 2 = 0 := by
    intro x
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    have hlin : n0 0 * x 0 + n0 1 * x 1 + n0 2 =
        sgn * (dx * (x 1 - p 1) - dy * (x 0 - p 0)) / r := by
      dsimp only [n0, a, b, c]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ne_of_gt hrpos]
      ring
    rw [hlin, div_eq_zero_iff]
    have hsgn_ne : sgn ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
    constructor
    · rintro ⟨t, rfl⟩
      left
      have hx0 : AffineMap.lineMap p q t 0 - p 0 = t * dx := by
        simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, dx]
      have hx1 : AffineMap.lineMap p q t 1 - p 1 = t * dy := by
        simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, dy]
      rw [hx0, hx1]
      ring
    · rintro (hmul | hr0)
      · have hdet : dx * (x 1 - p 1) - dy * (x 0 - p 0) = 0 := (mul_eq_zero.mp hmul).resolve_left hsgn_ne
        refine ⟨(dx * (x 0 - p 0) + dy * (x 1 - p 1)) / (dy ^ 2 + dx ^ 2), ?_⟩
        have hden : dy ^ 2 + dx ^ 2 ≠ 0 := ne_of_gt hpos
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
          change ((dx * (x 0 - p 0) + dy * (x 1 - p 1)) / (dy ^ 2 + dx ^ 2)) * dx + p 0 = x 0
          field_simp [hden]
          linear_combination dy * hdet
        · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
          change ((dx * (x 0 - p 0) + dy * (x 1 - p 1)) / (dy ^ 2 + dx ^ 2)) * dy + p 1 = x 1
          field_simp [hden]
          linear_combination -dx * hdet
      · exact absurd hr0 (ne_of_gt hrpos)
  refine ⟨n0, ⟨hcanon, hiff⟩, ?_⟩
  intro m ⟨hm_canon, hm_iff⟩
  have hmp : m 0 * p 0 + m 1 * p 1 + m 2 = 0 := (hm_iff p).mp (left_mem_affineSpan_pair ℝ p q)
  have hmq : m 0 * q 0 + m 1 * q 1 + m 2 = 0 := (hm_iff q).mp (right_mem_affineSpan_pair ℝ p q)
  have hmd : m 0 * dx + m 1 * dy = 0 := by dsimp only [dx, dy]; linarith
  have hnd : n0 0 * dx + n0 1 * dy = 0 := by
    have hnp := (hiff p).mp (left_mem_affineSpan_pair ℝ p q)
    have hnq := (hiff q).mp (right_mem_affineSpan_pair ℝ p q)
    dsimp only [dx, dy]; linarith
  have hcross : m 0 * n0 1 - m 1 * n0 0 = 0 := by
    by_cases hdx0 : dx = 0
    · have hdy0 : dy ≠ 0 := by intro h; rw [hdx0, h] at hpos; norm_num at hpos
      have hm1 : m 1 = 0 := (mul_eq_zero.mp (by rw [hdx0, mul_zero, zero_add] at hmd; exact hmd)).resolve_right hdy0
      have hn1 : n0 1 = 0 := (mul_eq_zero.mp (by rw [hdx0, mul_zero, zero_add] at hnd; exact hnd)).resolve_right hdy0
      rw [hm1, hn1]; ring
    · have h1 : (m 0 * n0 1 - m 1 * n0 0) * dx = 0 := by
        linear_combination n0 1 * hmd - m 1 * hnd
      exact (mul_eq_zero.mp h1).resolve_right hdx0
  have hdot_sq : (m 0 * n0 0 + m 1 * n0 1) ^ 2 = 1 := by
    have h1 := hm_canon.1
    have h2 := hcanon.1
    linear_combination (n0 0 ^ 2 + n0 1 ^ 2) * h1 + h2 - (m 0 * n0 1 - m 1 * n0 0) * hcross
  have hdot_eq : m 0 * n0 0 + m 1 * n0 1 = 1 ∨ m 0 * n0 0 + m 1 * n0 1 = -1 := by
    have h : (m 0 * n0 0 + m 1 * n0 1 - 1) * (m 0 * n0 0 + m 1 * n0 1 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h with h1 | h1
    · left; linarith
    · right; linarith
  have hdot1 : m 0 * n0 0 + m 1 * n0 1 = 1 := by
    rcases hdot_eq with h1 | hneg
    · exact h1
    · exfalso
      have hm0_eq : m 0 = -n0 0 := by
        linear_combination n0 0 * hneg + n0 1 * hcross + m 0 * (1 - hcanon.1)
      have hm1_eq : m 1 = -n0 1 := by
        linear_combination n0 1 * hneg - n0 0 * hcross + m 1 * (1 - hcanon.1)
      rcases hm_canon.2 with hm0p | ⟨hm0z, hm1p⟩
      · rcases hcanon.2 with hn0p | ⟨hn0z, _⟩
        · linarith
        · linarith
      · rcases hcanon.2 with hn0p | ⟨_, hn1p⟩
        · linarith
        · linarith
  have he0 : m 0 = n0 0 := by
    linear_combination n0 0 * hdot1 + n0 1 * hcross + m 0 * (1 - hcanon.1)
  have he1 : m 1 = n0 1 := by
    linear_combination n0 1 * hdot1 - n0 0 * hcross + m 1 * (1 - hcanon.1)
  have he2 : m 2 = n0 2 := by
    have hnp := (hiff p).mp (left_mem_affineSpan_pair ℝ p q)
    rw [he0, he1] at hmp
    linarith
  ext i
  fin_cases i
  · exact he0
  · exact he1
  · exact he2

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

/-- Two distinct points on `S² \ {N}` determine at most one canonical North-Pole plane. -/
theorem north_plane_unique_of_two_sphere_pts {u v n1 n2 : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧ v 2 < 1) (huv : u ≠ v)
    (hn1 : n1 0 ^ 2 + n1 1 ^ 2 = 1 ∧ (0 < n1 0 ∨ (n1 0 = 0 ∧ 0 < n1 1)))
    (hn2 : n2 0 ^ 2 + n2 1 ^ 2 = 1 ∧ (0 < n2 0 ∨ (n2 0 = 0 ∧ 0 < n2 1)))
    (hu1 : n1 0 * u 0 + n1 1 * u 1 + n1 2 * (1 - u 2) = 0)
    (hv1 : n1 0 * v 0 + n1 1 * v 1 + n1 2 * (1 - v 2) = 0)
    (hu2 : n2 0 * u 0 + n2 1 * u 1 + n2 2 * (1 - u 2) = 0)
    (hv2 : n2 0 * v 0 + n2 1 * v 1 + n2 2 * (1 - v 2) = 0) : n1 = n2 := by
  let σ : ℝ² → Fin 3 → ℝ := fun x =>
    ![2 * x 0 / (x 0 ^ 2 + x 1 ^ 2 + 1), 2 * x 1 / (x 0 ^ 2 + x 1 ^ 2 + 1),
      (x 0 ^ 2 + x 1 ^ 2 - 1) / (x 0 ^ 2 + x 1 ^ 2 + 1)]
  let p : ℝ² :=
    (u 0 / (1 - u 2)) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
    (u 1 / (1 - u 2)) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
  let q : ℝ² :=
    (v 0 / (1 - v 2)) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
    (v 1 / (1 - v 2)) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
  have hst : ∀ (w : Fin 3 → ℝ) (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 ∧ w 2 < 1),
      σ ((w 0 / (1 - w 2)) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        (w 1 / (1 - w 2)) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)) = w := by
    intro w hw
    have h1 : 1 - w 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hw.2)
    have hnorm : w 0 ^ 2 + w 1 ^ 2 = 1 - w 2 ^ 2 := by linarith [hw.1]
    have hden : (w 0 / (1 - w 2)) ^ 2 + (w 1 / (1 - w 2)) ^ 2 + 1 = 2 / (1 - w 2) := by
      field_simp [h1]
      linear_combination hnorm
    ext i
    fin_cases i
    · change σ ((w 0 / (1 - w 2)) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        (w 1 / (1 - w 2)) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)) 0 = w 0
      simp only [σ, Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add]
      rw [hden]
      field_simp [h1]
    · change σ ((w 0 / (1 - w 2)) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        (w 1 / (1 - w 2)) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)) 1 = w 1
      simp only [σ, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.single_apply, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add]
      rw [hden]
      field_simp [h1]
    · change σ ((w 0 / (1 - w 2)) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        (w 1 / (1 - w 2)) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)) 2 = w 2
      simp only [σ, Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add]
      rw [hden]
      have hnum : (w 0 / (1 - w 2)) ^ 2 + (w 1 / (1 - w 2)) ^ 2 - 1 = 2 * w 2 / (1 - w 2) := by
        field_simp [h1]
        linear_combination hnorm
      rw [hnum]
      field_simp [h1]
  have hsp : σ p = u := hst u hu
  have hsq : σ q = v := hst v hv
  have hpq : p ≠ q := fun h => huv (by rw [← hsp, ← hsq, h])
  obtain ⟨n0, _, huniq⟩ := exists_unique_canon_plane_of_line hpq
  have hiff_of : ∀ (m : Fin 3 → ℝ), (m 0 ^ 2 + m 1 ^ 2 = 1 ∧ (0 < m 0 ∨ (m 0 = 0 ∧ 0 < m 1))) →
      m 0 * u 0 + m 1 * u 1 + m 2 * (1 - u 2) = 0 →
      m 0 * v 0 + m 1 * v 1 + m 2 * (1 - v 2) = 0 →
      ∀ x : ℝ², x ∈ line[ℝ, p, q] ↔ m 0 * x 0 + m 1 * x 1 + m 2 = 0 := by
    intro m hm hmu hmv x
    dsimp only [σ] at hsp hsq
    have hmp : m 0 * p 0 + m 1 * p 1 + m 2 = 0 := (stereo_line_iff_plane m p).mp (by rwa [hsp])
    have hmq : m 0 * q 0 + m 1 * q 1 + m 2 = 0 := (stereo_line_iff_plane m q).mp (by rwa [hsq])
    constructor
    · intro hx
      obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      linear_combination (1 - t) * hmp + t * hmq
    · intro hmx
      have hcol : Collinear ℝ ({p, q, x} : Set ℝ²) := by
        refine (linear_zero_locus_collinear hm.1).subset ?_
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      rw [collinear_iff_of_mem (Set.mem_insert p _)] at hcol
      obtain ⟨w, hw⟩ := hcol
      obtain ⟨tq, htq⟩ := hw q (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      obtain ⟨tx, htx⟩ := hw x (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have htq0 : tq ≠ 0 := by
        intro h0; rw [h0, zero_smul, zero_vadd] at htq; exact hpq htq.symm
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨tx / tq, ?_⟩
      rw [AffineMap.lineMap_apply, htq, htx, vadd_vsub, smul_smul, div_mul_cancel₀ _ htq0]
  have e1 : n1 = n0 := huniq n1 ⟨hn1, hiff_of n1 hn1 hu1 hv1⟩
  have e2 : n2 = n0 := huniq n2 ⟨hn2, hiff_of n2 hn2 hu2 hv2⟩
  exact e1.trans e2.symm

/-- Main reduction: spherical North-Pole circle core extraction (`H1`) and sparsity (`H2`)
imply Erdős Problem 101. -/
theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro h1 h2
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨η, hη, N1, hcore⟩ := h1 ε hε
  obtain ⟨N2, hsparse⟩ := h2 η hη
  let N0 : ℕ := max N1 (⌈(N2 : ℝ) / η⌉₊ + 1)
  filter_upwards [eventually_ge_atTop N0] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    apply csSup_le'
    rintro b ⟨S, hcard, hfin, hS, rfl⟩
    let T : Finset ℝ² := hfin.toFinset
    have he : (T : Set ℝ²) = S := hfin.coe_toFinset
    have hTcard : T.card = n := (Set.ncard_eq_toFinset_card S hfin).symm.trans hcard
    have hTnc : NonCollinearFor 5 (T : Set ℝ²) := he.symm ▸ hS
    apply Nat.le_floor
    by_contra hgt
    push Not at hgt
    let σ : ℝ² → Fin 3 → ℝ := fun p =>
      ![2 * p 0 / (p 0 ^ 2 + p 1 ^ 2 + 1), 2 * p 1 / (p 0 ^ 2 + p 1 ^ 2 + 1),
        (p 0 ^ 2 + p 1 ^ 2 - 1) / (p 0 ^ 2 + p 1 ^ 2 + 1)]
    let Lfin : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite T).toFinset
    have hLfin_card : Lfin.card = (linesWithPointsFor 4 S).ncard := by
      rw [← he, ← Set.ncard_coe_finset]
      congr 1
      exact (four_lines_finite T).coe_toFinset
    let planeOf (L : AffineSubspace ℝ ℝ²) : Fin 3 → ℝ :=
      if hL : ∃ p q : ℝ², p ≠ q ∧ L = line[ℝ, p, q] then
        (exists_unique_canon_plane_of_line hL.choose_spec.choose_spec.1).choose
      else 0
    have hplane_spec : ∀ L ∈ Lfin,
        (planeOf L 0 ^ 2 + planeOf L 1 ^ 2 = 1 ∧ (0 < planeOf L 0 ∨ (planeOf L 0 = 0 ∧ 0 < planeOf L 1))) ∧
        ∀ x : ℝ², x ∈ L ↔ planeOf L 0 * x 0 + planeOf L 1 * x 1 + planeOf L 2 = 0 := by
      intro L hL
      have hL4 : L ∈ linesWithPointsFor 4 (T : Set ℝ²) := (four_lines_finite T).mem_toFinset.mp hL
      have hex : ∃ p q : ℝ², p ≠ q ∧ L = line[ℝ, p, q] := by
        obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL4
        exact ⟨p, q, hpq, rfl⟩
      dsimp only [planeOf]
      rw [dif_pos hex]
      have hspec := (exists_unique_canon_plane_of_line hex.choose_spec.choose_spec.1).choose_spec.1
      have hLeq : L = line[ℝ, hex.choose, hex.choose_spec.choose] := hex.choose_spec.choose_spec.2
      refine ⟨hspec.1, fun x => ?_⟩
      simpa [← hLeq] using hspec.2 x
    have hplane_inj : Set.InjOn planeOf (Lfin : Set (AffineSubspace ℝ ℝ²)) := by
      intro L1 hL1 L2 hL2 heq
      ext x
      rw [(hplane_spec L1 hL1).2 x, (hplane_spec L2 hL2).2 x, heq]
    let U : Finset (Fin 3 → ℝ) := T.image σ
    let C : Finset (Fin 3 → ℝ) := Lfin.image planeOf
    have hUcard : U.card = n := (Finset.card_image_of_injective T stereo_injective).trans hTcard
    have hCcard : C.card = (linesWithPointsFor 4 S).ncard :=
      (Finset.card_image_of_injOn hplane_inj).trans hLfin_card
    have hUsphere : ∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1 := by
      intro u hu
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu
      exact stereo_on_sphere p
    have hU5 : ∀ m : Fin 3 → ℝ, (m 0 ^ 2 + m 1 ^ 2 = 1 ∧ (0 < m 0 ∨ (m 0 = 0 ∧ 0 < m 1))) →
        (U.filter (fun u => m 0 * u 0 + m 1 * u 1 + m 2 * (1 - u 2) = 0)).card ≤ 4 :=
      fun m hm => stereo_five_free hTnc m hm.1
    have hC4 : ∀ m ∈ C, (m 0 ^ 2 + m 1 ^ 2 = 1 ∧ (0 < m 0 ∨ (m 0 = 0 ∧ 0 < m 1))) ∧
        (U.filter (fun u => m 0 * u 0 + m 1 * u 1 + m 2 * (1 - u 2) = 0)).card = 4 := by
      intro m hm
      obtain ⟨L, hLL, rfl⟩ := Finset.mem_image.mp hm
      have hspec := hplane_spec L hLL
      refine ⟨hspec.1, ?_⟩
      have hL4 : L ∈ linesWithPointsFor 4 (T : Set ℝ²) := (four_lines_finite T).mem_toFinset.mp hLL
      have hfilter_eq : U.filter (fun u => planeOf L 0 * u 0 + planeOf L 1 * u 1 + planeOf L 2 * (1 - u 2) = 0) =
          (T.filter (fun p => p ∈ L)).image σ := by
        ext u
        simp only [U, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨p, hpT, rfl⟩, hon⟩
          exact ⟨p, ⟨hpT, (hspec.2 p).mpr ((stereo_line_iff_plane (planeOf L) p).mp hon)⟩, rfl⟩
        · rintro ⟨p, ⟨hpT, hpL⟩, rfl⟩
          exact ⟨⟨p, hpT, rfl⟩, (stereo_line_iff_plane (planeOf L) p).mpr ((hspec.2 p).mp hpL)⟩
      rw [hfilter_eq, Finset.card_image_of_injective _ stereo_injective]
      have hset_eq : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
        ext p; simp [and_comm]
      rw [← Set.ncard_coe_finset, hset_eq]
      exact hL4.2
    have hCge : ε * (U.card : ℝ) ^ 2 ≤ (C.card : ℝ) := by
      rw [hUcard, hCcard]
      exact le_of_lt hgt
    have hUN1 : N1 ≤ U.card := by rw [hUcard]; exact (le_max_left _ _).trans hn
    obtain ⟨U', C', hU'U, _hC'C, hU'ge, hC'ge, hC'4, hU'deg⟩ :=
      hcore U C hUN1 hUsphere hU5 hC4 hCge
    have hU'sphere : ∀ u ∈ U', u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1 :=
      fun u hu => hUsphere u (hU'U hu)
    have hU'5 : ∀ m : Fin 3 → ℝ, (m 0 ^ 2 + m 1 ^ 2 = 1 ∧ (0 < m 0 ∨ (m 0 = 0 ∧ 0 < m 1))) →
        (U'.filter (fun u => m 0 * u 0 + m 1 * u 1 + m 2 * (1 - u 2) = 0)).card ≤ 4 := by
      intro m hm
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hU'U)).trans (hU5 m hm)
    have hU'N2 : N2 ≤ U'.card := by
      have hN2real : (N2 : ℝ) / η ≤ (U.card : ℝ) := by
        have h1 : (⌈(N2 : ℝ) / η⌉₊ : ℝ) ≤ (U.card : ℝ) := by
          have : ⌈(N2 : ℝ) / η⌉₊ ≤ U.card := by
            rw [hUcard]
            have := (le_max_right N1 (⌈(N2 : ℝ) / η⌉₊ + 1)).trans hn
            omega
          exact_mod_cast this
        exact (Nat.le_ceil _).trans h1
      have hmul : (N2 : ℝ) ≤ η * (U.card : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hN2real (le_of_lt hη)
        have heq : η * ((N2 : ℝ) / η) = (N2 : ℝ) := by field_simp [ne_of_gt hη]
        linarith
      have hleR : (N2 : ℝ) ≤ (U'.card : ℝ) := hmul.trans hU'ge
      exact_mod_cast hleR
    have hlt := hsparse U' C' hU'N2 hU'sphere hU'5 hC'4 hU'deg
    exact hlt.not_ge hC'ge
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R10
