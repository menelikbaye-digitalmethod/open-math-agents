import OMAStatements.S_mo_475220

namespace OMA.P_mo_475220

open EuclideanGeometry

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma inner_eq_coords (x y : Plane) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_eq_coords (x : Plane) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coords]
  ring

private lemma plane_ext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma inner_lt_one_of_unit_ne {x y : Plane}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    inner ℝ x y < 1 := by
  have hpos : 0 < ‖x - y‖ ^ 2 := by
    have : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  have hexp : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y x]
    ring
  rw [hx, hy] at hexp
  linarith

private lemma inner_eq_of_wbtw {X Y Z W : Plane} {c : ℝ}
    (hX : inner ℝ X W = c) (hZ : inner ℝ Z W = c) (hY : Wbtw ℝ X Y Z) :
    inner ℝ Y W = c := by
  rcases hY.mem_segment with ⟨a, b, _, _, hab, hcomb⟩
  rw [← hcomb, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real, hX, hZ]
  linear_combination c * hab

private lemma inner_eq_of_mem_line {X Y Z W : Plane} {c : ℝ}
    (hX : inner ℝ X W = c) (hY : inner ℝ Y W = c) (hZ : Z ∈ line[ℝ, X, Y]) :
    inner ℝ Z W = c := by
  let S : AffineSubspace ℝ Plane :=
    { carrier := {P | inner ℝ P W = c}
      smul_vsub_vadd_mem' := fun r p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
        show inner ℝ (r • (p₁ - p₂) + p₃) W = c
        rw [inner_add_left, inner_smul_left, inner_sub_left]
        simp only [RCLike.conj_to_real]
        rw [hp₁, hp₂, hp₃]
        ring }
  have hle : line[ℝ, X, Y] ≤ S := by
    rw [affineSpan_le]
    intro p hp
    rcases hp with rfl | rfl
    · exact hX
    · exact hY
  exact hle hZ

/-- Pure real algebraic core of the denominator inequality. -/
private lemma real_den_ineq {c s w₁ w₂ b₁ b₂ : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hb : b₁ ^ 2 + b₂ ^ 2 = 1) (hw : w₁ ^ 2 + w₂ ^ 2 = 1) :
    ((c * w₁ - s * w₂) * b₁ + (c * w₂ + s * w₁) * b₂) *
      ((c * w₁ + s * w₂) * b₁ - (c * w₂ - s * w₁) * b₂) ≤ w₁ ^ 2 := by
  have hid : w₁ ^ 2 - ((c * w₁ - s * w₂) * b₁ + (c * w₂ + s * w₁) * b₂) *
      ((c * w₁ + s * w₂) * b₁ - (c * w₂ - s * w₁) * b₂) =
      (c * b₂ - s * b₁) ^ 2 * (w₁ ^ 2 + w₂ ^ 2) +
      w₁ ^ 2 * (1 - (c ^ 2 + s ^ 2) * (b₁ ^ 2 + b₂ ^ 2)) := by ring
  rw [hcs, hb, hw] at hid
  nlinarith [sq_nonneg (c * b₂ - s * b₁)]

/-- Pure real algebraic core of the numerator identity. -/
private lemma real_num_eq {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ ^ 2 + a₂ ^ 2 = 1) (hb : b₁ ^ 2 + b₂ ^ 2 = 1) :
    (1 - (a₁ * b₁ + a₂ * b₂)) * (1 - (a₁ * b₁ + a₂ * (-b₂))) = (b₁ - a₁) ^ 2 := by
  have h1 : a₂ ^ 2 = 1 - a₁ ^ 2 := by linarith
  have h2 : b₂ ^ 2 = 1 - b₁ ^ 2 := by linarith
  nlinarith

private lemma real_ortho_sq {c s w₁ w₂ : ℝ} (hw : w₁ ^ 2 + w₂ ^ 2 = 1)
    (h1 : (c * w₁ - s * w₂) ^ 2 + (c * w₂ + s * w₁) ^ 2 = 1) :
    c ^ 2 + s ^ 2 = 1 := by
  linear_combination h1 - (c ^ 2 + s ^ 2) * hw

private lemma real_ortho_dot {c s s' w₁ w₂ d : ℝ} (hw : w₁ ^ 2 + w₂ ^ 2 = 1)
    (h1 : (c * w₁ - s * w₂) * (c * w₁ - s' * w₂) + (c * w₂ + s * w₁) * (c * w₂ + s' * w₁) = d) :
    c ^ 2 + s * s' = d := by
  linear_combination h1 - (c ^ 2 + s * s') * hw

private lemma real_amgm_step {x l a b : ℝ} (hx : 0 ≤ x) (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    (hprod : x ^ 2 ≤ l ^ 2 * (a * b)) :
    2 * x ≤ l * (a + b) := by
  have hsq : (2 * x) ^ 2 ≤ (l * (a + b)) ^ 2 := by
    nlinarith [sq_nonneg (l * (a - b))]
  have hpos : 0 ≤ l * (a + b) := by positivity
  nlinarith

/-- Any point in `interior (convexHull ℝ {A, B, C})` is a strict convex combination of `A, B, C`. -/
private lemma exists_strict_convex_comb {A B C P : Plane}
    (hind : AffineIndependent ℝ ![A, B, C])
    (hP : P ∈ interior (convexHull ℝ ({A, B, C} : Set Plane))) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
      a • A + b • B + c • C = P := by
  have hmem : P ∈ convexHull ℝ ({A, B, C} : Set Plane) := interior_subset hP
  have hmem' : P ∈ convexHull ℝ (Set.range ![A, B, C]) := by
    convert hmem using 2
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  rw [convexHull_range_eq_exists_affineCombination] at hmem'
  rcases hmem' with ⟨s, w, hw0, hw1, hcomb⟩
  let v : Fin 3 → ℝ := fun i => if i ∈ s then w i else 0
  have hv0 : ∀ i, 0 ≤ v i := fun i => by
    dsimp [v]; split_ifs with hi
    · exact hw0 i hi
    · exact le_rfl
  have hv1 : v 0 + v 1 + v 2 = 1 := by
    have : ∑ i : Fin 3, v i = 1 := by
      rw [← hw1]
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp [v, hi]
      · intro i _ hi
        simp [v, hi]
    simpa [Fin.sum_univ_three, add_assoc] using this
  have hPeq : v 0 • A + v 1 • B + v 2 • C = P := by
    have hsum : ∑ i : Fin 3, v i • (![A, B, C] i) = P := by
      rw [← hcomb, Finset.affineCombination_eq_linear_combination s ![A, B, C] w hw1]
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp [v, hi]
      · intro i _ hi
        simp [v, hi]
    simpa [Fin.sum_univ_three, add_assoc] using hsum
  have hpos_of : ∀ (X Y Z : Plane) (tX tY tZ : ℝ),
      AffineIndependent ℝ ![X, Y, Z] →
      P ∈ interior (convexHull ℝ ({X, Y, Z} : Set Plane)) →
      0 ≤ tX → 0 ≤ tY → 0 ≤ tZ → tX + tY + tZ = 1 →
      tX • X + tY • Y + tZ • Z = P → 0 < tX := by
    intro X Y Z tX tY tZ hind' hPint htX htY htZ hsum hlin
    rcases lt_or_eq_of_le htX with hlt | heq
    · exact hlt
    · exfalso
      have hYZ : Y ≠ Z := by
        intro h
        have := hind'.injective (show (![X, Y, Z] : Fin 3 → Plane) 1 = ![X, Y, Z] 2 by simpa using h)
        exact absurd this (by decide)
      let d : Plane := Y - Z
      let n : Plane := WithLp.toLp 2 ![-d 1, d 0]
      have hd0_val : d 0 = Y 0 - Z 0 := rfl
      have hd1_val : d 1 = Y 1 - Z 1 := rfl
      have hn_ne : n ≠ 0 := by
        intro h0
        apply hYZ
        have h1 : n 1 = 0 := by rw [h0]; rfl
        have h2 : n 0 = 0 := by rw [h0]; rfl
        have hd0 : d 0 = 0 := by simpa [n] using h1
        have hd1 : d 1 = 0 := by
          have : -d 1 = 0 := by simpa [n] using h2
          linarith
        exact plane_ext (by linarith) (by linarith)
      have hYZ_n : inner ℝ Y n = inner ℝ Z n := by
        have h1 : inner ℝ (Y - Z) n = 0 := by
          rw [inner_eq_coords]; simp [n, d]; ring
        rw [inner_sub_left] at h1
        linarith
      have hXY_ne : inner ℝ X n ≠ inner ℝ Y n := by
        intro hEq
        have h1 : (X 0 - Z 0) * (-d 1) + (X 1 - Z 1) * d 0 = 0 := by
          have : inner ℝ (X - Z) n = 0 := by
            rw [inner_sub_left]; linarith
          rw [inner_eq_coords] at this
          simpa [n] using this
        have hnot_dep : ∀ (α β : ℝ), (α ≠ 0 ∨ β ≠ 0) →
            α • (X - Z) + β • (Y - Z) ≠ 0 := by
          intro α β hne h0
          rw [affineIndependent_iff_of_fintype] at hind'
          let ww : Fin 3 → ℝ := ![α, β, -(α + β)]
          have hww0 : ∑ i, ww i = 0 := by simp [Fin.sum_univ_three, ww]
          have hww1 : Finset.univ.weightedVSub ![X, Y, Z] ww = 0 := by
            rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hww0 Z]
            simp [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three, ww, vsub_eq_sub, h0]
          have hzero := hind' ww hww0 hww1
          rcases hne with hα | hβ
          · exact hα (by simpa [ww] using hzero 0)
          · exact hβ (by simpa [ww] using hzero 1)
        by_cases hd0 : d 0 = 0
        · have hd1 : d 1 ≠ 0 := by
            intro hd1; apply hYZ
            exact plane_ext (by linarith) (by linarith)
          apply hnot_dep (d 1) (-(X 1 - Z 1)) (Or.inl hd1)
          apply plane_ext
          · change d 1 * (X 0 - Z 0) + -(X 1 - Z 1) * (Y 0 - Z 0) = 0
            rw [← hd0_val]
            rw [hd0] at h1 ⊢
            linarith
          · change d 1 * (X 1 - Z 1) + -(X 1 - Z 1) * (Y 1 - Z 1) = 0
            rw [← hd1_val]; ring
        · apply hnot_dep (d 0) (-(X 0 - Z 0)) (Or.inl hd0)
          apply plane_ext
          · change d 0 * (X 0 - Z 0) + -(X 0 - Z 0) * (Y 0 - Z 0) = 0
            rw [← hd0_val]; ring
          · change d 0 * (X 1 - Z 1) + -(X 0 - Z 0) * (Y 1 - Z 1) = 0
            rw [← hd1_val]; linarith
      have hPn : inner ℝ P n = inner ℝ Y n := by
        rw [← hlin, ← heq, zero_smul, zero_add, inner_add_left, inner_smul_left, inner_smul_left]
        simp only [RCLike.conj_to_real, ← hYZ_n]
        have : tY + tZ = 1 := by linarith
        linear_combination (inner ℝ Y n) * this
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hPint
      rcases hPint with ⟨ε, hε, hball⟩
      let sgn : ℝ := if inner ℝ X n < inner ℝ Y n then 1 else -1
      let Q : Plane := P + (sgn * (ε / (2 * ‖n‖))) • n
      have hQmem : Q ∈ convexHull ℝ ({X, Y, Z} : Set Plane) := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have : Q - P = (sgn * (ε / (2 * ‖n‖))) • n := by simp [Q]
        rw [this, norm_smul, Real.norm_eq_abs, abs_mul]
        have hsgn : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
        have hn_pos' : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
        rw [hsgn, one_mul, abs_of_pos (div_pos hε (by positivity))]
        have : ε / (2 * ‖n‖) * ‖n‖ = ε / 2 := by field_simp
        rw [this]; linarith
      have hside : ∀ R ∈ convexHull ℝ ({X, Y, Z} : Set Plane),
          sgn * (inner ℝ R n - inner ℝ Y n) ≤ 0 := by
        have hconv : Convex ℝ {R : Plane | sgn * (inner ℝ R n - inner ℝ Y n) ≤ 0} := by
          intro R₁ hR₁ R₂ hR₂ a b ha hb hab
          show sgn * (inner ℝ (a • R₁ + b • R₂) n - inner ℝ Y n) ≤ 0
          rw [inner_add_left, inner_smul_left, inner_smul_left]
          simp only [RCLike.conj_to_real]
          have h1 : sgn * (inner ℝ R₁ n - inner ℝ Y n) ≤ 0 := hR₁
          have h2 : sgn * (inner ℝ R₂ n - inner ℝ Y n) ≤ 0 := hR₂
          have hdecomp : sgn * (a * inner ℝ R₁ n + b * inner ℝ R₂ n - inner ℝ Y n) =
              a * (sgn * (inner ℝ R₁ n - inner ℝ Y n)) +
              b * (sgn * (inner ℝ R₂ n - inner ℝ Y n)) := by
            linear_combination sgn * inner ℝ Y n * hab
          rw [hdecomp]
          nlinarith
        have hsub : ({X, Y, Z} : Set Plane) ⊆ {R | sgn * (inner ℝ R n - inner ℝ Y n) ≤ 0} := by
          intro R hR
          rcases hR with hR | hR | hR
          · rw [hR]
            show sgn * (inner ℝ X n - inner ℝ Y n) ≤ 0
            dsimp [sgn]; split_ifs with hlt
            · linarith
            · have : inner ℝ Y n < inner ℝ X n := lt_of_le_of_ne (not_lt.mp hlt) hXY_ne.symm
              linarith
          · rw [hR]; show sgn * (inner ℝ Y n - inner ℝ Y n) ≤ 0; simp
          · rw [hR]; show sgn * (inner ℝ Z n - inner ℝ Y n) ≤ 0; rw [hYZ_n]; simp
        exact convexHull_min hsub hconv
      have hle0 := hside Q hQmem
      have hgt0 : 0 < sgn * (inner ℝ Q n - inner ℝ Y n) := by
        have hQn : inner ℝ Q n - inner ℝ Y n = sgn * (ε / (2 * ‖n‖)) * ‖n‖ ^ 2 := by
          simp only [Q, inner_add_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, hPn]
          ring
        rw [hQn]
        have hsgn2 : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
        have hn_pos' : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
        have : sgn * (sgn * (ε / (2 * ‖n‖)) * ‖n‖ ^ 2) = ε * ‖n‖ / 2 := by
          calc sgn * (sgn * (ε / (2 * ‖n‖)) * ‖n‖ ^ 2)
              = (sgn * sgn) * (ε / (2 * ‖n‖) * ‖n‖ ^ 2) := by ring
            _ = 1 * (ε / (2 * ‖n‖) * ‖n‖ ^ 2) := by rw [hsgn2]
            _ = ε * ‖n‖ / 2 := by field_simp
        rw [this]; positivity
      linarith
  have ha : 0 < v 0 := hpos_of A B C (v 0) (v 1) (v 2) hind hP (hv0 0) (hv0 1) (hv0 2) hv1 hPeq
  have hb : 0 < v 1 := by
    have hindB : AffineIndependent ℝ ![B, C, A] := by
      let e : Fin 3 ≃ Fin 3 :=
        { toFun := ![1, 2, 0]
          invFun := ![2, 0, 1]
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun i => by fin_cases i <;> rfl }
      have hcomp : ![B, C, A] = ![A, B, C] ∘ e := by
        funext i; fin_cases i <;> rfl
      rw [hcomp]
      exact hind.comp_embedding e.toEmbedding
    have hset : ({B, C, A} : Set Plane) = {A, B, C} := by ext x; simp; tauto
    exact hpos_of B C A (v 1) (v 2) (v 0) hindB (hset ▸ hP) (hv0 1) (hv0 2) (hv0 0)
      (by linarith) (by rw [← hPeq]; abel)
  have hc : 0 < v 2 := by
    have hindC : AffineIndependent ℝ ![C, A, B] := by
      let e : Fin 3 ≃ Fin 3 :=
        { toFun := ![2, 0, 1]
          invFun := ![1, 2, 0]
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun i => by fin_cases i <;> rfl }
      have hcomp : ![C, A, B] = ![A, B, C] ∘ e := by
        funext i; fin_cases i <;> rfl
      rw [hcomp]
      exact hind.comp_embedding e.toEmbedding
    have hset : ({C, A, B} : Set Plane) = {A, B, C} := by ext x; simp; tauto
    exact hpos_of C A B (v 2) (v 0) (v 1) hindC (hset ▸ hP) (hv0 2) (hv0 0) (hv0 1)
      (by linarith) (by rw [← hPeq]; abel)
  exact ⟨v 0, v 1, v 2, ha, hb, hc, hv1, hPeq⟩

/-- Core vertex inequality (normalized circumcircle `‖A‖ = ‖B‖ = ‖C‖ = 1`). -/
private lemma vertex_ineq
    {A B C P B' C' A'' : Plane} {lA lB lC : ℝ}
    (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hlA : 0 < lA) (hlB : 0 < lB) (hlC : 0 < lC) (hlsum : lA + lB + lC = 1)
    (hP : lA • A + lB • B + lC • C = P)
    (hB' : inner ℝ B' B = 1) (hC' : inner ℝ C' C = 1)
    (hA'' : A'' ∈ line[ℝ, B, C])
    (hA_not_line : A ∉ line[ℝ, B, C])
    (hbis1 : ∠ B' P A'' = ∠ B' P C' / 2)
    (hbis2 : ∠ A'' P C' = ∠ B' P C' / 2) :
    let uB := (‖B' - P‖)⁻¹ • (B' - P)
    let uC := (‖C' - P‖)⁻¹ • (C' - P)
    2 * ‖A'' - P‖ ≤ lA * ((1 - inner ℝ A B) / inner ℝ uB B + (1 - inner ℝ A C) / inner ℝ uC C) := by
  intro uB uC
  have hBC_norm : 0 < ‖B - C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBC)
  let e₂ : Plane := (‖B - C‖)⁻¹ • (B - C)
  let e₁ : Plane := WithLp.toLp 2 ![e₂ 1, -e₂ 0]
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hBC_norm), inv_mul_cancel₀ hBC_norm.ne']
  have he₂_sq : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by
    have := norm_sq_eq_coords e₂; rw [he₂_norm] at this; linarith
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    simp [e₁]; linarith
  have he₁_norm : ‖e₁‖ = 1 := by
    have h1 := norm_sq_eq_coords e₁
    rw [he₁_sq] at h1
    nlinarith [norm_nonneg e₁]
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by
    rw [inner_eq_coords]; simp [e₁]; ring
  have hcoord_inner : ∀ x y : Plane,
      inner ℝ x y = inner ℝ x e₁ * inner ℝ y e₁ + inner ℝ x e₂ * inner ℝ y e₂ := by
    intro x y
    rw [inner_eq_coords, inner_eq_coords, inner_eq_coords, inner_eq_coords, inner_eq_coords]
    have h0 : e₁ 0 = e₂ 1 := rfl
    have h1 : e₁ 1 = -e₂ 0 := rfl
    rw [h0, h1]
    linear_combination (x 0 * y 0 + x 1 * y 1) * he₂_sq.symm
  have hcoord_sq : ∀ x : Plane,
      ‖x‖ ^ 2 = inner ℝ x e₁ ^ 2 + inner ℝ x e₂ ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq, hcoord_inner x x]; ring
  have hCe₁ : inner ℝ C e₁ = inner ℝ B e₁ := by
    have h1 : inner ℝ (B - C) e₁ = 0 := by
      have : B - C = ‖B - C‖ • e₂ := by
        simp [e₂, smul_smul, mul_inv_cancel₀ hBC_norm.ne']
      rw [this, inner_smul_left, real_inner_comm, he₁₂]; simp
    rw [inner_sub_left] at h1; linarith
  have hCe₂ : inner ℝ C e₂ = -inner ℝ B e₂ := by
    have h1 : inner ℝ (B + C) (B - C) = 0 := by
      rw [inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm C B, hB, hC]
      ring
    have h2 : inner ℝ (B + C) e₂ = 0 := by
      simp only [e₂, inner_smul_right, h1, mul_zero]
    rw [inner_add_left] at h2; linarith
  have ha_sq : inner ℝ A e₁ ^ 2 + inner ℝ A e₂ ^ 2 = 1 := by
    have := hcoord_sq A; rw [hA] at this; linarith
  have hb_sq : inner ℝ B e₁ ^ 2 + inner ℝ B e₂ ^ 2 = 1 := by
    have := hcoord_sq B; rw [hB] at this; linarith
  have hA''e₁ : inner ℝ A'' e₁ = inner ℝ B e₁ :=
    inner_eq_of_mem_line rfl hCe₁ hA''
  have ha₁_ne_b₁ : inner ℝ A e₁ ≠ inner ℝ B e₁ := by
    intro heq
    apply hA_not_line
    have hb₂_ne : inner ℝ B e₂ ≠ 0 := by
      intro hb20
      apply hBC
      have hnorm : ‖B - C‖ ^ 2 = 0 := by
        rw [hcoord_sq (B - C), inner_sub_left, inner_sub_left, hCe₁, hCe₂]
        rw [hb20]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    let t : ℝ := (inner ℝ A e₂ + inner ℝ B e₂) / (2 * inner ℝ B e₂)
    have hA_eq : A = AffineMap.lineMap C B t := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      suffices h0 : ‖A - (t • (B - C) + C)‖ ^ 2 = 0 by
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      rw [hcoord_sq]
      have h1 : inner ℝ (A - (t • (B - C) + C)) e₁ = 0 := by
        rw [inner_sub_left, inner_add_left, inner_smul_left, inner_sub_left]
        simp only [RCLike.conj_to_real, hCe₁]
        linarith
      have h2 : inner ℝ (A - (t • (B - C) + C)) e₂ = 0 := by
        rw [inner_sub_left, inner_add_left, inner_smul_left, inner_sub_left]
        simp only [RCLike.conj_to_real, hCe₂]
        have ht : t * (inner ℝ B e₂ - -inner ℝ B e₂) = inner ℝ A e₂ + inner ℝ B e₂ := by
          have : inner ℝ B e₂ - -inner ℝ B e₂ = 2 * inner ℝ B e₂ := by ring
          rw [this]
          exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hb₂_ne)
        linarith
      rw [h1, h2]; ring
    rw [hA_eq]
    exact AffineMap.lineMap_mem t (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
  have hA''Pe₁ : inner ℝ (A'' - P) e₁ = lA * (inner ℝ B e₁ - inner ℝ A e₁) := by
    rw [inner_sub_left, hA''e₁, ← hP, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real, hCe₁]
    linear_combination -inner ℝ B e₁ * hlsum
  have hA''P_ne : A'' - P ≠ 0 := by
    intro h0
    have : inner ℝ (A'' - P) e₁ = 0 := by rw [h0, inner_zero_left]
    rw [hA''Pe₁] at this
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact ha₁_ne_b₁ (by linarith)
  have hA''P_pos : 0 < ‖A'' - P‖ := norm_pos_iff.mpr hA''P_ne
  have hPB_lt : inner ℝ P B < 1 := by
    have hAB_lt : inner ℝ A B < 1 := inner_lt_one_of_unit_ne hA hB hAB
    have hCB_lt : inner ℝ C B < 1 := inner_lt_one_of_unit_ne hC hB hBC.symm
    have hBB : inner ℝ B B = 1 := by rw [real_inner_self_eq_norm_sq, hB]; norm_num
    rw [← hP, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real, hBB]
    nlinarith
  have hPC_lt : inner ℝ P C < 1 := by
    have hAC_lt : inner ℝ A C < 1 := inner_lt_one_of_unit_ne hA hC hAC
    have hBC_lt : inner ℝ B C < 1 := inner_lt_one_of_unit_ne hB hC hBC
    have hCC : inner ℝ C C = 1 := by rw [real_inner_self_eq_norm_sq, hC]; norm_num
    rw [← hP, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real, hCC]
    nlinarith
  have hB'P_pos : 0 < ‖B' - P‖ := by
    apply norm_pos_iff.mpr
    intro h0
    have : inner ℝ (B' - P) B = 0 := by rw [h0, inner_zero_left]
    rw [inner_sub_left, hB'] at this
    linarith
  have hC'P_pos : 0 < ‖C' - P‖ := by
    apply norm_pos_iff.mpr
    intro h0
    have : inner ℝ (C' - P) C = 0 := by rw [h0, inner_zero_left]
    rw [inner_sub_left, hC'] at this
    linarith
  have huB_B_pos : 0 < inner ℝ uB B := by
    simp only [uB, inner_smul_left, RCLike.conj_to_real, inner_sub_left, hB']
    exact mul_pos (inv_pos.mpr hB'P_pos) (by linarith)
  have huC_C_pos : 0 < inner ℝ uC C := by
    simp only [uC, inner_smul_left, RCLike.conj_to_real, inner_sub_left, hC']
    exact mul_pos (inv_pos.mpr hC'P_pos) (by linarith)
  have huB_norm : ‖uB‖ = 1 := by
    simp only [uB, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB'P_pos),
      inv_mul_cancel₀ hB'P_pos.ne']
  have huC_norm : ‖uC‖ = 1 := by
    simp only [uC, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC'P_pos),
      inv_mul_cancel₀ hC'P_pos.ne']
  let wA : Plane := (‖A'' - P‖)⁻¹ • (A'' - P)
  have hwA_norm : ‖wA‖ = 1 := by
    simp only [wA, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA''P_pos),
      inv_mul_cancel₀ hA''P_pos.ne']
  have hw_sq : inner ℝ wA e₁ ^ 2 + inner ℝ wA e₂ ^ 2 = 1 := by
    have := hcoord_sq wA; rw [hwA_norm] at this; linarith
  have hw₁_eq : ‖A'' - P‖ * inner ℝ wA e₁ = lA * (inner ℝ B e₁ - inner ℝ A e₁) := by
    simp only [wA, inner_smul_left, RCLike.conj_to_real]
    rw [← mul_assoc, mul_inv_cancel₀ hA''P_pos.ne', one_mul, hA''Pe₁]
  have hcos_uB_wA : inner ℝ uB wA = Real.cos (∠ B' P C' / 2) := by
    have hcos := InnerProductGeometry.cos_angle (B' - P) (A'' - P)
    have hang : InnerProductGeometry.angle (B' - P) (A'' - P) = ∠ B' P C' / 2 := hbis1
    rw [hang] at hcos
    simp only [uB, wA, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [hcos, div_eq_mul_inv, mul_inv]
    ring
  have hcos_uC_wA : inner ℝ uC wA = Real.cos (∠ B' P C' / 2) := by
    have hcos := InnerProductGeometry.cos_angle (A'' - P) (C' - P)
    have hang : InnerProductGeometry.angle (A'' - P) (C' - P) = ∠ B' P C' / 2 := hbis2
    rw [hang] at hcos
    simp only [uC, wA, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm (A'' - P) (C' - P), hcos, div_eq_mul_inv, mul_inv]
    ring
  have hcos_uB_uC : inner ℝ uB uC = 2 * Real.cos (∠ B' P C' / 2) ^ 2 - 1 := by
    have hcos : Real.cos (∠ B' P C') =
        inner ℝ (B' - P) (C' - P) / (‖B' - P‖ * ‖C' - P‖) :=
      InnerProductGeometry.cos_angle (B' - P) (C' - P)
    have h2 : Real.cos (∠ B' P C') = 2 * Real.cos (∠ B' P C' / 2) ^ 2 - 1 := by
      have : ∠ B' P C' = 2 * (∠ B' P C' / 2) := by ring
      conv_lhs => rw [this]
      exact Real.cos_two_mul (∠ B' P C' / 2)
    simp only [uB, uC, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [← h2, hcos, div_eq_mul_inv, mul_inv]
    ring
  let wP : Plane := (-inner ℝ wA e₂) • e₁ + inner ℝ wA e₁ • e₂
  have hwP_e₁ : inner ℝ wP e₁ = -inner ℝ wA e₂ := by
    simp only [wP, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, he₁_norm]
    rw [real_inner_comm e₁ e₂, he₁₂]
    ring
  have hwP_e₂ : inner ℝ wP e₂ = inner ℝ wA e₁ := by
    simp only [wP, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, he₂_norm, he₁₂]
    ring
  have hinv_e₁ : ∀ x : Plane, inner ℝ x e₁ = inner ℝ x wA * inner ℝ wA e₁ - inner ℝ x wP * inner ℝ wA e₂ := by
    intro x
    rw [hcoord_inner x wA, hcoord_inner x wP, hwP_e₁, hwP_e₂]
    linear_combination inner ℝ x e₁ * hw_sq.symm
  have hinv_e₂ : ∀ x : Plane, inner ℝ x e₂ = inner ℝ x wA * inner ℝ wA e₂ + inner ℝ x wP * inner ℝ wA e₁ := by
    intro x
    rw [hcoord_inner x wA, hcoord_inner x wP, hwP_e₁, hwP_e₂]
    linear_combination inner ℝ x e₂ * hw_sq.symm
  have hcs : Real.cos (∠ B' P C' / 2) ^ 2 + inner ℝ uB wP ^ 2 = 1 := by
    have h1 := hcoord_sq uB
    rw [huB_norm, one_pow, hinv_e₁ uB, hinv_e₂ uB, hcos_uB_wA] at h1
    exact real_ortho_sq hw_sq h1.symm
  have hcs' : Real.cos (∠ B' P C' / 2) ^ 2 + inner ℝ uC wP ^ 2 = 1 := by
    have h1 := hcoord_sq uC
    rw [huC_norm, one_pow, hinv_e₁ uC, hinv_e₂ uC, hcos_uC_wA] at h1
    exact real_ortho_sq hw_sq h1.symm
  have hss' : Real.cos (∠ B' P C' / 2) ^ 2 + inner ℝ uB wP * inner ℝ uC wP =
      2 * Real.cos (∠ B' P C' / 2) ^ 2 - 1 := by
    have h1 := hcoord_inner uB uC
    rw [hcos_uB_uC, hinv_e₁ uB, hinv_e₂ uB, hinv_e₁ uC, hinv_e₂ uC, hcos_uB_wA, hcos_uC_wA] at h1
    exact real_ortho_dot hw_sq h1.symm
  have hs'_eq : inner ℝ uC wP = -inner ℝ uB wP := by
    have hsq0 : (inner ℝ uB wP + inner ℝ uC wP) ^ 2 = 0 := by
      linear_combination hcs + hcs' + 2 * hss'
    have h0 : inner ℝ uB wP + inner ℝ uC wP = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  have hden_ineq : inner ℝ uB B * inner ℝ uC C ≤ inner ℝ wA e₁ ^ 2 := by
    have hB_dot : inner ℝ uB B =
        (Real.cos (∠ B' P C' / 2) * inner ℝ wA e₁ - inner ℝ uB wP * inner ℝ wA e₂) * inner ℝ B e₁ +
        (Real.cos (∠ B' P C' / 2) * inner ℝ wA e₂ + inner ℝ uB wP * inner ℝ wA e₁) * inner ℝ B e₂ := by
      rw [hcoord_inner uB B, hinv_e₁ uB, hinv_e₂ uB, hcos_uB_wA]
    have hC_dot : inner ℝ uC C =
        (Real.cos (∠ B' P C' / 2) * inner ℝ wA e₁ + inner ℝ uB wP * inner ℝ wA e₂) * inner ℝ B e₁ -
        (Real.cos (∠ B' P C' / 2) * inner ℝ wA e₂ - inner ℝ uB wP * inner ℝ wA e₁) * inner ℝ B e₂ := by
      rw [hcoord_inner uC C, hinv_e₁ uC, hinv_e₂ uC, hcos_uC_wA, hs'_eq, hCe₁, hCe₂]
      ring
    rw [hB_dot, hC_dot]
    exact real_den_ineq hcs hb_sq hw_sq
  have hnum_eq : (1 - inner ℝ A B) * (1 - inner ℝ A C) = (inner ℝ B e₁ - inner ℝ A e₁) ^ 2 := by
    rw [hcoord_inner A B, hcoord_inner A C, hCe₁, hCe₂]
    exact real_num_eq ha_sq hb_sq
  have h1AB_pos : 0 < 1 - inner ℝ A B := by
    linarith [inner_lt_one_of_unit_ne hA hB hAB]
  have h1AC_pos : 0 < 1 - inner ℝ A C := by
    linarith [inner_lt_one_of_unit_ne hA hC hAC]
  have hdB_pos : 0 < (1 - inner ℝ A B) / inner ℝ uB B := div_pos h1AB_pos huB_B_pos
  have hdC_pos : 0 < (1 - inner ℝ A C) / inner ℝ uC C := div_pos h1AC_pos huC_C_pos
  apply real_amgm_step (norm_nonneg (A'' - P)) hlA hdB_pos hdC_pos
  have hstep1 : ‖A'' - P‖ ^ 2 * inner ℝ wA e₁ ^ 2 = lA ^ 2 * (inner ℝ B e₁ - inner ℝ A e₁) ^ 2 := by
    calc ‖A'' - P‖ ^ 2 * inner ℝ wA e₁ ^ 2 = (‖A'' - P‖ * inner ℝ wA e₁) ^ 2 := by ring
      _ = (lA * (inner ℝ B e₁ - inner ℝ A e₁)) ^ 2 := by rw [hw₁_eq]
      _ = lA ^ 2 * (inner ℝ B e₁ - inner ℝ A e₁) ^ 2 := by ring
  have hstep2 : ((1 - inner ℝ A B) / inner ℝ uB B) * ((1 - inner ℝ A C) / inner ℝ uC C) =
      (inner ℝ B e₁ - inner ℝ A e₁) ^ 2 / (inner ℝ uB B * inner ℝ uC C) := by
    rw [div_mul_div_comm, hnum_eq]
  rw [hstep2]
  have hden_pos : 0 < inner ℝ uB B * inner ℝ uC C := mul_pos huB_B_pos huC_C_pos
  rw [mul_div_assoc', le_div_iff₀ hden_pos]
  have hmul : ‖A'' - P‖ ^ 2 * (inner ℝ uB B * inner ℝ uC C) ≤ ‖A'' - P‖ ^ 2 * inner ℝ wA e₁ ^ 2 :=
    mul_le_mul_of_nonneg_left hden_ineq (sq_nonneg _)
  calc ‖A'' - P‖ ^ 2 * (inner ℝ uB B * inner ℝ uC C)
      ≤ ‖A'' - P‖ ^ 2 * inner ℝ wA e₁ ^ 2 := hmul
    _ = lA ^ 2 * (inner ℝ B e₁ - inner ℝ A e₁) ^ 2 := hstep1

/-- Normalized version (`O = 0`, `‖A‖ = ‖B‖ = ‖C‖ = 1`). -/
theorem main_unit
    (A B C P A₁ B₁ C₁ A' B' C' A'' B'' C'' : Plane)
    (hind : AffineIndependent ℝ ![A, B, C])
    (hP : P ∈ interior (convexHull ℝ ({A, B, C} : Set Plane)))
    (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1)
    (hA1B : inner ℝ (A₁ - B) B = 0) (hA1C : inner ℝ (A₁ - C) C = 0)
    (hB1C : inner ℝ (B₁ - C) C = 0) (hB1A : inner ℝ (B₁ - A) A = 0)
    (hC1A : inner ℝ (C₁ - A) A = 0) (hC1B : inner ℝ (C₁ - B) B = 0)
    (hA' : Wbtw ℝ B₁ A' C₁) (hB' : Wbtw ℝ C₁ B' A₁) (hC' : Wbtw ℝ A₁ C' B₁)
    (hA'' : A'' ∈ line[ℝ, B, C]) (hA''1 : ∠ B' P A'' = ∠ B' P C' / 2) (hA''2 : ∠ A'' P C' = ∠ B' P C' / 2)
    (hB'' : B'' ∈ line[ℝ, C, A]) (hB''1 : ∠ C' P B'' = ∠ C' P A' / 2) (hB''2 : ∠ B'' P A' = ∠ C' P A' / 2)
    (hC'' : C'' ∈ line[ℝ, A, B]) (hC''1 : ∠ A' P C'' = ∠ A' P B' / 2) (hC''2 : ∠ C'' P B' = ∠ A' P B' / 2) :
    2 * (dist P A'' + dist P B'' + dist P C'') ≤ dist P A' + dist P B' + dist P C' := by
  have hAB : A ≠ B := fun h => by
    have := hind.injective (show (![A, B, C] : Fin 3 → Plane) 0 = ![A, B, C] 1 by simpa using h)
    exact absurd this (by decide)
  have hAC : A ≠ C := fun h => by
    have := hind.injective (show (![A, B, C] : Fin 3 → Plane) 0 = ![A, B, C] 2 by simpa using h)
    exact absurd this (by decide)
  have hBC : B ≠ C := fun h => by
    have := hind.injective (show (![A, B, C] : Fin 3 → Plane) 1 = ![A, B, C] 2 by simpa using h)
    exact absurd this (by decide)
  have hnot_line : ∀ (X Y Z : Plane), AffineIndependent ℝ ![X, Y, Z] → X ∉ line[ℝ, Y, Z] := by
    intro X Y Z hi hmem
    let L : AffineSubspace ℝ Plane :=
      { carrier := {p | ∃ t : ℝ, t • (Y - Z) + Z = p}
        smul_vsub_vadd_mem' := fun r p₁ p₂ p₃ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ⟨t₃, ht₃⟩ => by
          refine ⟨r * (t₁ - t₂) + t₃, ?_⟩
          show (r * (t₁ - t₂) + t₃) • (Y - Z) + Z = r • (p₁ - p₂) + p₃
          rw [← ht₁, ← ht₂, ← ht₃]
          module }
    have hle : line[ℝ, Y, Z] ≤ L := by
      rw [affineSpan_le]
      intro p hp
      rcases hp with rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    rcases hle hmem with ⟨t, ht⟩
    rw [affineIndependent_iff_of_fintype] at hi
    let ww : Fin 3 → ℝ := ![1, -t, t - 1]
    have hww0 : ∑ i, ww i = 0 := by
      rw [Fin.sum_univ_three]
      change (1 : ℝ) + (-t) + (t - 1) = 0
      ring
    have hww1 : Finset.univ.weightedVSub ![X, Y, Z] ww = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hww0 Z]
      rw [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
      change (1 : ℝ) • (X - Z) + (-t) • (Y - Z) + (t - 1) • (Z - Z) = 0
      rw [← ht]; module
    have hzero := hi ww hww0 hww1 0
    simp [ww] at hzero
  have hA_not : A ∉ line[ℝ, B, C] := hnot_line A B C hind
  have hB_not : B ∉ line[ℝ, C, A] := by
    let e : Fin 3 ≃ Fin 3 :=
      { toFun := ![1, 2, 0]
        invFun := ![2, 0, 1]
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    have hcomp : ![B, C, A] = ![A, B, C] ∘ e := by funext i; fin_cases i <;> rfl
    exact hnot_line B C A (hcomp ▸ hind.comp_embedding e.toEmbedding)
  have hC_not : C ∉ line[ℝ, A, B] := by
    let e : Fin 3 ≃ Fin 3 :=
      { toFun := ![2, 0, 1]
        invFun := ![1, 2, 0]
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    have hcomp : ![C, A, B] = ![A, B, C] ∘ e := by funext i; fin_cases i <;> rfl
    exact hnot_line C A B (hcomp ▸ hind.comp_embedding e.toEmbedding)
  have hA'A : inner ℝ A' A = 1 := by
    have h1 : inner ℝ B₁ A = 1 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hA] at hB1A; linarith
    have h2 : inner ℝ C₁ A = 1 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hA] at hC1A; linarith
    exact inner_eq_of_wbtw h1 h2 hA'
  have hB'B : inner ℝ B' B = 1 := by
    have h1 : inner ℝ C₁ B = 1 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hB] at hC1B; linarith
    have h2 : inner ℝ A₁ B = 1 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hB] at hA1B; linarith
    exact inner_eq_of_wbtw h1 h2 hB'
  have hC'C : inner ℝ C' C = 1 := by
    have h1 : inner ℝ A₁ C = 1 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hC] at hA1C; linarith
    have h2 : inner ℝ B₁ C = 1 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hC] at hB1C; linarith
    exact inner_eq_of_wbtw h1 h2 hC'
  rcases exists_strict_convex_comb hind hP with ⟨lA, lB, lC, hlA, hlB, hlC, hlsum, hPeq⟩
  have hV_A := vertex_ineq hA hB hC hAB hAC hBC hlA hlB hlC hlsum hPeq hB'B hC'C hA'' hA_not hA''1 hA''2
  have hV_B := vertex_ineq hB hC hA hBC hAB.symm hAC.symm hlB hlC hlA
    (by linarith) (by rw [← hPeq]; abel) hC'C hA'A hB'' hB_not hB''1 hB''2
  have hV_C := vertex_ineq hC hA hB hAC.symm hBC.symm hAB hlC hlA hlB
    (by linarith) (by rw [← hPeq]; abel) hA'A hB'B hC'' hC_not hC''1 hC''2
  let uA := (‖A' - P‖)⁻¹ • (A' - P)
  let uB := (‖B' - P‖)⁻¹ • (B' - P)
  let uC := (‖C' - P‖)⁻¹ • (C' - P)
  have hdist_eq : ∀ (X X' : Plane) (tY tZ : ℝ) (Y Z : Plane),
      ‖X‖ = 1 → ‖Y‖ = 1 → ‖Z‖ = 1 → X ≠ Y → X ≠ Z →
      0 < tY → 0 < tZ →
      (1 - tY - tZ) • X + tY • Y + tZ • Z = P →
      inner ℝ X' X = 1 →
      dist P X' = (tY * (1 - inner ℝ Y X) + tZ * (1 - inner ℝ Z X)) /
        inner ℝ ((‖X' - P‖)⁻¹ • (X' - P)) X := by
    intro X X' tY tZ Y Z hX hY hZ hXY hXZ htY htZ hP' hX'X
    have hXX : inner ℝ X X = 1 := by rw [real_inner_self_eq_norm_sq, hX]; norm_num
    have h1PX : 1 - inner ℝ P X = tY * (1 - inner ℝ Y X) + tZ * (1 - inner ℝ Z X) := by
      rw [← hP', inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real, hXX]
      ring
    have h1PX_pos : 0 < 1 - inner ℝ P X := by
      rw [h1PX]
      have h1 := inner_lt_one_of_unit_ne hY hX hXY.symm
      have h2 := inner_lt_one_of_unit_ne hZ hX hXZ.symm
      nlinarith
    have hnorm_pos : 0 < ‖X' - P‖ := by
      apply norm_pos_iff.mpr
      intro h0
      have : inner ℝ (X' - P) X = 0 := by rw [h0, inner_zero_left]
      rw [inner_sub_left, hX'X] at this; linarith
    have hden : inner ℝ ((‖X' - P‖)⁻¹ • (X' - P)) X = (1 - inner ℝ P X) / ‖X' - P‖ := by
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left, hX'X, inv_mul_eq_div]
    rw [dist_comm, dist_eq_norm, hden, ← h1PX]
    field_simp [hnorm_pos.ne', h1PX_pos.ne']
  have hdA' : dist P A' = (lB * (1 - inner ℝ B A) + lC * (1 - inner ℝ C A)) / inner ℝ uA A :=
    hdist_eq A A' lB lC B C hA hB hC hAB hAC hlB hlC
      (by rw [show 1 - lB - lC = lA by linarith]; exact hPeq) hA'A
  have hdB' : dist P B' = (lC * (1 - inner ℝ C B) + lA * (1 - inner ℝ A B)) / inner ℝ uB B :=
    hdist_eq B B' lC lA C A hB hC hA hBC hAB.symm hlC hlA
      (by rw [show 1 - lC - lA = lB by linarith, ← hPeq]; abel) hB'B
  have hdC' : dist P C' = (lA * (1 - inner ℝ A C) + lB * (1 - inner ℝ B C)) / inner ℝ uC C :=
    hdist_eq C C' lA lB A B hC hA hB hAC.symm hBC.symm hlA hlB
      (by rw [show 1 - lA - lB = lC by linarith, ← hPeq]; abel) hC'C
  have hsum_rhs : dist P A' + dist P B' + dist P C' =
      lA * ((1 - inner ℝ A B) / inner ℝ uB B + (1 - inner ℝ A C) / inner ℝ uC C) +
      lB * ((1 - inner ℝ B C) / inner ℝ uC C + (1 - inner ℝ B A) / inner ℝ uA A) +
      lC * ((1 - inner ℝ C A) / inner ℝ uA A + (1 - inner ℝ C B) / inner ℝ uB B) := by
    rw [hdA', hdB', hdC']
    ring
  rw [hsum_rhs, dist_comm P A'', dist_comm P B'', dist_comm P C'',
    dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith

end OMA.P_mo_475220

theorem OMA.solution : type_of% @OMA.S_mo_475220.main := by
  intro A B C P O A₁ B₁ C₁ A' B' C' A'' B'' C'' hind hP hOAB hOBC
    hA1B hA1C hB1C hB1A hC1A hC1B hA' hB' hC' hA'' hA''1 hA''2 hB'' hB''1 hB''2 hC'' hC''1 hC''2
  have hR_pos : 0 < dist O A := by
    by_contra hle
    have h0 : dist O A = 0 := le_antisymm (not_lt.mp hle) dist_nonneg
    have hOA : O = A := dist_eq_zero.mp h0
    have hOB : O = B := dist_eq_zero.mp (hOAB.symm.trans h0)
    have hAB : A = B := hOA.symm.trans hOB
    have := hind.injective (show (![A, B, C] : Fin 3 → EuclideanSpace ℝ (Fin 2)) 0 = ![A, B, C] 1 by simpa using hAB)
    exact absurd this (by decide)
  set R := dist O A
  let T : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineEquiv.vaddConst ℝ (-O)).trans
      (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) R⁻¹ (inv_ne_zero hR_pos.ne')).toAffineEquiv
  have hT_apply : ∀ x : EuclideanSpace ℝ (Fin 2), T x = R⁻¹ • (x - O) := fun x => by
    simp [T, vadd_eq_add, sub_eq_add_neg]
  have hT_sub : ∀ x y : EuclideanSpace ℝ (Fin 2), T x - T y = R⁻¹ • (x - y) := fun x y => by
    rw [hT_apply, hT_apply, ← smul_sub]
    congr 1; abel
  have hT_dist : ∀ x y : EuclideanSpace ℝ (Fin 2), dist (T x) (T y) = R⁻¹ * dist x y := fun x y => by
    rw [dist_eq_norm, dist_eq_norm, hT_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
  have hT_angle : ∀ x y z : EuclideanSpace ℝ (Fin 2),
      EuclideanGeometry.angle (T x) (T y) (T z) = EuclideanGeometry.angle x y z := fun x y z => by
    show InnerProductGeometry.angle (T x - T y) (T z - T y) = InnerProductGeometry.angle (x - y) (z - y)
    rw [hT_sub, hT_sub, InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr hR_pos),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hR_pos)]
  have hT_inner : ∀ x y : EuclideanSpace ℝ (Fin 2),
      inner ℝ (x - y) (y - O) = 0 → inner ℝ (T x - T y) (T y) = 0 := by
    intro x y h
    rw [hT_sub, hT_apply, inner_smul_left, inner_smul_right, h]
    simp
  have hT_norm : ∀ x : EuclideanSpace ℝ (Fin 2), dist O x = R → ‖T x‖ = 1 := by
    intro x hx
    rw [hT_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), ← dist_eq_norm,
      dist_comm, hx, inv_mul_cancel₀ hR_pos.ne']
  have hT_homeo : IsOpenMap T := by
    let hcont : Continuous T := by
      have : (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = fun x => R⁻¹ • (x - O) :=
        funext hT_apply
      rw [this]; fun_prop
    let hcont_inv : Continuous T.symm := by
      have hsymm : ∀ y, T.symm y = R • y + O := fun y => by
        apply T.injective
        rw [T.apply_symm_apply, hT_apply]
        simp [smul_smul, inv_mul_cancel₀ hR_pos.ne']
      have : (T.symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = fun y => R • y + O :=
        funext hsymm
      rw [this]; fun_prop
    exact (Homeomorph.mk T.toEquiv hcont hcont_inv).isOpenMap
  have hTP : T P ∈ interior (convexHull ℝ ({T A, T B, T C} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have h1 : T P ∈ T '' interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) :=
      Set.mem_image_of_mem T hP
    have h2 : T '' interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
        interior (T '' convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) :=
      interior_maximal (Set.image_mono interior_subset) (hT_homeo _ isOpen_interior)
    have h3 : T '' convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) =
        convexHull ℝ ({T A, T B, T C} : Set (EuclideanSpace ℝ (Fin 2))) := by
      change T.toAffineMap '' convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = _
      rw [AffineMap.image_convexHull T.toAffineMap]
      congr 1; ext x; simp; tauto
    rw [← h3]
    exact h2 h1
  have hTind : AffineIndependent ℝ ![T A, T B, T C] := by
    have : ![T A, T B, T C] = T ∘ ![A, B, C] := by funext i; fin_cases i <;> rfl
    rw [this]
    exact hind.map' T.toAffineMap T.injective
  have hTWbtw : ∀ x y z, Wbtw ℝ x y z → Wbtw ℝ (T x) (T y) (T z) := fun x y z h =>
    h.map T.toAffineMap
  have hTline : ∀ x y z, z ∈ line[ℝ, x, y] → T z ∈ line[ℝ, T x, T y] := by
    intro x y z hz
    have h1 : T z ∈ (line[ℝ, x, y]).map T.toAffineMap := ⟨z, hz, rfl⟩
    rw [AffineSubspace.map_span] at h1
    simpa [Set.image_pair] using h1
  have hineq := OMA.P_mo_475220.main_unit
    (T A) (T B) (T C) (T P) (T A₁) (T B₁) (T C₁) (T A') (T B') (T C') (T A'') (T B'') (T C'')
    hTind hTP
    (hT_norm A rfl) (hT_norm B hOAB.symm) (hT_norm C (hOAB.trans hOBC).symm)
    (hT_inner A₁ B hA1B) (hT_inner A₁ C hA1C)
    (hT_inner B₁ C hB1C) (hT_inner B₁ A hB1A)
    (hT_inner C₁ A hC1A) (hT_inner C₁ B hC1B)
    (hTWbtw B₁ A' C₁ hA') (hTWbtw C₁ B' A₁ hB') (hTWbtw A₁ C' B₁ hC')
    (hTline B C A'' hA'') (by rw [hT_angle, hT_angle]; exact hA''1) (by rw [hT_angle, hT_angle]; exact hA''2)
    (hTline C A B'' hB'') (by rw [hT_angle, hT_angle]; exact hB''1) (by rw [hT_angle, hT_angle]; exact hB''2)
    (hTline A B C'' hC'') (by rw [hT_angle, hT_angle]; exact hC''1) (by rw [hT_angle, hT_angle]; exact hC''2)
  rw [hT_dist, hT_dist, hT_dist, hT_dist, hT_dist, hT_dist] at hineq
  have hinv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
  have : R⁻¹ * (2 * (dist P A'' + dist P B'' + dist P C'')) ≤
      R⁻¹ * (dist P A' + dist P B' + dist P C') := by linarith
  exact le_of_mul_le_mul_left this hinv_pos
