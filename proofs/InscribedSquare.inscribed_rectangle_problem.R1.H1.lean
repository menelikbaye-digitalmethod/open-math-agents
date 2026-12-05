import OMAReductions.R_InscribedSquare_inscribed_rectangle_problem_R1

-- Credit: @Oceanswave

/-!
Proves `InscribedSquare.inscribed_rectangle_problem.R1.H1`: establishes cyclic aspect-ratio
inversion (`IsRectangle a b c d r → IsRectangle b c d a r⁻¹`) and invariance of `IsRectangle`
under positive Euclidean similarities `x ↦ c • (x - p)`, normalizing `γ 1 = 0`,
`dist (γ 1) (γ (-1)) = 1`, and `1 ≤ r`.
-/

open Topology InscribedSquare
open scoped EuclideanGeometry

private lemma isRectangle_cycle {a b c d : ℝ²} {r : ℝ} (h : IsRectangle a b c d r) :
    IsRectangle b c d a r⁻¹ where
  diagonal_midpoints_eq := by
    rw [← h.diagonal_midpoints_eq, add_comm]
  diagonal_lengths_eq := by
    rw [← h.diagonal_lengths_eq, dist_comm]
  a_ne_b := h.b_ne_c
  b_ne_c := by
    intro hcd
    have hmid := h.diagonal_midpoints_eq
    rw [hcd] at hmid
    exact h.a_ne_b (add_right_cancel hmid)
  has_ratio := by
    have hcd_eq : dist c d = dist a b := by
      rw [dist_eq_norm, dist_eq_norm]
      have hvec : c - d = -(a - b) := by
        calc c - d = (a + c) - a - d := by abel
          _ = (b + d) - a - d := by rw [h.diagonal_midpoints_eq]
          _ = -(a - b) := by abel
      rw [hvec, norm_neg]
    rw [hcd_eq, ← inv_div, h.has_ratio]

private lemma dist_sim (p : ℝ²) {c : ℝ} (hc : 0 < c) (x y : ℝ²) :
    dist (c • (x - p)) (c • (y - p)) = c * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc]

private lemma isRectangle_of_sim (p : ℝ²) {c : ℝ} (hc : 0 < c) {a b c' d : ℝ²} {r : ℝ}
    (h : IsRectangle (c • (a - p)) (c • (b - p)) (c • (c' - p)) (c • (d - p)) r) :
    IsRectangle a b c' d r where
  diagonal_midpoints_eq := by
    have hmid := h.diagonal_midpoints_eq
    rw [← smul_add, ← smul_add] at hmid
    have hmid' := congrArg (fun v : ℝ² => c⁻¹ • v) hmid
    rw [inv_smul_smul₀ hc.ne', inv_smul_smul₀ hc.ne'] at hmid'
    have hadd := congrArg (fun v : ℝ² => v + (p + p)) hmid'
    calc a + c' = (a - p) + (c' - p) + (p + p) := by abel
      _ = (b - p) + (d - p) + (p + p) := hadd
      _ = b + d := by abel
  diagonal_lengths_eq := by
    have hdl := h.diagonal_lengths_eq
    rw [dist_sim p hc, dist_sim p hc] at hdl
    exact mul_left_cancel₀ hc.ne' hdl
  a_ne_b := fun hab => h.a_ne_b (congrArg (fun x : ℝ² => c • (x - p)) hab)
  b_ne_c := fun hbc => h.b_ne_c (congrArg (fun x : ℝ² => c • (x - p)) hbc)
  has_ratio := by
    have hrat := h.has_ratio
    rw [dist_sim p hc, dist_sim p hc, mul_div_mul_left _ _ hc.ne'] at hrat
    exact hrat

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_rectangle_problem_R1.H1 := by
  intro h2 γ hγ r hr
  have hne_circle : (-1 : Circle) ≠ (1 : Circle) := by
    intro h
    have hv : (-1 : ℂ) = 1 := congrArg Subtype.val h
    norm_num at hv
  have hγ_ne : γ 1 ≠ γ (-1) := fun h => hne_circle (hγ.injective h.symm)
  set d : ℝ := dist (γ 1) (γ (-1))
  have hd_pos : 0 < d := dist_pos.mpr hγ_ne
  let simHomeo : ℝ² ≃ₜ ℝ² :=
    { toFun := fun x => d⁻¹ • (x - γ 1)
      invFun := fun y => d • y + γ 1
      left_inv := fun x => by simp only [smul_inv_smul₀ hd_pos.ne', sub_add_cancel]
      right_inv := fun y => by simp only [add_sub_cancel_right, inv_smul_smul₀ hd_pos.ne']
      continuous_toFun := (continuous_id.sub continuous_const).const_smul d⁻¹
      continuous_invFun := (continuous_id.const_smul d).add continuous_const }
  let γ' : Circle → ℝ² := simHomeo ∘ γ
  have hγ'_emb : IsEmbedding γ' := simHomeo.isEmbedding.comp hγ
  have hγ'1 : γ' 1 = 0 := by
    show d⁻¹ • (γ 1 - γ 1) = 0
    simp
  have hγ'dist : dist (γ' 1) (γ' (-1)) = 1 := by
    show dist (d⁻¹ • (γ 1 - γ 1)) (d⁻¹ • (γ (-1) - γ 1)) = 1
    rw [dist_sim (γ 1) (inv_pos.mpr hd_pos)]
    exact inv_mul_cancel₀ hd_pos.ne'
  by_cases hr1 : 1 ≤ r
  · obtain ⟨t₁, t₂, t₃, t₄, hrect⟩ := h2 γ' hγ'_emb hγ'1 hγ'dist r hr1
    exact ⟨t₁, t₂, t₃, t₄, isRectangle_of_sim (γ 1) (inv_pos.mpr hd_pos) hrect⟩
  · have hr_le : r ≤ 1 := le_of_not_ge hr1
    have hinv_ge1 : 1 ≤ r⁻¹ := by
      rw [← one_div, le_div_iff₀ hr]
      linarith
    obtain ⟨t₁, t₂, t₃, t₄, hrect⟩ := h2 γ' hγ'_emb hγ'1 hγ'dist r⁻¹ hinv_ge1
    have hrect_orig := isRectangle_of_sim (γ 1) (inv_pos.mpr hd_pos) hrect
    have hrect_cyc := isRectangle_cycle hrect_orig
    rw [inv_inv] at hrect_cyc
    exact ⟨t₂, t₃, t₄, t₁, hrect_cyc⟩
