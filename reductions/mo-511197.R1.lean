import OMAStatements.S_mo_511197

-- Credit: @Ico-NLE
-- The proof handles trivial zero fibers, regular zeros, and nonzero radical vectors.
-- The three-dimensional result used for the radical case is proved here.
-- The two hypotheses distinguish the two possible maximum singular ranks.

/-! Sufficient conditions for bounded selections of homogeneous quadratic maps. -/

open Set Metric Filter
open scoped Topology InnerProductSpace

namespace OMA.R_mo_511197_R1

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem selection_of_sqrt_bound (Q : E → F)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : F, ∃ x : E, Q x = y ∧ ‖x‖ ≤ C * Real.sqrt ‖y‖) :
    ∃ s : F → E, (∀ y, Q (s y) = y) ∧
      ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (s '' B) := by
  classical
  obtain ⟨C, hC, h⟩ := h
  choose s hs hs_bound using h
  refine ⟨s, hs, ?_⟩
  intro B hB
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hB
  refine isBounded_iff_forall_norm_le.mpr ⟨C * Real.sqrt R, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hs_bound y).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hR y hy)) hC)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem sqrt_bound_of_ball (Q : QuadraticMap ℝ E F) {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R)
    (h : ball (0 : F) ε ⊆ Q '' closedBall (0 : E) R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : F, ∃ x : E, Q x = y ∧ ‖x‖ ≤ C * Real.sqrt ‖y‖ := by
  refine ⟨Real.sqrt (2 / ε) * R, by positivity, ?_⟩
  intro y
  by_cases hy : y = 0
  · subst y
    exact ⟨0, Q.map_zero, by simp⟩
  have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let a : ℝ := ε / (2 * ‖y‖)
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a • y ∈ ball (0 : F) ε := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    have heq : a * ‖y‖ = ε / 2 := by dsimp [a]; field_simp
    rw [heq]
    linarith
  obtain ⟨x, hx, hxy⟩ := h hab
  have hax : Real.sqrt a⁻¹ * Real.sqrt a⁻¹ = a⁻¹ := Real.mul_self_sqrt (by positivity)
  refine ⟨Real.sqrt a⁻¹ • x, ?_, ?_⟩
  · rw [Q.map_smul, hax, hxy, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  · have hainv : a⁻¹ = (2 / ε) * ‖y‖ := by dsimp [a]; field_simp
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hainv,
      Real.sqrt_mul (by positivity : 0 ≤ 2 / ε)]
    calc
      Real.sqrt (2 / ε) * Real.sqrt ‖y‖ * ‖x‖ ≤
          Real.sqrt (2 / ε) * Real.sqrt ‖y‖ * R :=
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (by positivity)
      _ = Real.sqrt (2 / ε) * R * Real.sqrt ‖y‖ := by ring

theorem quadratic_add_smul_of_zero (Q : QuadraticMap ℝ E F) {z : E}
    (hz : Q z = 0) (x : E) (t : ℝ) :
    Q (x + t • z) = Q x + t • Q.polarBilin z x := by
  rw [QuadraticMap.map_add (Q : E → F), Q.map_smul, hz, smul_zero, add_zero,
    QuadraticMap.polar_smul_right, QuadraticMap.polar_comm, Q.polarBilin_apply_apply]

variable [FiniteDimensional ℝ E]

theorem continuous_quadratic (Q : QuadraticMap ℝ E F) : Continuous (Q : E → F) := by
  let B := (QuadraticMap.associated Q).toContinuousBilinearMap
  convert B.continuous.clm_apply continuous_id using 1
  ext x
  exact (Q.associated_eq_self_apply ℝ x).symm

theorem bound_of_trivial_zero_fiber (Q : QuadraticMap ℝ E F)
    (hQ : ∀ x, Q x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ^ 2 ≤ ‖Q x‖ := by
  by_cases h : (sphere (0 : E) 1).Nonempty
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn h
      (continuous_norm.comp (continuous_quadratic Q)).continuousOn
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hc : 0 < ‖Q u‖ :=
      norm_pos_iff.mpr fun hQu ↦ by
        have hu_zero := hQ u hQu
        simp [hu_zero] at hu_norm
    refine ⟨‖Q u‖, hc, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst x
      simp
    have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hx_sphere : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_norm),
        inv_mul_cancel₀ hx_norm.ne']
    have hh : ‖Q u‖ ≤ ‖Q (‖x‖⁻¹ • x)‖ := hmin hx_sphere
    rw [Q.map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹ * ‖x‖⁻¹)] at hh
    field_simp at hh ⊢
    exact hh
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx : x = 0 := by
      by_contra hx
      have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx
      apply h
      refine ⟨‖x‖⁻¹ • x, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_norm),
        inv_mul_cancel₀ hx_norm.ne']
    simp [hx]

theorem selection_of_trivial_zero_fiber (Q : QuadraticMap ℝ E F)
    (hQ : ∀ x, Q x = 0 → x = 0) (hsur : Function.Surjective Q) :
    ∃ s : F → E, (∀ y, Q (s y) = y) ∧
      ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (s '' B) := by
  obtain ⟨c, hc, hbound⟩ := bound_of_trivial_zero_fiber Q hQ
  apply selection_of_sqrt_bound Q
  refine ⟨Real.sqrt c⁻¹, by positivity, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsur y
  refine ⟨x, rfl, ?_⟩
  rw [← Real.sqrt_mul (inv_nonneg.mpr hc.le), ← Real.sqrt_sq (norm_nonneg x)]
  apply Real.sqrt_le_sqrt
  calc
    ‖x‖ ^ 2 = c⁻¹ * (c * ‖x‖ ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * ‖Q x‖ := mul_le_mul_of_nonneg_left (hbound x) (by positivity)

variable [FiniteDimensional ℝ F]

theorem selection_of_regular_zero (Q : QuadraticMap ℝ E F) {a : E} (ha : Q a = 0)
    (hQ : Function.Surjective (QuadraticMap.associated Q a)) :
    ∃ s : F → E, (∀ y, Q (s y) = y) ∧
      ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (s '' B) := by
  let B := (QuadraticMap.associated Q).toContinuousBilinearMap
  let L := (B a).comp (ContinuousLinearMap.id ℝ E) + B.flip a
  have hderiv : HasStrictFDerivAt (Q : E → F) L a := by
    have hb := B.hasStrictFDerivAt (x := a)
    have hi := (ContinuousLinearMap.id ℝ E).hasStrictFDerivAt (x := a)
    convert hb.clm_apply hi using 1
    · ext x
      exact (Q.associated_eq_self_apply ℝ x).symm
    · rfl
  have hL : Function.Surjective L := by
    intro y
    obtain ⟨x, hx⟩ := hQ ((2 : ℝ)⁻¹ • y)
    refine ⟨x, ?_⟩
    change QuadraticMap.associated Q a x + QuadraticMap.associated Q x a = y
    rw [Q.associated_isSymm ℝ x a, hx, ← two_smul ℝ, smul_smul]
    norm_num
  have hopen := hderiv.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hL)
  have himg : Q '' ball a 1 ∈ 𝓝 (0 : F) := by
    rw [← ha, ← hopen]
    exact image_mem_map (ball_mem_nhds _ zero_lt_one)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp himg
  apply selection_of_sqrt_bound Q
  apply sqrt_bound_of_ball Q hε (by positivity : 0 ≤ 1 + ‖a‖)
  apply hsub.trans
  apply image_mono
  intro x hx
  apply mem_closedBall_zero_iff.mpr
  calc
    ‖x‖ ≤ ‖x - a‖ + ‖a‖ := norm_le_norm_sub_add x a
    _ ≤ 1 + ‖a‖ := by
      rw [← dist_eq_norm]
      exact add_le_add_left (le_of_lt (mem_ball.mp hx)) _

theorem binary_surjection_zero_fiber (Q : QuadraticMap ℝ E F)
    (hE : Module.finrank ℝ E = 2) (hF : Module.finrank ℝ F = 2)
    (hsur : Function.Surjective Q) {z : E} (hz : Q z = 0) : z = 0 := by
  classical
  by_contra hne
  obtain ⟨w, hw⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (show 1 < Module.finrank ℝ E by omega) hne
  let basis := basisOfLinearIndependentOfCardEqFinrank hw (by simpa using hE.symm)
  have h0 : basis 0 = z := by simp [basis]
  have h1 : basis 1 = w := by simp [basis]
  let polar := QuadraticMap.polar Q z w
  let L : E →ₗ[ℝ] F := (basis.coord 0).smulRight polar + (basis.coord 1).smulRight (Q w)
  have hfactor (x : E) : Q x = basis.repr x 1 • L x := by
    let a := basis.repr x 0
    let b := basis.repr x 1
    have hx : a • z + b • w = x := by
      have hsum := basis.sum_repr x
      rw [Fin.sum_univ_two, h0, h1] at hsum
      exact hsum
    have hLx : L x = a • polar + b • Q w := rfl
    calc
      Q x = Q (a • z + b • w) := congrArg Q hx.symm
      _ = b • (a • polar + b • Q w) := by
        rw [QuadraticMap.map_add (Q : E → F), Q.map_smul, Q.map_smul, hz, smul_zero, zero_add,
          QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_add, smul_smul, smul_smul]
        rw [mul_comm a b, add_comm, smul_smul]
      _ = basis.repr x 1 • L x := by rw [hLx]
  have hLsur : Function.Surjective L := by
    intro y
    obtain ⟨x, hx⟩ := hsur y
    refine ⟨basis.repr x 1 • x, ?_⟩
    rw [map_smul, ← hfactor, hx]
  have hLinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hE.trans hF.symm)).mpr hLsur
  obtain ⟨x, hx⟩ := hsur (L (-w))
  have heq : basis.repr x 1 • x = -w := hLinj (by rw [map_smul, ← hfactor, hx])
  have hcoord := congrArg (fun y ↦ basis.repr y 1) heq
  have hw1 : basis.repr w 1 = 1 := by rw [← h1]; simp
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_neg, Finsupp.neg_apply, hw1] at hcoord
  nlinarith

section InnerProduct

variable {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]

theorem exists_orthogonal_add_smul (z x : E₀) :
    ∃ (v : (ℝ ∙ z)ᗮ) (t : ℝ), (v : E₀) + t • z = x := by
  let U : Submodule ℝ E₀ := ℝ ∙ z
  let v : Uᗮ := ⟨x - U.starProjection x, U.sub_starProjection_mem_orthogonal x⟩
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (U.orthogonalProjectionOnto x).property
  change t • z = U.starProjection x at ht
  refine ⟨v, t, ?_⟩
  change x - U.starProjection x + t • z = x
  rw [ht, sub_add_cancel]

theorem quadratic_expansion_on_complement (Q : QuadraticMap ℝ E₀ F₀)
    {z : E₀} (hz : Q z = 0) (x : E₀) :
    ∃ (v : (ℝ ∙ z)ᗮ) (t : ℝ), Q x = Q v + t • Q.polarBilin z v := by
  obtain ⟨v, t, hx⟩ := exists_orthogonal_add_smul z x
  exact ⟨v, t, (congrArg Q hx).symm.trans (quadratic_add_smul_of_zero Q hz _ _)⟩

variable [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ F₀]

theorem three_dimensional_zero_rank_at_least_two
    (hE : Module.finrank ℝ E₀ = 3) (hF : Module.finrank ℝ F₀ = 3)
    (Q : QuadraticMap ℝ E₀ F₀) (hQ : Function.Surjective Q)
    {z : E₀} (hz : Q z = 0) (hz' : z ≠ 0) :
    2 ≤ Module.finrank ℝ (Q.polarBilin z).range := by
  classical
  by_contra hsmall
  have hrank : Module.finrank ℝ (Q.polarBilin z).range ≤ 1 := by omega
  have hW : ∃ W : Submodule ℝ F₀, Module.finrank ℝ W = 1 ∧ (Q.polarBilin z).range ≤ W := by
    by_cases hdim : Module.finrank ℝ (Q.polarBilin z).range = 1
    · exact ⟨_, hdim, le_rfl⟩
    · have hzero : (Q.polarBilin z).range = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      obtain ⟨w, hw⟩ : ∃ w : F₀, w ≠ 0 :=
        (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp (by omega)
      refine ⟨ℝ ∙ w, finrank_span_singleton hw, ?_⟩
      rw [hzero]
      exact bot_le
  obtain ⟨W, hWdim, hWD⟩ := hW
  let U : Submodule ℝ E₀ := ℝ ∙ z
  have hU : Module.finrank ℝ Uᗮ = 2 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    simp [U, finrank_span_singleton hz', hE]
  have hT : Module.finrank ℝ Wᗮ = 2 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    simp [hWdim, hF]
  let π := Wᗮ.orthogonalProjectionOnto.toLinearMap
  have hkill (y : F₀) (hy : y ∈ W) : π y = 0 := by
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    exact W.le_orthogonal_orthogonal hy
  let P : QuadraticMap ℝ Uᗮ Wᗮ := π.compQuadraticMap (Q.comp Uᗮ.subtype)
  have hproj (x : E₀) :
      ∃ v : Uᗮ, π (Q x) = P v ∧ ∃ t : ℝ, Q x = Q v + t • Q.polarBilin z v := by
    obtain ⟨v, t, heq⟩ := quadratic_expansion_on_complement Q hz x
    refine ⟨v, ?_, t, heq⟩
    have hkill' : π (Q.polarBilin z v) = 0 := hkill _ (hWD ⟨v, rfl⟩)
    rw [heq, map_add, map_smul, hkill', smul_zero, add_zero]
    rfl
  have hP : Function.Surjective P := by
    intro y
    obtain ⟨x, hx⟩ := hQ (y : F₀)
    obtain ⟨v, hv, _⟩ := hproj x
    refine ⟨v, ?_⟩
    rw [← hv, hx]
    exact Wᗮ.orthogonalProjectionOnto_mem_subspace_eq_self y
  obtain ⟨w, hw⟩ : ∃ w : W, w ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp (by omega)
  obtain ⟨x, hx⟩ := hQ (w : F₀)
  obtain ⟨v, hv, t, ht⟩ := hproj x
  have hva : P v = 0 := by
    rw [← hv, hx]
    exact hkill _ w.property
  have hvz := binary_surjection_zero_fiber P hU hT hP hva
  rw [hvz] at ht
  simp at ht
  apply hw
  apply Subtype.ext
  simpa [hx] using ht

theorem indefinite_binary_null_basis (H : QuadraticForm ℝ E₀)
    (hE : Module.finrank ℝ E₀ = 2)
    (hpos : ∃ x, 0 < H x) (hneg : ∃ x, H x < 0) :
    ∃ b : Module.Basis (Fin 2) ℝ E₀, (∀ i, H (b i) = 0) ∧
      ∀ x, H x = 0 → b.repr x 0 = 0 ∨ b.repr x 1 = 0 := by
  classical
  obtain ⟨b₀, horth⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (QuadraticForm.associated_isSymm ℝ H)
  let e : Fin 2 ≃ Fin (Module.finrank ℝ E₀) := finCongr hE.symm
  let b : Module.Basis (Fin 2) ℝ E₀ := b₀.reindex e.symm
  have he (i : Fin 2) : b i = b₀ (e i) := by simp [b]
  have hcross : QuadraticMap.associated H (b 0) (b 1) = 0 := by
    rw [he, he]
    exact horth (e.injective.ne (by decide))
  have hpolar : QuadraticMap.polar H (b 0) (b 1) = 0 := by
    calc
      QuadraticMap.polar H (b 0) (b 1) = H.polarBilin (b 0) (b 1) :=
        (H.polarBilin_apply_apply _ _).symm
      _ = (2 • QuadraticMap.associatedHom ℝ H) (b 0) (b 1) := by
        rw [QuadraticMap.two_nsmul_associated ℝ H]
      _ = 0 := by
        have hcross' : QuadraticMap.associatedHom ℝ H (b 0) (b 1) = 0 := hcross
        simp only [LinearMap.smul_apply, hcross', smul_zero]
  let α := H (b 0)
  let β := H (b 1)
  have hdiag (x y : ℝ) : H (x • b 0 + y • b 1) = α * x ^ 2 + β * y ^ 2 := by
    rw [QuadraticMap.map_add (H : E₀ → ℝ), H.map_smul, H.map_smul,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hpolar]
    simp [α, β, pow_two, mul_comm]
  have hcoeff (x : E₀) : H x = α * (b.repr x 0) ^ 2 + β * (b.repr x 1) ^ 2 := by
    have h := b.sum_repr x
    rw [Fin.sum_univ_two] at h
    exact (congrArg H h).symm.trans (hdiag _ _)
  have hap : 0 < α ∨ 0 < β := by
    by_contra! h
    obtain ⟨x, hx⟩ := hpos
    rw [hcoeff] at hx
    have h0 := mul_nonpos_of_nonpos_of_nonneg h.1 (sq_nonneg (b.repr x 0))
    have h1 := mul_nonpos_of_nonpos_of_nonneg h.2 (sq_nonneg (b.repr x 1))
    linarith
  have han : α < 0 ∨ β < 0 := by
    by_contra! h
    obtain ⟨x, hx⟩ := hneg
    rw [hcoeff] at hx
    have h0 := mul_nonneg h.1 (sq_nonneg (b.repr x 0))
    have h1 := mul_nonneg h.2 (sq_nonneg (b.repr x 1))
    linarith
  have hs : 0 < -α / β := by
    rcases hap with ha|hb <;> rcases han with ha'|hb'
    · linarith
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos ha) hb'
    · exact div_pos (neg_pos_of_neg ha') hb
    · linarith
  have hβ : β ≠ 0 := by
    intro hz
    rw [hz, div_zero] at hs
    exact (lt_irrefl 0) hs
  let r := Real.sqrt (-α / β)
  have hr : 0 < r := Real.sqrt_pos.2 hs
  have hroot : β * r ^ 2 = -α := by
    dsimp [r]
    rw [Real.sq_sqrt hs.le]
    field_simp
  let v := b 0 + r • b 1
  let w := b 0 - r • b 1
  have hv : H v = 0 := by
    change H (b 0 + r • b 1) = 0
    simpa [hroot] using hdiag 1 r
  have hw : H w = 0 := by
    change H (b 0 - r • b 1) = 0
    simpa [sub_eq_add_neg, hroot] using hdiag 1 (-r)
  have hind : LinearIndependent ℝ ![v,w] := by
    rw [linearIndependent_fin2]
    change w ≠ 0 ∧ ∀ s : ℝ, s • w ≠ v
    constructor
    · intro h
      have := congrArg (fun x ↦ b.repr x 0) h
      simp [w] at this
    · intro s h
      have h0 := congrArg (fun x ↦ b.repr x 0) h
      have h1 := congrArg (fun x ↦ b.repr x 1) h
      simp [v, w] at h0 h1
      rw [h0] at h1
      linarith
  let B := basisOfLinearIndependentOfCardEqFinrank hind (by simpa using hE.symm)
  have hB0 : B 0 = v := by simp [B]
  have hB1 : B 1 = w := by simp [B]
  have hform (x y : ℝ) :
      H (x • B 0 + y • B 1) = x * y * QuadraticMap.polar H v w := by
    rw [hB0, hB1, QuadraticMap.map_add (H : E₀ → ℝ), H.map_smul, H.map_smul,
      hv, hw, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
    simp [mul_assoc]
  have hcoeff' (x : E₀) : H x = B.repr x 0 * B.repr x 1 * QuadraticMap.polar H v w := by
    have h := B.sum_repr x
    rw [Fin.sum_univ_two] at h
    exact (congrArg H h).symm.trans (hform _ _)
  have hpolar' : QuadraticMap.polar H v w ≠ 0 := by
    intro hz
    obtain ⟨x, hx⟩ := hpos
    simp [hcoeff' x, hz] at hx
  refine ⟨B, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hB0 ▸ hv
    · exact hB1 ▸ hw
  · intro x hx
    rw [hcoeff'] at hx
    exact mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hpolar')

theorem three_dimensional_surjection_zero_fiber
    (hE : Module.finrank ℝ E₀ = 3) (hF : Module.finrank ℝ F₀ = 3)
    (Q : QuadraticMap ℝ E₀ F₀) (hQ : Function.Surjective Q)
    {z : E₀} (hz : Q z = 0) : z = 0 := by
  classical
  by_contra hz'
  let U : Submodule ℝ E₀ := ℝ ∙ z
  have hU : Module.finrank ℝ Uᗮ = 2 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    simp [U, finrank_span_singleton hz', hE]
  let D : Uᗮ →ₗ[ℝ] F₀ := (Q.polarBilin z).comp Uᗮ.subtype
  have hDz : Q.polarBilin z z = 0 := by
    rw [Q.polarBilin_apply_apply, QuadraticMap.polar_self, hz, smul_zero]
  have hD_range : D.range = (Q.polarBilin z).range := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨v, t, hv⟩ := exists_orthogonal_add_smul z x
      refine ⟨v, ?_⟩
      change Q.polarBilin z v = Q.polarBilin z x
      rw [← hv, map_add, map_smul, hDz, smul_zero, add_zero]
  have hrank : Module.finrank ℝ D.range = 2 := by
    have hmin := three_dimensional_zero_rank_at_least_two hE hF Q hQ hz hz'
    have hmax := D.finrank_range_le
    rw [hU] at hmax
    rw [← hD_range] at hmin
    omega
  have hDker : D.ker = ⊥ := Submodule.finrank_eq_zero.mp (by
    have h := D.finrank_range_add_finrank_ker
    rw [hrank, hU] at h
    omega)
  let W := D.range
  let e := LinearEquiv.ofInjective D (LinearMap.ker_eq_bot.mp hDker)
  have hWorth : Module.finrank ℝ Wᗮ = 1 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    change Module.finrank ℝ D.range + 1 = Module.finrank ℝ F₀
    rw [hrank, hF]
  let eW : Wᗮ ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (by simp [hWorth])
  let L : F₀ →ₗ[ℝ] ℝ := eW.toLinearMap.comp Wᗮ.orthogonalProjectionOnto.toLinearMap
  have hkill (v : Uᗮ) : L (D v) = 0 := by
    change eW (Wᗮ.orthogonalProjectionOnto (D v)) = 0
    have hmem : D v ∈ W := ⟨v, rfl⟩
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (W.le_orthogonal_orthogonal hmem),
      map_zero]
  let H : QuadraticForm ℝ Uᗮ := L.compQuadraticMap (Q.comp Uᗮ.subtype)
  have heval (x : E₀) :
      ∃ (v : Uᗮ) (t : ℝ), Q x = Q v + t • D v ∧ L (Q x) = H v := by
    obtain ⟨v, t, hv⟩ := quadratic_expansion_on_complement Q hz x
    refine ⟨v, t, hv, ?_⟩
    change Q x = Q v + t • D v at hv
    rw [hv, map_add, map_smul, hkill, smul_zero, add_zero]
    rfl
  have hH : Function.Surjective H := by
    intro y
    let w := eW.symm y
    obtain ⟨x, hx⟩ := hQ (w : F₀)
    obtain ⟨v, t, _, hv⟩ := heval x
    refine ⟨v, ?_⟩
    rw [← hv, hx]
    change eW (Wᗮ.orthogonalProjectionOnto (w : F₀)) = y
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact eW.apply_symm_apply y
  obtain ⟨B, hB, hBzero⟩ := indefinite_binary_null_basis H hU
    (by obtain ⟨x, hx⟩ := hH 1; exact ⟨x, hx ▸ zero_lt_one⟩)
    (by obtain ⟨x, hx⟩ := hH (-1); exact ⟨x, hx ▸ by norm_num⟩)
  let T : F₀ →ₗ[ℝ] Uᗮ := e.symm.toLinearMap.comp W.orthogonalProjectionOnto.toLinearMap
  have hTD (v : Uᗮ) : T (D v) = v := by
    change e.symm (W.orthogonalProjectionOnto (D v)) = v
    change e.symm (W.orthogonalProjectionOnto ((e v : W) : F₀)) = v
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, e.symm_apply_apply]
  have hsign (s : ℝ) : ∃ y : ℝ, ∀ r : ℝ, y ≠ r ^ 2 * s := by
    by_cases hs : 0 ≤ s
    · refine ⟨-1, fun r h ↦ ?_⟩
      linarith [mul_nonneg (sq_nonneg r) hs]
    · refine ⟨1, fun r h ↦ ?_⟩
      linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (le_of_not_ge hs)]
  obtain ⟨u, hu⟩ := hsign (B.repr (T (Q (B 1))) 0)
  obtain ⟨v, hv⟩ := hsign (B.repr (T (Q (B 0))) 1)
  let y := u • B 0 + v • B 1
  obtain ⟨x, hx⟩ := hQ (D y)
  obtain ⟨p, t, hp, hpL⟩ := heval x
  have hp0 : H p = 0 := by rw [← hpL, hx, hkill]
  have hpT : y = T (Q p) + t • p := by
    have hs := congrArg T (hx.symm.trans hp)
    simpa only [hTD, map_add, map_smul] using hs
  have hrepr := B.sum_repr p
  rw [Fin.sum_univ_two] at hrepr
  rcases hBzero p hp0 with h0 | h1
  · have heq : p = B.repr p 1 • B 1 := by simpa [h0] using hrepr.symm
    have h := congrArg (fun r ↦ B.repr r 0) hpT
    unfold y at h
    rw [heq, Submodule.coe_smul, Q.map_smul] at h
    simp at h
    exact hu ((B.repr p) 1) (by simpa [pow_two] using h)
  · have heq : p = B.repr p 0 • B 0 := by simpa [h1] using hrepr.symm
    have h := congrArg (fun r ↦ B.repr r 1) hpT
    unfold y at h
    rw [heq, Submodule.coe_smul, Q.map_smul] at h
    simp at h
    exact hv ((B.repr p) 0) (by simpa [pow_two] using h)

end InnerProduct

theorem selection_of_nonzero_radical
    (Q : QuadraticMap ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 3)))
    (hsur : Function.Surjective Q) {z : EuclideanSpace ℝ (Fin 4)} (hz : z ≠ 0)
    (hzero : QuadraticMap.associated Q z = 0) :
    ∃ s : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4),
      (∀ y, Q (s y) = y) ∧
      ∀ B : Set (EuclideanSpace ℝ (Fin 3)), Bornology.IsBounded B →
        Bornology.IsBounded (s '' B) := by
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := ℝ ∙ z
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have hdim : Module.finrank ℝ Uᗮ = 3 := Submodule.finrank_orthogonal_span_singleton hz
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] Uᗮ :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hdim])
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    Uᗮ.subtype.comp e.toLinearMap
  let P := Q.comp L
  have hL : ∀ x : EuclideanSpace ℝ (Fin 4), Q (x - U.starProjection x) = Q x := by
    intro x
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (U.orthogonalProjectionOnto x).property
    change t • z = U.starProjection x at ht
    have hR : ∀ v, Q (v + t • z) = Q v := by
      intro v
      let B := QuadraticMap.associated Q
      have hBz : B z = 0 := hzero
      have hvz : B v z = 0 := by
        change QuadraticMap.associated Q v z = 0
        rw [Q.associated_isSymm ℝ v z, hzero]
        rfl
      have hv : B (v + t • z) = B v := by rw [map_add, map_smul, hBz, smul_zero, add_zero]
      calc
        Q (v + t • z) = B (v + t • z) (v + t • z) :=
          (Q.associated_eq_self_apply ℝ _).symm
        _ = B v v := by rw [hv, map_add, map_smul, hvz, smul_zero, add_zero]
        _ = Q v := Q.associated_eq_self_apply ℝ _
    simpa only [ht, sub_add_cancel] using (hR (x - U.starProjection x)).symm
  have hPsur : Function.Surjective P := by
    intro y
    obtain ⟨x, rfl⟩ := hsur y
    let v : Uᗮ := ⟨x - U.starProjection x, U.sub_starProjection_mem_orthogonal x⟩
    refine ⟨e.symm v, ?_⟩
    change Q ((e (e.symm v) : Uᗮ) : EuclideanSpace ℝ (Fin 4)) = Q x
    rw [e.apply_symm_apply]
    exact hL x
  have htrivial : ∀ x, P x = 0 → x = 0 :=
    fun _ hx ↦ three_dimensional_surjection_zero_fiber (by simp) (by simp) P hPsur hx
  obtain ⟨s, hs, hbounded⟩ := selection_of_trivial_zero_fiber P htrivial hPsur
  refine ⟨L ∘ s, hs, ?_⟩
  intro B hB
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hbounded B hB)
  refine isBounded_iff_forall_norm_le.mpr ⟨‖L.toContinuousLinearMap‖ * R, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  change ‖L (s y)‖ ≤ _
  exact (L.toContinuousLinearMap.le_opNorm (s y)).trans
    (mul_le_mul_of_nonneg_left (hR _ (mem_image_of_mem s hy)) (norm_nonneg _))


def H1 : Prop :=
  ∀ Q : QuadraticMap ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 3)),
    Function.Surjective Q →
    (∃ z ≠ 0, Q z = 0) →
    (∀ z ≠ 0, QuadraticMap.associated Q z ≠ 0) →
    (∀ z, Q z = 0 → Module.finrank ℝ (LinearMap.range (QuadraticMap.associated Q z)) ≤ 1) →
    ∃ ε R : ℝ, 0 < ε ∧ 0 ≤ R ∧
      ball (0 : EuclideanSpace ℝ (Fin 3)) ε ⊆ Q '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) R

def H2 : Prop :=
  ∀ Q : QuadraticMap ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 3)),
    Function.Surjective Q →
    (∀ z ≠ 0, QuadraticMap.associated Q z ≠ 0) →
    (∀ z, Q z = 0 → ¬ Function.Surjective (QuadraticMap.associated Q z)) →
    (∃ z, Q z = 0 ∧ 1 < Module.finrank ℝ (LinearMap.range (QuadraticMap.associated Q z))) →
    ∃ ε R : ℝ, 0 < ε ∧ 0 ≤ R ∧
      ball (0 : EuclideanSpace ℝ (Fin 3)) ε ⊆ Q '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) R

theorem main : H1 → H2 → type_of% @OMA.S_mo_511197.main := by
  classical
  intro h1 h2 Q hQ
  by_cases htrivial : ∀ z, Q z = 0 → z = 0
  · exact selection_of_trivial_zero_fiber Q htrivial hQ
  by_cases hregular : ∃ z, Q z = 0 ∧ Function.Surjective (QuadraticMap.associated Q z)
  · obtain ⟨z, hz, hsur⟩ := hregular
    exact selection_of_regular_zero Q hz hsur
  by_cases hradical : ∃ z ≠ 0, QuadraticMap.associated Q z = 0
  · obtain ⟨z, hz, hzero⟩ := hradical
    exact selection_of_nonzero_radical Q hQ hz hzero
  have hzero : ∃ z ≠ 0, Q z = 0 := by
    by_contra hz
    apply htrivial
    intro z hz'
    by_contra hz''
    exact hz ⟨z, hz'', hz'⟩
  have hnoradical : ∀ z ≠ 0, QuadraticMap.associated Q z ≠ 0 :=
    fun z hz hzero ↦ hradical ⟨z, hz, hzero⟩
  by_cases hsmall : ∀ z, Q z = 0 →
      Module.finrank ℝ (LinearMap.range (QuadraticMap.associated Q z)) ≤ 1
  · obtain ⟨ε, R, hε, hR, hball⟩ := h1 Q hQ hzero hnoradical hsmall
    exact selection_of_sqrt_bound Q (sqrt_bound_of_ball Q hε hR hball)
  · have hlarge : ∃ z, Q z = 0 ∧
        1 < Module.finrank ℝ (LinearMap.range (QuadraticMap.associated Q z)) := by
      by_contra hn
      apply hsmall
      intro z hz
      exact le_of_not_gt fun hgt ↦ hn ⟨z, hz, hgt⟩
    have hnoregular : ∀ z, Q z = 0 → ¬ Function.Surjective (QuadraticMap.associated Q z) :=
      fun z hz hsur ↦ hregular ⟨z, hz, hsur⟩
    obtain ⟨ε, R, hε, hR, hball⟩ := h2 Q hQ hnoradical hnoregular hlarge
    exact selection_of_sqrt_bound Q (sqrt_bound_of_ball Q hε hR hball)

end OMA.R_mo_511197_R1
