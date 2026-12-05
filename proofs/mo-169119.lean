import OMAStatements.S_mo_169119
import Mathlib

namespace OMA.Mo169119

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isFormalAdjoint_self_of_isSelfAdjoint {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    A.IsFormalAdjoint A := by
  have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp hA] at h

private lemma norm_add_I_smul_sq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (μ : ℝ) (x : A.domain) :
    ‖A x + (Complex.I * (μ : ℂ)) • (x : H)‖ ^ 2 = ‖A x‖ ^ 2 + μ ^ 2 * ‖(x : H)‖ ^ 2 := by
  have hsym := isFormalAdjoint_self_of_isSelfAdjoint hA x x
  have him : (inner ℂ (A x) (x : H)).im = 0 := by
    have hconj : starRingEnd ℂ (inner ℂ (A x) (x : H)) = inner ℂ (A x) (x : H) := by
      rw [inner_conj_symm, hsym]
    have him' := congr_arg Complex.im hconj
    simp only [Complex.conj_im] at him'
    linarith
  have hre : RCLike.re (inner ℂ (A x) ((Complex.I * (μ : ℂ)) • (x : H))) = 0 := by
    rw [inner_smul_right]
    simp [him]
  have hnorm_smul : ‖(Complex.I * (μ : ℂ)) • (x : H)‖ ^ 2 = μ ^ 2 * ‖(x : H)‖ ^ 2 := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  rw [norm_add_sq (𝕜 := ℂ), hre, hnorm_smul]
  ring

private def shiftMap (A : H →ₗ.[ℂ] H) (μ : ℝ) : A.domain →ₗ[ℂ] H where
  toFun x := A x + (Complex.I * (μ : ℂ)) • (x : H)
  map_add' x y := by
    simp only [LinearPMap.map_add, Submodule.coe_add, smul_add]
    abel
  map_smul' c x := by
    simp only [LinearPMap.map_smul, Submodule.coe_smul_of_tower, RingHom.id_apply, smul_add,
      smul_smul, mul_comm c]

omit [CompleteSpace H] in
private lemma shiftMap_apply (A : H →ₗ.[ℂ] H) (μ : ℝ) (x : A.domain) :
    shiftMap A μ x = A x + (Complex.I * (μ : ℂ)) • (x : H) := rfl

private lemma shiftMap_injective {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {μ : ℝ} (hμ : μ ≠ 0) :
    Function.Injective (shiftMap A μ) := by
  intro x y hxy
  have h0 : shiftMap A μ (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hsq := norm_add_I_smul_sq hA μ (x - y)
  rw [← shiftMap_apply, h0, norm_zero, zero_pow two_ne_zero] at hsq
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ
  have hxn2 : ‖((x - y : A.domain) : H)‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖A (x - y)‖, sq_nonneg ‖((x - y : A.domain) : H)‖]
  have hxn : ‖((x - y : A.domain) : H)‖ = 0 := sq_eq_zero_iff.mp hxn2
  have hsub : x - y = 0 := by
    ext
    exact norm_eq_zero.mp hxn
  exact sub_eq_zero.mp hsub

private lemma norm_le_shiftMap {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (μ : ℝ) (x : A.domain) :
    ‖A x‖ ≤ ‖shiftMap A μ x‖ ∧ |μ| * ‖(x : H)‖ ≤ ‖shiftMap A μ x‖ := by
  have hsq := norm_add_I_smul_sq hA μ x
  rw [← shiftMap_apply] at hsq
  constructor
  · have h1 : ‖A x‖ ^ 2 ≤ ‖shiftMap A μ x‖ ^ 2 := by
      rw [hsq]
      nlinarith [sq_nonneg μ, sq_nonneg ‖(x : H)‖]
    nlinarith [norm_nonneg (A x), norm_nonneg (shiftMap A μ x)]
  · have h2 : (|μ| * ‖(x : H)‖) ^ 2 ≤ ‖shiftMap A μ x‖ ^ 2 := by
      rw [mul_pow, sq_abs, hsq]
      nlinarith [sq_nonneg ‖A x‖]
    have hnn : 0 ≤ |μ| * ‖(x : H)‖ := mul_nonneg (abs_nonneg μ) (norm_nonneg _)
    nlinarith [norm_nonneg (shiftMap A μ x)]

private lemma shiftMap_range_isClosed {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {μ : ℝ} (hμ : μ ≠ 0) :
    IsClosed (LinearMap.range (shiftMap A μ) : Set H) := by
  refine IsSeqClosed.isClosed ?_
  intro u w hu htend
  choose x hx using hu
  have hcauchy_u : CauchySeq u := htend.cauchySeq
  have hμ_pos : 0 < |μ| := abs_pos.mpr hμ
  have hcauchy_x : CauchySeq (fun n => (x n : H)) := by
    rw [Metric.cauchySeq_iff] at hcauchy_u ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_u (|μ| * ε) (mul_pos hμ_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdist : dist (u m) (u n) < |μ| * ε := hN m hm n hn
    rw [dist_eq_norm] at hdist ⊢
    have hdiff : shiftMap A μ (x m - x n) = u m - u n := by
      rw [map_sub, hx m, hx n]
    have hbd := (norm_le_shiftMap hA μ (x m - x n)).2
    rw [hdiff, Submodule.coe_sub] at hbd
    have hmul : |μ| * ‖(x m : H) - (x n : H)‖ < |μ| * ε := lt_of_le_of_lt hbd hdist
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hμ_pos)
  have hcauchy_Ax : CauchySeq (fun n => A (x n)) := by
    rw [Metric.cauchySeq_iff] at hcauchy_u ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_u ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdist : dist (u m) (u n) < ε := hN m hm n hn
    rw [dist_eq_norm] at hdist ⊢
    have hdiff : shiftMap A μ (x m - x n) = u m - u n := by
      rw [map_sub, hx m, hx n]
    have hbd := (norm_le_shiftMap hA μ (x m - x n)).1
    rw [hdiff, LinearPMap.map_sub] at hbd
    exact lt_of_le_of_lt hbd hdist
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy_x
  obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hcauchy_Ax
  have hpair : Filter.Tendsto (fun n => ((x n : H), A (x n))) Filter.atTop (nhds (x₀, v₀)) :=
    hx₀.prodMk_nhds hv₀
  have hmem_graph : (x₀, v₀) ∈ A.graph :=
    hA.isClosed.mem_of_tendsto hpair (Filter.Eventually.of_forall fun n => A.mem_graph (x n))
  rw [LinearPMap.mem_graph_iff] at hmem_graph
  obtain ⟨x', hx'1, hx'2⟩ := hmem_graph
  have htend_shift : Filter.Tendsto (fun n => shiftMap A μ (x n)) Filter.atTop
      (nhds (v₀ + (Complex.I * (μ : ℂ)) • x₀)) := by
    exact hv₀.add (hx₀.const_smul (Complex.I * (μ : ℂ)))
  have htend_u' : Filter.Tendsto u Filter.atTop (nhds (v₀ + (Complex.I * (μ : ℂ)) • x₀)) := by
    simpa only [hx] using htend_shift
  have hw_eq : w = v₀ + (Complex.I * (μ : ℂ)) • x₀ := tendsto_nhds_unique htend htend_u'
  refine ⟨x', ?_⟩
  rw [shiftMap_apply, hx'1, hx'2, hw_eq]

private lemma shiftMap_range_orthogonal_eq_bot {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {μ : ℝ} (hμ : μ ≠ 0) :
    (LinearMap.range (shiftMap A μ))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  have horth : ∀ x : A.domain, inner ℂ (shiftMap A μ x) y = 0 := fun x =>
    (Submodule.mem_orthogonal _ _).mp hy _ ⟨x, rfl⟩
  have hinner : ∀ x : A.domain,
      inner ℂ ((Complex.I * (μ : ℂ)) • y) (x : H) = inner ℂ y (A x) := by
    intro x
    have h0 : inner ℂ y (shiftMap A μ x) = 0 := by
      rw [← inner_conj_symm, horth x, map_zero]
    rw [shiftMap_apply, inner_add_right, inner_smul_right] at h0
    rw [inner_smul_left]
    have hstar : starRingEnd ℂ (Complex.I * (μ : ℂ)) = -(Complex.I * (μ : ℂ)) := by
      simp
    rw [hstar]
    linear_combination -h0
  have hy_dom' : y ∈ A.adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists y ⟨(Complex.I * (μ : ℂ)) • y, hinner⟩
  have hy_val' : A.adjoint ⟨y, hy_dom'⟩ = (Complex.I * (μ : ℂ)) • y :=
    LinearPMap.adjoint_apply_eq hA.dense_domain ⟨y, hy_dom'⟩ hinner
  have hAdjEq : A.adjoint = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hy_dom : y ∈ A.domain := hAdjEq ▸ hy_dom'
  have hy_val : A ⟨y, hy_dom⟩ = (Complex.I * (μ : ℂ)) • y := by
    have hle : A.adjoint ≤ A := le_of_eq hAdjEq
    rw [← hle.2 (x := ⟨y, hy_dom'⟩) (y := ⟨y, hy_dom⟩) rfl, hy_val']
  have hsym := isFormalAdjoint_self_of_isSelfAdjoint hA ⟨y, hy_dom⟩ ⟨y, hy_dom⟩
  rw [hy_val, inner_smul_left, inner_smul_right] at hsym
  have hstar : starRingEnd ℂ (Complex.I * (μ : ℂ)) = -(Complex.I * (μ : ℂ)) := by
    simp
  rw [hstar] at hsym
  have h2 : (2 * Complex.I * (μ : ℂ)) * inner ℂ y y = 0 := by
    linear_combination -hsym
  have hcoeff : (2 : ℂ) * Complex.I * (μ : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_
    exact Complex.ofReal_ne_zero.mpr hμ
  have hyy : inner ℂ y y = 0 := (mul_eq_zero.mp h2).resolve_left hcoeff
  exact inner_self_eq_zero.mp hyy

private lemma shiftMap_bijective {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {μ : ℝ} (hμ : μ ≠ 0) :
    Function.Bijective (shiftMap A μ) := by
  refine ⟨shiftMap_injective hA hμ, ?_⟩
  have hcl := shiftMap_range_isClosed hA hμ
  have horth := shiftMap_range_orthogonal_eq_bot hA hμ
  have htop : LinearMap.range (shiftMap A μ) = ⊤ := by
    rw [← hcl.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure,
      horth, Submodule.bot_orthogonal_eq_top]
  intro w
  have hw : w ∈ LinearMap.range (shiftMap A μ) := by
    rw [htop]
    exact Submodule.mem_top
  exact hw

private lemma perturbed_surjective {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hdom : A.domain ≤ B.domain) {a b μ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hμ : μ ≠ 0)
    (hlt : a + b / |μ| < 1)
    (hbd : ∀ x : A.domain, ‖B ⟨x.1, hdom x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖)
    (c : ℂ) (hc : ‖c‖ = 1) :
    ∀ w : H, ∃ x : A.domain, A x + c • B ⟨x.1, hdom x.2⟩ + (Complex.I * (μ : ℂ)) • (x : H) = w := by
  let e : A.domain ≃ₗ[ℂ] H := LinearEquiv.ofBijective (shiftMap A μ) (shiftMap_bijective hA hμ)
  let L : H →ₗ[ℂ] H :=
    { toFun := fun u => c • B ⟨(e.symm u : H), hdom (e.symm u).2⟩
      map_add' := fun u v => by
        have h1 : (⟨(e.symm (u + v) : H), hdom (e.symm (u + v)).2⟩ : B.domain) =
            ⟨(e.symm u : H), hdom (e.symm u).2⟩ + ⟨(e.symm v : H), hdom (e.symm v).2⟩ := by
          ext
          simp [map_add]
        rw [h1, LinearPMap.map_add, smul_add]
      map_smul' := fun r u => by
        have h1 : (⟨(e.symm (r • u) : H), hdom (e.symm (r • u)).2⟩ : B.domain) =
            r • ⟨(e.symm u : H), hdom (e.symm u).2⟩ := by
          ext
          simp [map_smul]
        rw [h1, LinearPMap.map_smul, RingHom.id_apply, smul_comm] }
  have hμ_pos : 0 < |μ| := abs_pos.mpr hμ
  have hC_nonneg : 0 ≤ a + b / |μ| := add_nonneg ha (div_nonneg hb (le_of_lt hμ_pos))
  have hL_bd : ∀ u : H, ‖L u‖ ≤ (a + b / |μ|) * ‖u‖ := by
    intro u
    change ‖c • B ⟨(e.symm u : H), hdom (e.symm u).2⟩‖ ≤ (a + b / |μ|) * ‖u‖
    rw [norm_smul, hc, one_mul]
    have hshift : shiftMap A μ (e.symm u) = u := e.apply_symm_apply u
    have h1 := (norm_le_shiftMap hA μ (e.symm u)).1
    have h2 := (norm_le_shiftMap hA μ (e.symm u)).2
    rw [hshift] at h1 h2
    have h2' : ‖(e.symm u : H)‖ ≤ ‖u‖ / |μ| := (le_div_iff₀' hμ_pos).mpr h2
    calc
      ‖B ⟨(e.symm u : H), hdom (e.symm u).2⟩‖
          ≤ a * ‖A (e.symm u)‖ + b * ‖(e.symm u : H)‖ := hbd (e.symm u)
      _ ≤ a * ‖u‖ + b * (‖u‖ / |μ|) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2' hb)
      _ = (a + b / |μ|) * ‖u‖ := by ring
  let S : H →L[ℂ] H := L.mkContinuous (a + b / |μ|) hL_bd
  have hS_norm : ‖S‖ < 1 :=
    lt_of_le_of_lt (LinearMap.mkContinuous_norm_le L hC_nonneg hL_bd) hlt
  let U : (H →L[ℂ] H)ˣ := Units.oneSub (-S) (by rwa [norm_neg])
  have hU_val : (U : H →L[ℂ] H) = 1 + S := by
    change 1 - (-S) = 1 + S
    rw [sub_neg_eq_add]
  intro w
  let u : H := (↑U⁻¹ : H →L[ℂ] H) w
  refine ⟨e.symm u, ?_⟩
  have hUw : (1 + S) u = w := by
    rw [← hU_val]
    change ((U : H →L[ℂ] H) * (↑U⁻¹ : H →L[ℂ] H)) w = w
    rw [Units.mul_inv]
    rfl
  have hSu : S u = c • B ⟨(e.symm u : H), hdom (e.symm u).2⟩ := rfl
  have heu : A (e.symm u) + (Complex.I * (μ : ℂ)) • (e.symm u : H) = u := e.apply_symm_apply u
  have hsum : u + S u = w := by
    simpa only [add_apply, one_apply_eq_self] using hUw
  have hsum2 : A (e.symm u) + (Complex.I * (μ : ℂ)) • (e.symm u : H) +
      c • B ⟨(e.symm u : H), hdom (e.symm u).2⟩ = w := by
    rw [heu, ← hSu]
    exact hsum
  calc
    A (e.symm u) + c • B ⟨(e.symm u : H), hdom (e.symm u).2⟩ +
        (Complex.I * (μ : ℂ)) • (e.symm u : H)
        = A (e.symm u) + (Complex.I * (μ : ℂ)) • (e.symm u : H) +
            c • B ⟨(e.symm u : H), hdom (e.symm u).2⟩ := by abel
    _ = w := hsum2

end Helpers

end OMA.Mo169119

theorem OMA.solution : type_of% @OMA.S_mo_169119.main := by
  intro H _ _ _ A B hA hB hrel
  rcases hrel with ⟨hdom, a, b, ha0, ha1, hb0, hbd⟩
  have hdom_add : (A + Complex.I • B).domain = A.domain := by
    change A.domain ⊓ B.domain = A.domain
    exact inf_eq_left.mpr hdom
  have hdom_sub : (A - Complex.I • B).domain = A.domain := by
    change A.domain ⊓ B.domain = A.domain
    exact inf_eq_left.mpr hdom
  have hDense : Dense ((A + Complex.I • B).domain : Set H) := by
    rw [hdom_add]
    exact hA.dense_domain
  have hAsym : A.IsFormalAdjoint A := OMA.Mo169119.isFormalAdjoint_self_of_isSelfAdjoint hA
  have hFA : (A + Complex.I • B).IsFormalAdjoint (A - Complex.I • B) := by
    intro x y
    change inner ℂ (A ⟨x.1, x.2.1⟩ + Complex.I • B ⟨x.1, x.2.2⟩) (y : H) =
      inner ℂ (x : H) (A ⟨y.1, y.2.1⟩ - Complex.I • B ⟨y.1, y.2.2⟩)
    rw [inner_add_left, inner_smul_left, inner_sub_right, inner_smul_right]
    rw [hAsym ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩, hB ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩]
    simp [sub_eq_add_neg]
  have hle : A - Complex.I • B ≤ (A + Complex.I • B).adjoint :=
    LinearPMap.IsFormalAdjoint.le_adjoint hDense hFA
  let μ : ℝ := 2 * b / (1 - a) + 1
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hμ_pos : 0 < μ := by
    have : 0 ≤ 2 * b / (1 - a) := div_nonneg (mul_nonneg (by norm_num) hb0) (le_of_lt h1a)
    linarith
  have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
  have hlt_pos : a + b / |μ| < 1 := by
    rw [abs_of_pos hμ_pos]
    have hdiv : b / μ ≤ (1 - a) / 2 := by
      rw [div_le_div_iff₀ hμ_pos (by norm_num : (0 : ℝ) < 2)]
      have hmul : 2 * b = (2 * b / (1 - a)) * (1 - a) := (div_mul_cancel₀ (2 * b) (ne_of_gt h1a)).symm
      nlinarith
    linarith
  have hlt_neg : a + b / |-μ| < 1 := by
    rwa [abs_neg]
  have hsurj_pos := OMA.Mo169119.perturbed_surjective hA hdom ha0 hb0 hμ_ne hlt_pos hbd
    Complex.I Complex.norm_I
  have hsurj_neg := OMA.Mo169119.perturbed_surjective hA hdom ha0 hb0 (neg_ne_zero.mpr hμ_ne)
    hlt_neg hbd (-Complex.I) (by rw [norm_neg, Complex.norm_I])
  have hdom_le : (A + Complex.I • B).adjoint.domain ≤ (A - Complex.I • B).domain := by
    intro y hy
    let z : H := (A + Complex.I • B).adjoint ⟨y, hy⟩
    have hadj : ∀ x : (A + Complex.I • B).domain,
        inner ℂ z (x : H) = inner ℂ y ((A + Complex.I • B) x) :=
      LinearPMap.adjoint_isFormalAdjoint hDense ⟨y, hy⟩
    obtain ⟨y₀, hy₀⟩ := hsurj_neg (z - (Complex.I * (μ : ℂ)) • y)
    have horth_all : ∀ x : A.domain,
        inner ℂ (y - (y₀ : H))
          (A x + Complex.I • B ⟨x.1, hdom x.2⟩ + (Complex.I * (μ : ℂ)) • (x : H)) = 0 := by
      intro x
      let x' : (A + Complex.I • B).domain := ⟨x.1, ⟨x.2, hdom x.2⟩⟩
      have hx'val : (A + Complex.I • B) x' = A x + Complex.I • B ⟨x.1, hdom x.2⟩ := rfl
      have h1 : inner ℂ y (A x + Complex.I • B ⟨x.1, hdom x.2⟩ + (Complex.I * (μ : ℂ)) • (x : H)) =
          inner ℂ (z - (Complex.I * (μ : ℂ)) • y) (x : H) := by
        rw [inner_add_right, ← hx'val, ← hadj x', inner_sub_left, inner_smul_left, inner_smul_right]
        have hstar : starRingEnd ℂ (Complex.I * (μ : ℂ)) = -(Complex.I * (μ : ℂ)) := by
          simp
        rw [hstar]
        ring
      have h2 : inner ℂ (y₀ : H)
          (A x + Complex.I • B ⟨x.1, hdom x.2⟩ + (Complex.I * (μ : ℂ)) • (x : H)) =
          inner ℂ (z - (Complex.I * (μ : ℂ)) • y) (x : H) := by
        rw [← hy₀]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          Complex.ofReal_neg, mul_neg]
        rw [hAsym y₀ x, hB ⟨y₀.1, hdom y₀.2⟩ ⟨x.1, hdom x.2⟩]
        have hstar1 : starRingEnd ℂ (-Complex.I) = Complex.I := by simp
        have hstar2 : starRingEnd ℂ (-(Complex.I * (μ : ℂ))) = Complex.I * (μ : ℂ) := by
          simp
        rw [hstar1, hstar2]
      rw [inner_sub_left, h1, h2, sub_self]
    obtain ⟨x, hx⟩ := hsurj_pos (y - (y₀ : H))
    have hzero : inner ℂ (y - (y₀ : H)) (y - (y₀ : H)) = 0 := by
      simpa [hx] using horth_all x
    have hy_eq : y = (y₀ : H) := sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
    rw [hdom_sub, hy_eq]
    exact y₀.2
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom_le)).symm
