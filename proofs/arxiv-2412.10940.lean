import OMAStatements.S_arxiv_2412_10940

open scoped BigOperators ComplexOrder Matrix InnerProductSpace ENNReal
open MeasureTheory Set Matrix WithLp OMA.S_arxiv_2412_10940

noncomputable section

namespace OMA.Wehrl

local instance (n : ℕ) : MeasurableSpace (SU n) := borel (SU n)
local instance (n : ℕ) : BorelSpace (SU n) := ⟨rfl⟩

private def pairing {ι : Type*} [Fintype ι] (v w : ι → ℂ) : ℂ :=
  star v ⬝ᵥ w

private def projector {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  vecMulVec v (star v)

private lemma pairing_self {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    pairing v v = (↑(∑ i, ‖v i‖ ^ 2) : ℂ) := by
  simp only [pairing, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.ofReal_pow]
  exact Complex.conj_mul' (v i)

private lemma column_unit {n : ℕ} (U : SU n) (j : Fin (n + 2)) :
    ∑ i, ‖U.val i j‖ ^ 2 = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
  have hj := congrArg (fun A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ => A j j) h
  have he : pairing (fun i => U.val i j) (fun i => U.val i j) = 1 := by
    simpa [pairing, dotProduct, Matrix.mul_apply, Matrix.star_apply] using hj
  simpa only [pairing_self, Complex.ofReal_re, Complex.one_re] using congrArg Complex.re he

private lemma tensor_pairing {n m : ℕ} (z w : Fin (n + 2) → ℂ) :
    pairing (tensorPower (m := m) z) (tensorPower (m := m) w) = pairing z w ^ m := by
  simp only [pairing, dotProduct, Pi.star_apply, tensorPower, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (i : Fin (n + 2)) => star (z i) * w i)]
  simp

private lemma tensor_column_unit {n m : ℕ} (U : SU n) :
    pairing (tensorPower (m := m) (fun i => U.val i 0))
      (tensorPower (m := m) (fun i => U.val i 0)) = 1 := by
  rw [tensor_pairing, pairing_self, column_unit, Complex.ofReal_one, one_pow]

private lemma projector_mulVec {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    projector v *ᵥ w = pairing v w • v := by
  ext i
  simp [projector, pairing, vecMulVec_mulVec, mul_comm]

private lemma projector_hermitian {ι : Type*} (v : ι → ℂ) :
    (projector v)ᴴ = projector v := by
  ext i j
  simp [projector, vecMulVec_apply, mul_comm]

private lemma pairing_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℂ) (x : κ → ℂ) (y : ι → ℂ) :
    pairing x (Bᴴ *ᵥ y) = pairing (B *ᵥ x) y := by
  rw [pairing, pairing, dotProduct_mulVec]
  congr 1
  ext i
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, star_sum, star_mul, mul_comm]

private lemma projector_square {ι : Type*} [Fintype ι]
    (v : ι → ℂ) (hv : pairing v v = 1) : projector v * projector v = projector v := by
  unfold projector
  rw [mul_vecMulVec]
  change vecMulVec (projector v *ᵥ v) (star v) = _
  rw [projector_mulVec, hv, one_smul]

private lemma trace_mul_projector {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    (A * projector v).trace = pairing v (A *ᵥ v) := by
  rw [projector, mul_vecMulVec, trace_vecMulVec, dotProduct_comm, pairing]

private lemma complement_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : ι → ℂ) (hv : pairing v v = 1) :
    let B := 1 - projector v
    (Bᴴ * A * B).trace = A.trace - pairing v (A *ᵥ v) := by
  dsimp only
  have hB : (1 - projector v) * (1 - projector v) = 1 - projector v := by
    rw [sub_mul, one_mul, mul_sub, mul_one, projector_square v hv, sub_self, sub_zero]
  rw [conjTranspose_sub, conjTranspose_one, projector_hermitian, trace_mul_comm,
    ← mul_assoc, hB, trace_mul_comm, mul_sub, mul_one, trace_sub, trace_mul_projector]

private lemma pairing_mem_interval {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (ht : A.trace = 1)
    (v : ι → ℂ) (hv : pairing v v = 1) :
    (pairing v (A *ᵥ v)).re ∈ Icc (0 : ℝ) 1 := by
  classical
  refine ⟨(Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).1, ?_⟩
  have hp := (hA.conjTranspose_mul_mul_same (1 - projector v)).trace_nonneg
  rw [complement_trace A v hv, ht] at hp
  have hr := (Complex.nonneg_iff.mp hp).1
  simpa [sub_nonneg] using hr

private lemma eq_projector_of_pairing_eq_one {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (ht : A.trace = 1)
    (v : ι → ℂ) (hv : pairing v v = 1) (he : (pairing v (A *ᵥ v)).re = 1) :
    A = projector v := by
  classical
  have hq : pairing v (A *ᵥ v) = 1 := by
    apply Complex.ext he
    exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).2.symm
  let B : Matrix ι ι ℂ := 1 - projector v
  have hzero : Bᴴ * A * B = 0 := by
    apply (hA.conjTranspose_mul_mul_same B).trace_eq_zero_iff.mp
    change ((1 - projector v)ᴴ * A * (1 - projector v)).trace = 0
    rw [complement_trace A v hv, ht, hq, sub_self]
  have hAB : A * B = 0 := by
    ext i j
    let x : ι → ℂ := Pi.single j 1
    have h := congrArg (fun M : Matrix ι ι ℂ => pairing x (M *ᵥ x)) hzero
    rw [← mulVec_mulVec, ← mulVec_mulVec, pairing_adjoint] at h
    have hz : pairing (B *ᵥ x) (A *ᵥ (B *ᵥ x)) = 0 := by
      simpa [pairing] using h
    have hz' := (hA.dotProduct_mulVec_zero_iff _).mp hz
    rw [mulVec_mulVec] at hz'
    simpa [x] using congrFun hz' i
  have hright : A = A * projector v := by
    change A * (1 - projector v) = 0 at hAB
    rwa [mul_sub, mul_one, sub_eq_zero] at hAB
  have hleft : A = projector v * A := by
    have hh := congrArg conjTranspose hright
    simpa only [conjTranspose_mul, hA.isHermitian.eq, projector_hermitian] using hh
  calc
    A = projector v * (A * projector v) := by
      conv_lhs => rw [hleft]
      rw [← hright]
    _ = projector v := by
      rw [show A * projector v = vecMulVec (A *ᵥ v) (star v) from
        mul_vecMulVec A v (star v), mul_vecMulVec, projector_mulVec, hq, one_smul]
      rfl

private lemma husimi_mem_interval {n m : ℕ} {ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (U : SU n) : husimi ρ U ∈ Icc (0 : ℝ) 1 :=
  pairing_mem_interval hρ ht _ (tensor_column_unit U)

private lemma coherent_of_husimi_eq_one {n m : ℕ}
    {ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (U : SU n) (h : husimi ρ U = 1) :
    ∃ z : Fin (n + 2) → ℂ, (∑ i, ‖z i‖ ^ 2) = 1 ∧ ρ = coherentMatrix z :=
  ⟨_, column_unit U 0, eq_projector_of_pairing_eq_one hρ ht _ (tensor_column_unit U) h⟩

private theorem compact_su (n : ℕ) : CompactSpace (SU n) := by
  classical
  apply isCompact_iff_compactSpace.mp
  change IsCompact (↑(Matrix.specialUnitaryGroup (Fin (n + 2)) ℂ) :
    Set (Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ))
  have hc : IsClosed (↑(Matrix.specialUnitaryGroup (Fin (n + 2)) ℂ) :
    Set (Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) := by
    change IsClosed {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ |
      A ∈ Matrix.unitaryGroup (Fin (n + 2)) ℂ ∧ A.det = 1}
    simp_rw [Matrix.mem_unitaryGroup_iff']
    change IsClosed ({A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ | star A * A = 1} ∩
      {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ | A.det = 1})
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (continuous_id.matrix_det) continuous_const)
  have hball : IsCompact {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ |
      ∀ i j, A i j ∈ Metric.closedBall 0 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  refine hball.of_isClosed_subset hc ?_
  intro A hA i j
  have hb : ∑ i', ‖A i' j‖ ^ 2 = 1 := column_unit (⟨A, hA⟩ : SU n) j
  have hle : ‖A i j‖ ^ 2 ≤ 1 := by
    rw [← hb]
    exact Finset.single_le_sum (f := fun i' => ‖A i' j‖ ^ 2)
      (fun i' _ => sq_nonneg _) (Finset.mem_univ i)
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    (show ‖A i j‖ ≤ 1 by nlinarith [norm_nonneg (A i j)])

private lemma continuous_husimi {n m : ℕ}
    (ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ) : Continuous (husimi ρ) := by
  unfold husimi
  dsimp only [dotProduct, Matrix.mulVec, tensorPower]
  have hv (i : TensorIndex n m) :
      Continuous (fun U : SU n => ∏ l, U.val (i l) 0) := by
    exact continuous_finsetProd _ fun l _ => continuous_subtype_val.matrix_elem (i l) 0
  apply Complex.continuous_re.comp
  apply continuous_finsetSum
  intro i _
  exact (hv i).star.mul <| continuous_finsetSum _ fun j _ => continuous_const.mul (hv j)

private lemma pairing_conj {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    pairing v w = star (pairing w v) := by
  simp [pairing, dotProduct, star_sum, star_mul, mul_comm]

private lemma pairing_projector {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    pairing v (projector w *ᵥ v) = (↑(‖pairing w v‖ ^ 2) : ℂ) := by
  rw [projector_mulVec, pairing, dotProduct_smul]
  change pairing w v * pairing v w = _
  rw [pairing_conj v w, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma husimi_coherent {n m : ℕ} (z : Fin (n + 2) → ℂ) (U : SU n) :
    husimi (coherentMatrix (m := m) z) U = ‖pairing z (fun i => U.val i 0)‖ ^ (2 * m) := by
  let v : TensorIndex n m → ℂ := tensorPower (fun i => U.val i 0)
  let w : TensorIndex n m → ℂ := tensorPower z
  change (pairing v (projector w *ᵥ v)).re = _
  rw [pairing_projector, Complex.ofReal_re]
  simp only [v, w, tensor_pairing, norm_pow]
  rw [← pow_mul, mul_comm m 2]

private instance su_secondCountable (n : ℕ) : SecondCountableTopology (SU n) := by
  change SecondCountableTopology ({x : Fin (n + 2) → Fin (n + 2) → ℂ |
    x ∈ Matrix.specialUnitaryGroup (Fin (n + 2)) ℂ} : Set _)
  infer_instance

private instance su_topologicalGroup (n : ℕ) : IsTopologicalGroup (SU n) where
  continuous_mul := by
    exact ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_inv := by
    exact (continuous_subtype_val.matrix_conjTranspose).subtype_mk _

private lemma probability_haar {n : ℕ} (μ : Measure (SU n)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] : μ.IsHaarMeasure := by
  let := compact_su n
  exact μ.isHaarMeasure_of_isCompact_nonempty_interior univ isCompact_univ
    (by simp) (by simp) (by simp)

private lemma exists_first_column {n : ℕ} (z : Fin (n + 2) → ℂ)
    (hz : ∑ i, ‖z i‖ ^ 2 = 1) : ∃ U : SU n, (fun i => U.val i 0) = z := by
  classical
  let ι := Fin (n + 2)
  let a := EuclideanSpace.basisFun ι ℂ
  let v : EuclideanSpace ℂ ι := toLp 2 z
  have hn : ‖v‖ = 1 := by
    have := EuclideanSpace.norm_sq_eq v
    change ‖v‖ ^ 2 = _ at this
    rw [show (∑ i, ‖v.ofLp i‖ ^ 2) = 1 from hz] at this
    nlinarith [norm_nonneg v]
  have hO : Orthonormal ℂ (({0} : Set ι).domRestrict (fun _ => v)) := by
    have : Subsingleton ↥({0} : Set ι) := Set.subsingleton_singleton.coe_sort
    exact orthonormal_subsingleton_iff.mpr fun _ => hn
  obtain ⟨b, hb⟩ := hO.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have h0 : b 0 = v := hb 0 (mem_singleton _)
  let V := a.toBasis.toMatrix b
  have hV : V ∈ Matrix.unitaryGroup ι ℂ := a.toMatrix_orthonormalBasis_mem_unitary b
  let D : ι → ℂ := fun i => if i = 1 then star V.det else 1
  have hdet := (Matrix.det_of_mem_unitary hV).1
  have hdet' := (Matrix.det_of_mem_unitary hV).2
  have hdiag : Matrix.diagonal D ∈ Matrix.unitaryGroup ι ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    ext i
    by_cases hi : i = 1
    · simpa only [D, Pi.star_apply, if_pos hi, star_star] using hdet'
    · simp [D, hi]
  have hu : V * Matrix.diagonal D ∈ Matrix.specialUnitaryGroup ι ℂ := by
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨mul_mem hV hdiag, ?_⟩
    rw [det_mul, det_diagonal]
    have hD : ∏ i, D i = star V.det := Fintype.prod_ite_eq' 1 (fun _ => star V.det)
    rw [hD]
    exact hdet'
  refine ⟨⟨V * Matrix.diagonal D, hu⟩, ?_⟩
  ext i
  have h01 : (0 : ι) ≠ 1 := by
    exact Fin.zero_ne_one
  change (V * Matrix.diagonal D) i 0 = z i
  rw [Matrix.mul_diagonal]
  simp only [D, if_neg h01, mul_one]
  change ((a.repr (b 0)) i) = z i
  rw [h0]
  exact EuclideanSpace.basisFun_repr ι ℂ v i

/-! Convexity on the closed interval and the equality condition. -/

private lemma supporting_slope {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Icc 0 1) Φ)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ d : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, Φ c + d * (x - c) ≤ Φ x := by
  have hc' : c ∈ interior (Icc (0 : ℝ) 1) := by simpa using hc
  refine ⟨derivWithin Φ (Ioi c) c, ?_⟩
  intro x hx
  rcases lt_trichotomy x c with hxc | rfl | hcx
  · have h := (hΦ.slope_le_leftDeriv_of_mem_interior hx hc' hxc).trans
      (hΦ.leftDeriv_le_rightDeriv_of_mem_interior hc')
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxc)] at h
    linarith
  · simp
  · have h := hΦ.rightDeriv_le_slope_of_mem_interior hc' hx hcx
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hcx)] at h
    linarith

private lemma conv_bounded {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Icc 0 1) Φ) :
    ∃ C : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ‖Φ x‖ ≤ C := by
  obtain ⟨d, hd⟩ := supporting_slope hΦ (c := 1 / 2) (by norm_num)
  refine ⟨|Φ 0| + |Φ 1| + |Φ (1 / 2)| + 2 * |d|, ?_⟩
  intro x hx
  have hlo := hd (x) hx
  have hup := hΦ.le_max_of_mem_Icc (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) hx
  have habs : |x - 1 / 2| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hprod : -( |d| : ℝ) ≤ d * (x - 1 / 2) := by
    have h := mul_le_mul_of_nonneg_left habs (abs_nonneg d)
    rw [mul_one, ← abs_mul] at h
    exact (abs_le.mp h).1
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le (Φ (1 / 2)), abs_nonneg (Φ 0), abs_nonneg (Φ 1), abs_nonneg d]
  · have hmax : max (Φ 0) (Φ 1) ≤ |Φ 0| + |Φ 1| :=
      max_le (by linarith [le_abs_self (Φ 0), abs_nonneg (Φ 1)])
        (by linarith [le_abs_self (Φ 1), abs_nonneg (Φ 0)])
    linarith [hup.trans hmax, abs_nonneg (Φ (1 / 2)), abs_nonneg d]

private lemma conv_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (hfI : ∀ᵐ x ∂μ, f x ∈ Icc (0 : ℝ) 1) {Φ : ℝ → ℝ}
    (hΦ : ConvexOn ℝ (Icc 0 1) Φ) :
    Integrable (fun x => Φ (f x)) μ := by
  classical
  have hc : ContinuousOn Φ (Ioo (0 : ℝ) 1) := by
    simpa using hΦ.continuousOn_interior
  let F := (Ioo (0 : ℝ) 1).piecewise Φ (fun _ => 0)
  let Ψ := fun x => F x + (if x = 0 then Φ 0 else if x = 1 then Φ 1 else 0)
  have hΨ : Measurable Ψ := by
    have h₀ : Measurable F :=
      hc.measurable_piecewise continuousOn_const measurableSet_Ioo
    have h₁ : Measurable (fun x : ℝ => if x = 1 then Φ 1 else 0) :=
      Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
    have h₂ : Measurable (fun x : ℝ => if x = 0 then Φ 0 else if x = 1 then Φ 1 else 0) :=
      Measurable.ite (measurableSet_singleton _) measurable_const h₁
    exact h₀.add h₂
  have heq : (fun x => Φ (f x)) =ᵐ[μ] Ψ ∘ f := by
    filter_upwards [hfI] with x hx
    by_cases h0 : f x = 0
    · simp [Ψ, F, h0]
    by_cases h1 : f x = 1
    · simp [Ψ, F, h1]
    have h : f x ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩
    simp [Ψ, F, h, h0, h1]
  obtain ⟨C, hC⟩ := conv_bounded hΦ
  refine Integrable.of_bound ((hΨ.comp hf).aestronglyMeasurable.congr heq.symm) C ?_
  filter_upwards [hfI] with x hx using hC (f x) hx

private lemma convex_split {Φ : ℝ → ℝ} (hΦ : StrictConvexOn ℝ (Icc 0 1) Φ)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ F G : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) F ∧ ConvexOn ℝ (Icc 0 1) G ∧
      (∀ x, Φ x = F x + G x) ∧ (∀ x ≤ c, G x = 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ G x) ∧ (∀ x ∈ Icc (0 : ℝ) 1, c < x → 0 < G x) := by
  let S := Icc (0 : ℝ) 1
  have hS : Convex ℝ S := convex_Icc _ _
  have hcS : c ∈ S := Ioo_subset_Icc_self hc
  obtain ⟨d, hd⟩ := supporting_slope hΦ.convexOn hc
  let L : ℝ → ℝ := fun x => Φ c + d * (x - c)
  let Ψ : ℝ → ℝ := Φ - L
  have hL : ConvexOn ℝ S L ∧ ConcaveOn ℝ S L := by
    constructor <;> refine ⟨hS, ?_⟩ <;> intro x hx y hy a b ha hb hab <;>
      dsimp [L, smul_eq_mul] <;> rw [show b = 1 - a by linarith] <;> ring_nf <;> exact le_rfl
  have hΨ : StrictConvexOn ℝ S Ψ := hΦ.sub_concaveOn hL.2
  have hΨc : Ψ c = 0 := by simp [Ψ, L]
  have hΨn : ∀ x ∈ S, 0 ≤ Ψ x := fun x hx => sub_nonneg.mpr (hd x hx)
  have hΨp : ∀ x ∈ S, c < x → 0 < Ψ x := by
    intro x hx hcx
    have hm := hS hcS hx (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hstrict := hΨ.2
    have he := @hstrict c hcS x hx hcx.ne (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have hn := hΨn _ hm
    simp only [hΨc, smul_eq_mul, mul_zero, zero_add] at he hn
    linarith
  have hanti : AntitoneOn Ψ (Icc 0 c) := by
    intro x hx y hy hxy
    have hxS : x ∈ S := ⟨hx.1, hx.2.trans hc.2.le⟩
    have h := hΨ.convexOn.le_max_of_mem_Icc hxS hcS (show y ∈ Icc x c from ⟨hxy, hy.2⟩)
    simpa [hΨc, max_eq_left (hΨn x hxS)] using h
  have hmono : MonotoneOn Ψ (Icc c 1) := by
    intro x hx y hy hxy
    have hyS : y ∈ S := ⟨hc.1.le.trans hy.1, hy.2⟩
    have h := hΨ.convexOn.le_max_of_mem_Icc hcS hyS (show x ∈ Icc c y from ⟨hx.1, hxy⟩)
    simpa [hΨc, max_eq_right (hΨn y hyS)] using h
  have hmin : (fun t => min t c) '' S ⊆ Icc (0 : ℝ) c := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨le_min hx.1 hc.1.le, min_le_right _ _⟩
  have hmax : (fun t => max t c) '' S ⊆ Icc c (1 : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨le_max_right _ _, max_le hx.2 hc.2.le⟩
  have hminS : (fun t => min t c) '' S ⊆ S := hmin.trans
    (fun _ hx => ⟨hx.1, hx.2.trans hc.2.le⟩)
  have hmaxS : (fun t => max t c) '' S ⊆ S := hmax.trans
    (fun _ hx => ⟨hc.1.le.trans hx.1, hx.2⟩)
  have hlo : ConcaveOn ℝ S (fun x => min x c) :=
    (concaveOn_id hS).inf (concaveOn_const c hS)
  have hhi : ConvexOn ℝ S (fun x => max x c) :=
    (convexOn_id hS).sup (convexOn_const c hS)
  have hmin_image : (fun x => min x c) '' S = Icc (0 : ℝ) c := by
    refine hmin.antisymm ?_
    intro x hx
    exact ⟨x, ⟨hx.1, hx.2.trans hc.2.le⟩, min_eq_left hx.2⟩
  have hmax_image : (fun x => max x c) '' S = Icc c (1 : ℝ) := by
    refine hmax.antisymm ?_
    intro x hx
    exact ⟨x, ⟨hc.1.le.trans hx.1, hx.2⟩, max_eq_left hx.1⟩
  have hloc := (hΨ.convexOn.subset hminS (hmin_image ▸ convex_Icc 0 c)).comp_concaveOn
    hlo (hanti.mono hmin)
  have hhic := (hΨ.convexOn.subset hmaxS (hmax_image ▸ convex_Icc c 1)).comp
    hhi (hmono.mono hmax)
  refine ⟨fun x => Ψ (min x c) + L x, fun x => Ψ (max x c), hloc.add hL.1, hhic,
    ?_, ?_, ?_, ?_⟩
  · intro x
    rcases le_total x c with h | h
    · simp [min_eq_left h, max_eq_right h, hΨc, Ψ]
    · simp [min_eq_right h, max_eq_left h, hΨc, Ψ]
  · intro x h
    simpa only [max_eq_right h] using hΨc
  · intro x hx
    exact hΨn _ ⟨hc.1.le.trans (le_max_right _ _), max_le hx.2 hc.2.le⟩
  · intro x hx h
    simpa [max_eq_left h.le] using hΨp x hx h

private lemma coherent_integral_rotation {n m : ℕ} (μ : Measure (SU n)) [μ.IsMulLeftInvariant]
    (Φ : ℝ → ℝ) (z : Fin (n + 2) → ℂ) (hz : ∑ i, ‖z i‖ ^ 2 = 1) :
    (∫ U : SU n, Φ (husimi (coherentMatrix (m := m) z) U) ∂μ) =
      ∫ U : SU n, Φ ((‖U.val 0 0‖ ^ 2) ^ m) ∂μ := by
  obtain ⟨G, rfl⟩ := exists_first_column z hz
  calc
    _ = ∫ U : SU n, Φ ((‖(G⁻¹ * U).val 0 0‖ ^ 2) ^ m) ∂μ := by
      apply integral_congr_ae
      filter_upwards with U
      rw [husimi_coherent, ← pow_mul]
      rfl
    _ = _ := integral_mul_left_eq_self (fun U : SU n => Φ ((‖U.val 0 0‖ ^ 2) ^ m)) G⁻¹

/-- Split the strictly convex integrand at a point above the smaller maximum, as in
    Nicola, Riccardi and Tilli, arXiv:2412.10940, Theorem 1.2. -/
private lemma strict_of_convex_order {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {f g : α → ℝ} (hf : Measurable f) (hg : Continuous g)
    (hfI : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hgI : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hg1 : ∃ x, g x = 1)
    (horder : ∀ H : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) H →
      (∫ x, H (f x) ∂μ) ≤ ∫ x, H (g x) ∂μ)
    {Φ : ℝ → ℝ} (hΦ : StrictConvexOn ℝ (Icc 0 1) Φ)
    {T : ℝ} (hT : T < 1) (hfT : ∀ x, f x ≤ T) :
    (∫ x, Φ (f x) ∂μ) < ∫ x, Φ (g x) ∂μ := by
  obtain ⟨x₀, hx₀⟩ := hg1
  obtain ⟨c, hc, hc'⟩ := exists_between (max_lt (show (0 : ℝ) < 1 by norm_num) hT)
  have hcI : c ∈ Ioo (0 : ℝ) 1 := ⟨(le_max_left 0 T).trans_lt hc, hc'⟩
  have hcT := (le_max_right 0 T).trans hc.le
  obtain ⟨F, G, hF, hG, hsplit, hG0, hGn, hGp⟩ := convex_split hΦ hcI
  have hgpos : 0 < ∫ x, G (g x) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => hGn _ (hgI x))
      (conv_integrable hg.measurable (Filter.Eventually.of_forall hgI) hG)]
    have ho : IsOpen {x | c < g x} := isOpen_lt continuous_const hg
    have hne : ({x | c < g x} : Set α).Nonempty := ⟨x₀, by simpa [hx₀] using hc'⟩
    exact (ho.measure_pos μ hne).trans_le <| measure_mono fun x hx =>
      (hGp _ (hgI x) hx).ne'
  have hfzero : (∫ x, G (f x) ∂μ) = 0 := by
    simp [hG0 _ ((hfT _).trans hcT)]
  have split_integral (k : α → ℝ) (hk : Measurable k)
      (hkI : ∀ x, k x ∈ Icc (0 : ℝ) 1) :
      (∫ x, Φ (k x) ∂μ) = (∫ x, F (k x) ∂μ) + ∫ x, G (k x) ∂μ := by
    simp_rw [hsplit]
    exact integral_add (conv_integrable hk (Filter.Eventually.of_forall hkI) hF)
      (conv_integrable hk (Filter.Eventually.of_forall hkI) hG)
  rw [split_integral f hf hfI, split_integral g hg.measurable hgI, hfzero, add_zero]
  exact (horder F hF).trans_lt (lt_add_of_pos_right _ hgpos)

private def reference {n : ℕ} (m : ℕ) (U : SU n) : ℝ := (‖U.val 0 0‖ ^ 2) ^ m

private lemma reference_unit {n m : ℕ} (U : SU n) : reference m U ∈ Icc (0 : ℝ) 1 := by
  have hc : ‖U.val 0 0‖ ^ 2 ≤ 1 := by
    rw [← column_unit U 0]
    exact Finset.single_le_sum (f := fun i => ‖U.val i 0‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
  exact ⟨by unfold reference; positivity, pow_le_one₀ (sq_nonneg _) hc⟩

private lemma reference_continuous (n m : ℕ) : Continuous (reference (n := n) m) :=
  ((continuous_subtype_val.matrix_elem 0 0).norm.pow 2).pow m

private lemma coherent_of_reference_equality {n m : ℕ} (μ : Measure (SU n))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (horder : ∀ Φ : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) Φ →
      (∫ U : SU n, Φ (husimi ρ U) ∂μ) ≤ ∫ U : SU n, Φ (reference m U) ∂μ)
    {Φ : ℝ → ℝ} (hΦ : StrictConvexOn ℝ (Icc 0 1) Φ)
    (heq : (∫ U : SU n, Φ (husimi ρ U) ∂μ) = ∫ U : SU n, Φ (reference m U) ∂μ) :
    ∃ z : Fin (n + 2) → ℂ, (∑ i, ‖z i‖ ^ 2) = 1 ∧ ρ = coherentMatrix z := by
  let := compact_su n
  let := probability_haar μ
  obtain ⟨U, _, hU⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := SU n))
    (continuous_husimi ρ).continuousOn
  have htU := (husimi_mem_interval hρ ht U).2
  rcases htU.eq_or_lt with he | hlt
  · exact coherent_of_husimi_eq_one hρ ht U he
  · have hs := strict_of_convex_order (μ := μ) (continuous_husimi ρ).measurable
      (reference_continuous n m) (husimi_mem_interval hρ ht) reference_unit
      ⟨1, by simp [reference]⟩ horder hΦ hlt fun X => hU (mem_univ X)
    exact (ne_of_lt hs heq).elim

/-! The first-coordinate law obtained by slicing the complex Euclidean ball. -/

private def quadraticNorm {k : ℕ} (x : Fin k → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

private lemma quadraticNorm_nonneg {k : ℕ} (x : Fin k → ℂ) : 0 ≤ quadraticNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma quadraticNorm_continuous (k : ℕ) : Continuous (quadraticNorm (k := k)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma quadraticNorm_smul {k : ℕ} (t : ℝ) (x : Fin k → ℂ) :
    quadraticNorm (t • x) = t ^ 2 * quadraticNorm x := by
  simp only [quadraticNorm, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum,
    Real.norm_eq_abs, sq_abs]

private lemma volume_normSq_lt (a : ℝ) :
    (volume : Measure ℂ) {z | ‖z‖ ^ 2 < a} = ENNReal.ofReal a * NNReal.pi := by
  rcases le_or_gt a 0 with ha | ha
  · have hs : {z : ℂ | ‖z‖ ^ 2 < a} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun z hz => (not_lt_of_ge (ha.trans (sq_nonneg ‖z‖))) hz
    simp [hs, ENNReal.ofReal_eq_zero.mpr ha]
  · have hs : {z : ℂ | ‖z‖ ^ 2 < a} = Metric.ball 0 (Real.sqrt a) := by
      ext z
      simp only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
      exact Real.lt_sqrt (norm_nonneg z) |>.symm
    rw [hs, Complex.volume_ball, ← ENNReal.ofReal_pow (Real.sqrt_nonneg a), Real.sq_sqrt ha.le]

private lemma volume_normSq_le {a : ℝ} (ha : 0 ≤ a) :
    (volume : Measure ℂ) {z | ‖z‖ ^ 2 ≤ a} = ENNReal.ofReal a * NNReal.pi := by
  have hs : {z : ℂ | ‖z‖ ^ 2 ≤ a} = Metric.closedBall 0 (Real.sqrt a) := by
    ext z
    simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    exact (Real.le_sqrt (norm_nonneg z) ha).symm
  rw [hs, Complex.volume_closedBall, ← ENNReal.ofReal_pow (Real.sqrt_nonneg a), Real.sq_sqrt ha]

private lemma volume_normSq_between {a b : ℝ} (ha : 0 ≤ a) :
    (volume : Measure ℂ) {z | a < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < b} =
      ENNReal.ofReal (b - a) * NNReal.pi := by
  rcases le_or_gt b a with hab | hab
  · have hs : {z : ℂ | a < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < b} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun z hz => (not_lt_of_ge hab) (hz.1.trans hz.2)
    simp [hs, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hab)]
  · have hs : {z : ℂ | a < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < b} =
        {z | ‖z‖ ^ 2 < b} \ {z | ‖z‖ ^ 2 ≤ a} := by
      ext z
      simp [and_comm]
    have hsub : {z : ℂ | ‖z‖ ^ 2 ≤ a} ⊆ {z | ‖z‖ ^ 2 < b} :=
      fun _ hz => lt_of_le_of_lt hz hab
    have hm : MeasurableSet {z : ℂ | ‖z‖ ^ 2 ≤ a} :=
      measurableSet_le (continuous_norm.pow 2).measurable measurable_const
    have hf : (volume : Measure ℂ) {z | ‖z‖ ^ 2 ≤ a} ≠ ∞ := by
      rw [volume_normSq_le ha]
      finiteness
    rw [hs, measure_sdiff hsub hm.nullMeasurableSet hf, volume_normSq_lt, volume_normSq_le ha,
      ENNReal.ofReal_sub b ha, ENNReal.sub_mul (fun _ _ => ENNReal.coe_ne_top)]

private def vectorBall (k : ℕ) : Set (Fin k → ℂ) := {x | quadraticNorm x < 1}

private lemma vectorBall_isOpen (k : ℕ) : IsOpen (vectorBall k) :=
  isOpen_lt (quadraticNorm_continuous k) continuous_const

private lemma vectorBall_volume_ne_zero (k : ℕ) :
    (volume : Measure (Fin k → ℂ)) (vectorBall k) ≠ 0 := by
  exact ((vectorBall_isOpen k).measure_pos volume ⟨0, by simp [vectorBall, quadraticNorm]⟩).ne'

private lemma vectorBall_volume_ne_top (k : ℕ) :
    (volume : Measure (Fin k → ℂ)) (vectorBall k) ≠ ∞ := by
  classical
  have hs : vectorBall k ⊆ {x : Fin k → ℂ | ∀ i, x i ∈ Metric.closedBall 0 1} := by
    intro x hx i
    have hi := Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hx' : quadraticNorm x < 1 := hx
    dsimp only [quadraticNorm] at hx'
    nlinarith [norm_nonneg (x i)]
  have hc : IsCompact {x : Fin k → ℂ | ∀ i, x i ∈ Metric.closedBall 0 1} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  exact ((measure_mono hs).trans_lt hc.measure_lt_top).ne

private def vectorTail {k : ℕ} (t : ℝ) : Set (Fin (k + 1) → ℂ) :=
  {x | t * quadraticNorm x < ‖x 0‖ ^ 2}

private lemma vectorTail_isOpen (k : ℕ) (t : ℝ) : IsOpen (vectorTail (k := k) t) :=
  isOpen_lt (continuous_const.mul (quadraticNorm_continuous _)) ((continuous_apply 0).norm.pow 2)

private lemma vectorBall_sections (k : ℕ) :
    (volume : Measure (Fin (k + 1) → ℂ)) (vectorBall (k + 1)) =
      ∫⁻ y : Fin k → ℂ, ENNReal.ofReal (1 - quadraticNorm y) * NNReal.pi := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℂ) 0
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ 0
  let S : Set (ℂ × (Fin k → ℂ)) := {p | ‖p.1‖ ^ 2 + quadraticNorm p.2 < 1}
  have hS : MeasurableSet S := (isOpen_lt
      ((continuous_fst.norm.pow 2).add ((quadraticNorm_continuous _).comp continuous_snd))
      continuous_const).measurableSet
  have hpre : e ⁻¹' S = vectorBall (k + 1) := by
    ext x
    change ‖x 0‖ ^ 2 + (∑ i : Fin k, ‖x i.succ‖ ^ 2) < 1 ↔ quadraticNorm x < 1
    rw [quadraticNorm, Fin.sum_univ_succ]
  rw [← hpre, ← Measure.map_apply he.measurable hS, he.map_eq]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS]
  apply lintegral_congr
  intro y
  have hsec : {x : ℂ | (x, y) ∈ S} = {x | ‖x‖ ^ 2 < 1 - quadraticNorm y} := by
    ext x
    change ‖x‖ ^ 2 + quadraticNorm y < 1 ↔ ‖x‖ ^ 2 < 1 - quadraticNorm y
    exact lt_sub_iff_add_lt.symm
  change (volume : Measure ℂ) {x | (x, y) ∈ S} = _
  rw [hsec, volume_normSq_lt]

private lemma vectorTail_sections (k : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    (volume : Measure (Fin (k + 1) → ℂ)) (vectorBall (k + 1) ∩ vectorTail t) =
      ∫⁻ y : Fin k → ℂ, ENNReal.ofReal (1 - quadraticNorm y / (1 - t)) * NNReal.pi := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℂ) 0
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ 0
  let S : Set (ℂ × (Fin k → ℂ)) :=
    {p | ‖p.1‖ ^ 2 + quadraticNorm p.2 < 1 ∧ t * (‖p.1‖ ^ 2 + quadraticNorm p.2) < ‖p.1‖ ^ 2}
  have hc : Continuous (fun p : ℂ × (Fin k → ℂ) => ‖p.1‖ ^ 2 + quadraticNorm p.2) :=
    (continuous_fst.norm.pow 2).add ((quadraticNorm_continuous _).comp continuous_snd)
  have hS : MeasurableSet S :=
    (isOpen_lt hc continuous_const).measurableSet.inter
      (isOpen_lt (continuous_const.mul hc) (continuous_fst.norm.pow 2)).measurableSet
  have hpre : e ⁻¹' S = vectorBall (k + 1) ∩ vectorTail t := by
    ext x
    have h : quadraticNorm x = ‖x 0‖ ^ 2 + quadraticNorm (fun i : Fin k => x i.succ) :=
      Fin.sum_univ_succ _
    change (‖x 0‖ ^ 2 + quadraticNorm (fun i : Fin k => x i.succ) < 1 ∧
      t * (‖x 0‖ ^ 2 + quadraticNorm (fun i : Fin k => x i.succ)) < ‖x 0‖ ^ 2) ↔ _
    change _ ↔ quadraticNorm x < 1 ∧ t * quadraticNorm x < ‖x 0‖ ^ 2
    rw [h]
  calc
    _ = (volume : Measure (ℂ × (Fin k → ℂ))) S := by
      rw [← he.map_eq, Measure.map_apply he.measurable hS, hpre]
    _ = _ := by
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS]
      apply lintegral_congr
      intro y
      have hsec : {x : ℂ | (x, y) ∈ S} =
          {x | t * quadraticNorm y / (1 - t) < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 < 1 - quadraticNorm y} := by
        ext x
        change (_ + _ < 1 ∧ t * (_ + _) < _) ↔ (_ / _ < _ ∧ _ < _)
        rw [div_lt_iff₀ (sub_pos.mpr ht₁)]
        constructor <;> intro h
        · exact ⟨by linarith [h.2], by linarith [h.1]⟩
        · exact ⟨by linarith [h.2], by linarith [h.1]⟩
      change (volume : Measure ℂ) {x | (x, y) ∈ S} = _
      have htq : 0 ≤ t * quadraticNorm y / (1 - t) :=
        div_nonneg (mul_nonneg ht₀ (quadraticNorm_nonneg y)) (sub_nonneg.mpr ht₁.le)
      rw [hsec, volume_normSq_between htq]
      congr 2
      field_simp [ne_of_gt (sub_pos.mpr ht₁)]
      ring

private lemma vectorTail_volume (k : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    (volume : Measure (Fin (k + 1) → ℂ)) (vectorBall (k + 1) ∩ vectorTail t) =
      ENNReal.ofReal ((1 - t) ^ k) * volume (vectorBall (k + 1)) := by
  let r := Real.sqrt (1 - t)
  have hr : 0 < r := Real.sqrt_pos.2 (sub_pos.mpr ht₁)
  have hr2 : r ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  let f : (Fin k → ℂ) → ℝ≥0∞ := fun x => ENNReal.ofReal (1 - quadraticNorm x) * NNReal.pi
  have hf : Measurable f :=
    (measurable_const.sub (quadraticNorm_continuous k).measurable).ennreal_ofReal.mul measurable_const
  have hs : Measurable (fun x : Fin k → ℂ => r⁻¹ • x) :=
    (continuous_const_smul _).measurable
  rw [vectorTail_sections k ht₀ ht₁, vectorBall_sections]
  have hcomp (x : Fin k → ℂ) :
      ENNReal.ofReal (1 - quadraticNorm x / (1 - t)) * NNReal.pi = f (r⁻¹ • x) := by
    simp only [f, quadraticNorm_smul, inv_pow, hr2, div_eq_mul_inv, mul_comm]
  simp_rw [hcomp]
  change (∫⁻ x, f (r⁻¹ • x)) = _ * ∫⁻ x, f x
  rw [← lintegral_map hf hs, Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),
    lintegral_smul_measure]
  congr 2
  have hd : Module.finrank ℝ (Fin k → ℂ) = k * 2 := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
  rw [inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hr.le _), hd, mul_comm k 2, pow_mul, hr2]


private lemma su_right_invariant {n : ℕ} (μ : Measure (SU n)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] : μ.IsMulRightInvariant := by
  let := compact_su n
  let := probability_haar μ
  constructor
  intro G
  let ν := μ.map (· * G)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_mul_const G).aemeasurable
  let := probability_haar ν
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν μ

private lemma quadraticNorm_mulVec {n : ℕ} (U : SU n) (x : Fin (n + 2) → ℂ) :
    quadraticNorm (U.val *ᵥ x) = quadraticNorm x := by
  have hu := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
  apply Complex.ofReal_injective
  unfold quadraticNorm
  rw [← pairing_self, ← pairing_self, ← pairing_adjoint, mulVec_mulVec,
    ← star_eq_conjTranspose, hu, one_mulVec]

private lemma su_volume {n : ℕ} (U : SU n) :
    MeasurePreserving (fun x : Fin (n + 2) → ℂ => U.val *ᵥ x) volume volume := by
  let ι := Fin (n + 2)
  let W : Matrix.unitaryGroup ι ℂ := ⟨U.val, (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1⟩
  let L : (ι → ℂ) ≃ₗ[ℝ] (ι → ℂ) :=
    (Matrix.UnitaryGroup.toLinearEquiv W).restrictScalars ℝ
  have hL : Continuous L := L.toContinuousLinearEquiv.continuous
  refine ⟨hL.measurable, ?_⟩
  change Measure.map L volume = volume
  have hdet : LinearMap.det L.toLinearMap ≠ 0 := L.isUnit_det'.ne_zero
  let a := ENNReal.ofReal |(LinearMap.det L.toLinearMap)⁻¹|
  have hm : Measure.map L volume = a • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have he := congrArg (fun μ : Measure (ι → ℂ) => μ (vectorBall (n + 2))) hm
  have hp : L ⁻¹' vectorBall (n + 2) = vectorBall (n + 2) := by
    ext x
    change quadraticNorm (U.val *ᵥ x) < 1 ↔ quadraticNorm x < 1
    rw [quadraticNorm_mulVec]
  have hpos := vectorBall_volume_ne_zero (n + 2)
  have hfinite := vectorBall_volume_ne_top (n + 2)
  rw [Measure.map_apply hL.measurable (vectorBall_isOpen _).measurableSet, hp,
    Measure.smul_apply, smul_eq_mul] at he
  have ha : a = 1 := (ENNReal.mul_left_inj hpos hfinite).mp (he.symm.trans (one_mul _).symm)
  rw [hm, ha, one_smul]

private lemma haar_coordinate_tail {n : ℕ} (μ : Measure (SU n)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    μ {U | t < ‖U.val 0 0‖ ^ 2} = ENNReal.ofReal ((1 - t) ^ (n + 1)) := by
  let := su_right_invariant μ
  let V := Fin (n + 2) → ℂ
  let B := vectorBall (n + 2)
  let ν : Measure V := volume.restrict B
  have hB : MeasurableSet B := (vectorBall_isOpen _).measurableSet
  have hν : ν univ = volume B := by simp [ν]
  have : IsFiniteMeasure ν := ⟨by rw [hν]; exact (vectorBall_volume_ne_top _).lt_top⟩
  let E : Set (SU n × V) := {p | t * quadraticNorm p.2 < ‖(p.1.val *ᵥ p.2) 0‖ ^ 2}
  have hE : MeasurableSet E := by
    have hc : Continuous (fun p : SU n × V => (p.1.val *ᵥ p.2) 0) := by
      unfold Matrix.mulVec dotProduct
      exact continuous_finsetSum _ fun i _ =>
        ((continuous_subtype_val.comp continuous_fst).matrix_elem 0 i).mul
          ((continuous_apply i).comp continuous_snd)
    exact (isOpen_lt (continuous_const.mul ((quadraticNorm_continuous _).comp continuous_snd))
      (hc.norm.pow 2)).measurableSet
  let D : Set (SU n) := {U | t < ‖U.val 0 0‖ ^ 2}
  have hD : MeasurableSet D :=
    (isOpen_lt continuous_const ((continuous_subtype_val.matrix_elem 0 0).norm.pow 2)).measurableSet
  have hrow (U : SU n) :
      ν (Prod.mk U ⁻¹' E) = volume (B ∩ vectorTail t) := by
    let A : V → V := fun x => U.val *ᵥ x
    have hA := su_volume U
    have hpre : A ⁻¹' (B ∩ vectorTail t) = Prod.mk U ⁻¹' E ∩ B := by
      ext x
      change (quadraticNorm (A x) < 1 ∧ t * quadraticNorm (A x) < ‖(A x) 0‖ ^ 2) ↔
        (t * quadraticNorm x < ‖(A x) 0‖ ^ 2 ∧ quadraticNorm x < 1)
      rw [quadraticNorm_mulVec U]
      exact and_comm
    change volume.restrict B (Prod.mk U ⁻¹' E) = _
    have hm : MeasurableSet (Prod.mk U ⁻¹' E) := by
      exact hE.preimage (measurable_const.prodMk measurable_id)
    rw [Measure.restrict_apply hm,
      ← hpre, ← Measure.map_apply hA.measurable (hB.inter (vectorTail_isOpen _ _).measurableSet),
      hA.map_eq]
  have hcol : ∀ᵐ x ∂ν, μ ((fun U => (U, x)) ⁻¹' E) = μ D := by
    have hx0 : ∀ᵐ x ∂ν, x ≠ 0 := ae_restrict_of_ae ((volume : Measure V).ae_ne 0)
    filter_upwards [hx0] with x hx
    have hxN : 0 < quadraticNorm x := by
      have h := quadraticNorm_nonneg x
      refine lt_of_le_of_ne h ?_
      intro he
      apply hx
      ext i
      have hi := Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i)
      have hzero : ‖x i‖ ^ 2 ≤ 0 := hi.trans_eq he.symm
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (x i)])
    let r := Real.sqrt (quadraticNorm x)
    have hr : r ^ 2 = quadraticNorm x := Real.sq_sqrt hxN.le
    have hr₀ : 0 < r := Real.sqrt_pos.mpr hxN
    let z : V := r⁻¹ • x
    have hz : quadraticNorm z = 1 := by
      change quadraticNorm (r⁻¹ • (x : Fin (n + 2) → ℂ)) = 1
      rw [quadraticNorm_smul, inv_pow, hr, inv_mul_cancel₀ hxN.ne']
    obtain ⟨G, hG⟩ := exists_first_column z hz
    have hxz : r • z = x := by simp [z, smul_smul, hr₀.ne']
    have hUx (U : SU n) : (U.val *ᵥ x) 0 = r • (U * G).val 0 0 := by
      have he : U.val *ᵥ x = r • (U.val *ᵥ z) := by
        calc
          _ = U.val *ᵥ (r • z) := congrArg (fun y : V => U.val *ᵥ y) hxz.symm
          _ = _ := Matrix.mulVec_smul U.val r z
      rw [he, Pi.smul_apply, ← hG]
      rfl
    have hpre : (fun U => (U, x)) ⁻¹' E = (· * G) ⁻¹' D := by
      ext U
      change t * quadraticNorm x < ‖(U.val *ᵥ x) 0‖ ^ 2 ↔ t < ‖(U * G).val 0 0‖ ^ 2
      rw [hUx, norm_smul, mul_pow, Real.norm_of_nonneg hr₀.le, ← hr, mul_comm t,
        mul_lt_mul_iff_right₀ (sq_pos_of_pos hr₀)]
    rw [hpre, ← Measure.map_apply (measurable_mul_const G) hD, map_mul_right_eq_self]
  have hp : volume (B ∩ vectorTail t) = volume B * μ D := calc
    _ = (μ.prod ν) E := by
      rw [Measure.prod_apply hE, show (fun U => ν (Prod.mk U ⁻¹' E)) =
        (fun _ => volume (B ∩ vectorTail t)) from funext hrow, lintegral_const, measure_univ, mul_one]
    _ = _ := by
      rw [Measure.prod_apply_symm hE]
      change (∫⁻ x, μ ((fun U => (U, x)) ⁻¹' E) ∂ν) = _
      rw [lintegral_congr_ae hcol, lintegral_const, hν, mul_comm]
  rw [vectorTail_volume (n + 1) ht₀ ht₁, mul_comm] at hp
  exact ((ENNReal.mul_right_inj (vectorBall_volume_ne_zero _) (vectorBall_volume_ne_top _)).mp hp).symm

private def scalarModel (n : ℕ) (s : ℝ) : ℝ := 1 - s ^ (1 / ((n : ℝ) + 1))

private lemma scalarModel_continuous (n : ℕ) : Continuous (scalarModel n) :=
  continuous_const.sub (Real.continuous_rpow_const (by positivity))

private lemma scalarModel_mem {n : ℕ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    scalarModel n s ∈ Icc (0 : ℝ) 1 := by
  refine ⟨sub_nonneg.mpr (Real.rpow_le_one hs.1.le hs.2 (by positivity)), ?_⟩
  exact sub_le_self _ (Real.rpow_nonneg hs.1.le _)

private lemma scalarModel_tail (n : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    (volume.restrict (Ioc (0 : ℝ) 1)) ((scalarModel n) ⁻¹' Ioi t) =
      ENNReal.ofReal ((1 - t) ^ (n + 1)) := by
  have hp : (0 : ℝ) < 1 - t := sub_pos.mpr ht₁
  have hc : (1 - t) ^ (n + 1) ≤ 1 := pow_le_one₀ hp.le (by linarith)
  have heq : (scalarModel n ⁻¹' Ioi t) ∩ Ioc 0 1 = Ioo 0 ((1 - t) ^ (n + 1)) := by
    ext s
    by_cases hs : 0 < s
    · have hpow : (((1 - t) ^ (n + 1) : ℝ) ^ (1 / ((n : ℝ) + 1))) = 1 - t := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
        have h : (↑(n + 1) : ℝ) * (1 / (↑n + 1)) = 1 := by
          push_cast
          field_simp
        rw [h, Real.rpow_one]
      have h : t < scalarModel n s ↔ s < (1 - t) ^ (n + 1) := by
        change t < 1 - _ ↔ _
        rw [lt_sub_comm]
        calc
          _ ↔ s ^ (1 / ((n : ℝ) + 1)) < ((1 - t) ^ (n + 1) : ℝ) ^
            (1 / ((n : ℝ) + 1)) := by rw [hpow]
          _ ↔ _ := Real.rpow_lt_rpow_iff hs.le (pow_nonneg hp.le _) (by positivity)
      change (t < scalarModel n s ∧ 0 < s ∧ s ≤ 1) ↔ 0 < s ∧ s < (1 - t) ^ (n + 1)
      rw [h]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hc⟩⟩
    · change (t < scalarModel n s ∧ 0 < s ∧ s ≤ 1) ↔ 0 < s ∧ s < _
      simp [hs]
  rw [Measure.restrict_apply ((scalarModel_continuous n).measurable measurableSet_Ioi), heq,
    Real.volume_Ioo, sub_zero]

private lemma reference_law {n : ℕ} (μ : Measure (SU n)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] :
    μ.map (fun U : SU n => ‖U.val 0 0‖ ^ 2) =
      (volume.restrict (Ioc (0 : ℝ) 1)).map (scalarModel n) := by
  let f : SU n → ℝ := fun U => ‖U.val 0 0‖ ^ 2
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have hf : Measurable f := ((continuous_subtype_val.matrix_elem 0 0).norm.pow 2).measurable
  have hg := (scalarModel_continuous n).measurable
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hμf : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hνg : IsProbabilityMeasure (ν.map (scalarModel n)) :=
    Measure.isProbabilityMeasure_map hg.aemeasurable
  have hr (U : SU n) : f U ∈ Icc (0 : ℝ) 1 := by
    simpa [f, reference] using (reference_unit (m := 1) U)
  have htail (t : ℝ) : μ.map f (Ioi t) = ν.map (scalarModel n) (Ioi t) := by
    rw [Measure.map_apply hf measurableSet_Ioi, Measure.map_apply hg measurableSet_Ioi]
    rcases lt_or_ge t 0 with ht | ht
    · have h₁ : f ⁻¹' Ioi t = univ :=
        eq_univ_of_forall fun x => ht.trans_le (hr x).1
      have h₂ : scalarModel n ⁻¹' Ioi t ∩ Ioc (0 : ℝ) 1 = Ioc 0 1 :=
        inter_eq_right.mpr fun x hx => ht.trans_le (scalarModel_mem hx).1
      simp [h₁, ν, Measure.restrict_apply (hg measurableSet_Ioi), h₂]
    · rcases lt_or_ge t 1 with ht' | ht'
      · exact (haar_coordinate_tail μ ht ht').trans (scalarModel_tail n ht ht').symm
      · have h₁ : f ⁻¹' Ioi t = ∅ :=
          eq_empty_iff_forall_notMem.2 fun x => not_lt_of_ge ((hr x).2.trans ht')
        have h₂ : scalarModel n ⁻¹' Ioi t ∩ Ioc (0 : ℝ) 1 = ∅ :=
          eq_empty_iff_forall_notMem.2 fun x h =>
            (not_lt_of_ge ((scalarModel_mem h.2).2.trans ht')) h.1
        simp [h₁, ν, Measure.restrict_apply (hg measurableSet_Ioi), h₂]
  apply Measure.ext_of_Iic
  intro t
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ, measure_univ, htail]

private lemma reference_integral {n m : ℕ} (μ : Measure (SU n)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ (Icc 0 1) Φ) :
    (∫ U : SU n, Φ (reference m U) ∂μ) =
      ∫ s in (0 : ℝ)..1, Φ ((scalarModel n s) ^ m) := by
  let f : SU n → ℝ := fun U => ‖U.val 0 0‖ ^ 2
  have hf : Measurable f := ((continuous_subtype_val.matrix_elem 0 0).norm.pow 2).measurable
  have : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hai : ∀ᵐ x ∂μ.map f, x ^ m ∈ Icc (0 : ℝ) 1 := by
    have hm : MeasurableSet {x : ℝ | x ^ m ∈ Icc (0 : ℝ) 1} :=
      (measurable_id.pow_const m) measurableSet_Icc
    exact (ae_map_iff hf.aemeasurable hm).mpr (Filter.Eventually.of_forall reference_unit)
  have hint : AEStronglyMeasurable (fun x : ℝ => Φ (x ^ m)) (μ.map f) :=
    (conv_integrable (measurable_id.pow_const m) hai hΦ).aestronglyMeasurable
  calc
    _ = ∫ y, Φ (y ^ m) ∂μ.map f := (integral_map hf.aemeasurable hint).symm
    _ = _ := by
      have helaw : μ.map f = _ := reference_law μ
      rw [helaw] at hint ⊢
      rw [intervalIntegral.integral_of_le zero_le_one,
        integral_map (scalarModel_continuous n).measurable.aemeasurable hint]

/-! Spectral decomposition and the degree-one case. -/

private lemma spectral_sum_projectors {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = ∑ i, (hA.eigenvalues i : ℂ) • projector (fun j => hA.eigenvectorUnitary j i) := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, projector, vecMulVec_apply, Pi.star_apply]
  simp only [← mul_assoc, ← Matrix.mul_apply, Matrix.mul_diagonal, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, Matrix.star_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma unit_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (j : ι) :
    ∑ i, ‖hA.eigenvectorUnitary i j‖ ^ 2 = 1 := by
  change (∑ i, ‖(hA.eigenvectorBasis j).ofLp i‖ ^ 2) = 1
  rw [← EuclideanSpace.norm_sq_eq, hA.eigenvectorBasis.orthonormal.1 j, one_pow]

private def SymmetricVector {n m : ℕ} (v : TensorIndex n m → ℂ) : Prop :=
  ∀ (a : TensorIndex n m) (σ : Equiv.Perm (Fin m)), v (a ∘ σ) = v a

private lemma eigenvector_symmetric {n m : ℕ}
    {ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ} (hρ : ρ.IsHermitian)
    (hs : SupportedOnSymmetricTensors ρ) (j : TensorIndex n m) (hj : hρ.eigenvalues j ≠ 0) :
    SymmetricVector (fun i => hρ.eigenvectorUnitary i j) := by
  let v : TensorIndex n m → ℂ := fun i => hρ.eigenvectorUnitary i j
  have he (i : TensorIndex n m) : (ρ *ᵥ v) i = (hρ.eigenvalues j : ℂ) * v i :=
    congrFun (hρ.mulVec_eigenvectorBasis j) i
  intro a σ
  have hinv : (ρ *ᵥ v) (a ∘ σ) = (ρ *ᵥ v) a := by
    simp only [Matrix.mulVec, dotProduct, (hs a _ σ).1]
  rw [he, he] at hinv
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hj) hinv

private lemma husimi_smul_sum {n m : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (A : ι → Matrix (TensorIndex n m) (TensorIndex n m) ℂ) (U : SU n) :
    husimi (∑ i, (w i : ℂ) • A i) U = ∑ i, w i * husimi (A i) U := by
  unfold husimi
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
    Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

private lemma projector_trace_of_unit {ι : Type*} [Fintype ι] (v : ι → ℂ)
    (hv : (∑ i, ‖v i‖ ^ 2) = 1) : (projector v).trace = 1 := by
  rw [projector, trace_vecMulVec, dotProduct_comm]
  change pairing v v = _
  rw [pairing_self, hv, Complex.ofReal_one]

private lemma reference_bound_from_pure {n m : ℕ} (μ : Measure (SU n))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {Φ : ℝ → ℝ}
    (hΦ : ConvexOn ℝ (Icc 0 1) Φ)
    {A : Matrix (TensorIndex n m) (TensorIndex n m) ℂ} (hA : A.PosSemidef)
    (htr : A.trace = 1) (hs : SupportedOnSymmetricTensors A)
    (hpure : ∀ v : TensorIndex n m → ℂ, (∑ i, ‖v i‖ ^ 2) = 1 → SymmetricVector v →
      (∫ U : SU n, Φ (husimi (projector v) U) ∂μ) ≤ ∫ U : SU n, Φ (reference m U) ∂μ) :
    (∫ U : SU n, Φ (husimi A U) ∂μ) ≤ ∫ U : SU n, Φ (reference m U) ∂μ := by
  classical
  let ι := TensorIndex n m
  let w : ι → ℝ := hA.isHermitian.eigenvalues
  let v (i : ι) : ι → ℂ := fun j => hA.isHermitian.eigenvectorUnitary j i
  let C (i : ι) : Matrix ι ι ℂ := projector (v i)
  have hw (i : ι) : 0 ≤ w i := hA.eigenvalues_nonneg i
  have hsum : ∑ i, w i = 1 := by
    have hh := congrArg Complex.re (hA.isHermitian.trace_eq_sum_eigenvalues.symm.trans htr)
    simpa [Complex.re_sum] using hh
  have hdecomp : A = ∑ i, (w i : ℂ) • C i := spectral_sum_projectors hA.isHermitian
  have hmix (U : SU n) : husimi A U = ∑ i, w i * husimi (C i) U :=
    (congrArg (husimi · U) hdecomp).trans (husimi_smul_sum w C U)
  have hi (i : ι) (U : SU n) : husimi (C i) U ∈ Icc (0 : ℝ) 1 :=
    husimi_mem_interval (posSemidef_vecMulVec_self_star _)
      (projector_trace_of_unit _ (unit_eigenvector hA.isHermitian i)) U
  have hInt (i : ι) : Integrable (fun U : SU n => Φ (husimi (C i) U)) μ :=
    conv_integrable (continuous_husimi (C i)).measurable (Filter.Eventually.of_forall (hi i)) hΦ
  calc
    _ ≤ ∫ U : SU n, ∑ i, w i * Φ (husimi (C i) U) ∂μ := by
      refine integral_mono (conv_integrable (continuous_husimi A).measurable
        (Filter.Eventually.of_forall (husimi_mem_interval hA htr)) hΦ)
        (integrable_finsetSum _ (fun i _ => (hInt i).const_mul _)) ?_
      intro U
      dsimp only
      rw [hmix U]
      exact hΦ.map_sum_le (fun i _ => hw i) hsum (fun i _ => hi i U)
    _ = ∑ i, w i * ∫ U : SU n, Φ (husimi (C i) U) ∂μ := by
      rw [integral_finsetSum _ (fun i _ => (hInt i).const_mul _)]
      simp_rw [integral_const_mul]
    _ ≤ ∑ i, w i * ∫ U : SU n, Φ (reference m U) ∂μ := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hw0 : w i = 0
      · simp [hw0]
      · refine mul_le_mul_of_nonneg_left (hpure (v i) (unit_eigenvector hA.isHermitian i) ?_) (hw i)
        exact eigenvector_symmetric hA.isHermitian hs i hw0
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

private lemma reference_bound_degree_one {n : ℕ} (μ : Measure (SU n))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (Φ : ℝ → ℝ)
    (hΦ : ConvexOn ℝ (Icc 0 1) Φ) {A : Matrix (TensorIndex n 1) (TensorIndex n 1) ℂ}
    (hA : A.PosSemidef) (htr : A.trace = 1) :
    (∫ U : SU n, Φ (husimi A U) ∂μ) ≤ ∫ U : SU n, Φ (reference 1 U) ∂μ := by
  classical
  have hs : SupportedOnSymmetricTensors A := by
    intro a b σ
    have he (j : TensorIndex n 1) : j ∘ σ = j :=
      funext fun l => congrArg j (Subsingleton.elim _ _)
    simp [he]
  refine reference_bound_from_pure μ hΦ hA htr hs ?_
  intro v hv _
  let z : Fin (n + 2) → ℂ := fun j => v (fun _ => j)
  have he (j : TensorIndex n 1) : (fun _ => j 0) = j :=
    funext fun l => congrArg j (Subsingleton.elim 0 l)
  have hC : projector v = coherentMatrix (m := 1) z := by
    ext a b
    change v a * star (v b) = (∏ l : Fin 1, z (a l)) * star (∏ l : Fin 1, z (b l))
    simp [z, he]
  have hz : ∑ j, ‖z j‖ ^ 2 = 1 := by
    let e : Fin (n + 2) ≃ TensorIndex n 1 :=
      ⟨fun j _ => j, fun j => j 0, fun _ => rfl, he⟩
    change ∑ j, ‖v (e j)‖ ^ 2 = 1
    calc
      _ = ∑ a : TensorIndex n 1, ‖v a‖ ^ 2 := e.sum_comp (fun j => ‖v j‖ ^ 2)
      _ = _ := hv
  rw [hC, coherent_integral_rotation μ Φ z hz]
  exact le_rfl

/-! Injectivity of the coherent symbol on symmetric tensors. -/

private lemma MvPolynomial.eq_zero_of_conj_diag {ι : Type*}
    (p : MvPolynomial (ι ⊕ ι) ℂ)
    (hp : ∀ z : ι → ℂ, MvPolynomial.eval (Sum.elim (fun i => star (z i)) z) p = 0) : p = 0 := by
  classical
  let e : (ι ⊕ ι) → MvPolynomial (ι ⊕ ι) ℂ := Sum.elim
    (fun i => .X (.inl i) - .C Complex.I * .X (.inr i))
    (fun i => .X (.inl i) + .C Complex.I * .X (.inr i))
  have eval_e (x : ι ⊕ ι → ℂ) :
      MvPolynomial.eval x (MvPolynomial.aeval e p) =
        MvPolynomial.eval (Sum.elim (fun i => x (.inl i) - Complex.I * x (.inr i))
          (fun i => x (.inl i) + Complex.I * x (.inr i))) p := by
    have h : (MvPolynomial.aeval x).comp (MvPolynomial.aeval e) =
        MvPolynomial.aeval (Sum.elim (fun i => x (.inl i) - Complex.I * x (.inr i))
          (fun i => x (.inl i) + Complex.I * x (.inr i))) := by
      ext (i | i) <;> simp [e]
    exact DFunLike.congr_fun h p
  have he : MvPolynomial.aeval e p = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
    intro x hx
    rw [eval_e, map_zero]
    have hdr (i : ι ⊕ ι) : star (x i) = x i := by
      obtain ⟨r, hr⟩ := hx i (mem_univ i)
      rw [← hr]
      simp
    rw [show (Sum.elim (fun i => x (.inl i) - Complex.I * x (.inr i))
            (fun i => x (.inl i) + Complex.I * x (.inr i))) =
        Sum.elim (fun i => star (x (.inl i) + Complex.I * x (.inr i)))
          (fun i => x (.inl i) + Complex.I * x (.inr i)) by
      funext i
      cases i with
      | inl i =>
        simp only [Sum.elim_inl, star_add, star_mul, hdr, Complex.star_def,
          Complex.conj_I, neg_mul, sub_eq_add_neg, mul_comm]
      | inr i => rfl]
    exact hp _
  apply MvPolynomial.funext
  intro x
  let y : ι ⊕ ι → ℂ := Sum.elim
    (fun i => (x (.inl i) + x (.inr i)) / 2)
    (fun i => (x (.inr i) - x (.inl i)) / (2 * Complex.I))
  have h := eval_e y
  rw [he, map_zero] at h
  have hy : (Sum.elim (fun i => y (.inl i) - Complex.I * y (.inr i))
      (fun i => y (.inl i) + Complex.I * y (.inr i))) = x := by
    funext i
    cases i <;> simp only [y, Sum.elim_inl, Sum.elim_inr] <;> field_simp [Complex.I_ne_zero] <;> ring
  simpa only [hy, map_zero] using h.symm

private def wordCounts {ι κ : Type*} [Fintype κ] (a : κ → ι) : ι →₀ ℕ :=
  ∑ l, Finsupp.single (a l) 1

private lemma wordCounts_apply {ι κ : Type*} [Fintype κ] [DecidableEq ι] (a : κ → ι) (i : ι) :
    wordCounts a i = Fintype.card {l : κ // a l = i} := by
  classical
  rw [wordCounts, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Fintype.card_subtype]
  rfl

private lemma perm_of_wordCounts_eq {ι κ : Type*} [Fintype κ] {a b : κ → ι}
    (h : wordCounts a = wordCounts b) : ∃ σ : Equiv.Perm κ, a ∘ σ = b := by
  classical
  let e (i : ι) : {l : κ // b l = i} ≃ {l : κ // a l = i} := Fintype.equivOfCardEq
    (calc
      _ = wordCounts b i := (wordCounts_apply b i).symm
      _ = wordCounts a i := congrArg (fun c : ι →₀ ℕ => c i) h.symm
      _ = _ := wordCounts_apply a i)
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

private def bidegree {ι κ : Type*} [Fintype κ] (a b : κ → ι) : (ι ⊕ ι) →₀ ℕ :=
  wordCounts (Sum.inl ∘ a) + wordCounts (Sum.inr ∘ b)

private lemma bidegree_inv {ι κ : Type*} [Fintype κ] {a b a' b' : κ → ι}
    (h : bidegree a b = bidegree a' b') :
    ∃ (σ τ : Equiv.Perm κ), a ∘ σ = a' ∧ b ∘ τ = b' := by
  classical
  have hl (c d : κ → ι) (i : ι) : bidegree c d (.inl i) = wordCounts c i := by
    simp [bidegree, wordCounts, Finsupp.finsetSum_apply, Finsupp.single_apply, Function.comp_apply]
  have hr (c d : κ → ι) (i : ι) : bidegree c d (.inr i) = wordCounts d i := by
    simp [bidegree, wordCounts, Finsupp.finsetSum_apply, Finsupp.single_apply, Function.comp_apply]
  obtain ⟨σ, hσ⟩ := perm_of_wordCounts_eq (a := a) (b := a') (by
    ext i
    rw [← hl a b i, ← hl a' b' i, h])
  obtain ⟨τ, hτ⟩ := perm_of_wordCounts_eq (a := b) (b := b') (by
    ext i
    rw [← hr a b i, ← hr a' b' i, h])
  exact ⟨σ, τ, hσ, hτ⟩

private lemma word_monomial {ι κ : Type*} [Fintype κ] (a : κ → ι) :
    (∏ i, MvPolynomial.X (a i) : MvPolynomial ι ℂ) = MvPolynomial.monomial (wordCounts a) 1 := by
  classical
  unfold wordCounts
  generalize hs : (Finset.univ : Finset κ) = s
  clear hs
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.prod_insert hl, Finset.sum_insert hl, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul, one_mul]

private lemma coherent_symbol_injective {n m : ℕ}
    (A : Matrix (TensorIndex n m) (TensorIndex n m) ℂ)
    (hA : SupportedOnSymmetricTensors A)
    (h : ∀ z : Fin (n + 2) → ℂ,
      pairing (tensorPower (m := m) z) (A *ᵥ tensorPower z) = 0) : A = 0 := by
  classical
  let ι := Fin (n + 2)
  let J := TensorIndex n m
  let p : MvPolynomial (ι ⊕ ι) ℂ :=
    ∑ a : J, ∑ b : J, MvPolynomial.monomial (bidegree a b) (A a b)
  have he :
      ∀ a b : J, MvPolynomial.monomial (bidegree a b) (A a b) =
        MvPolynomial.C (A a b) * (∏ l, MvPolynomial.X (.inl (a l))) *
          (∏ l, MvPolynomial.X (.inr (b l))) := by
    intro a b
    change _ = _ * (∏ l, MvPolynomial.X ((Sum.inl ∘ a) l)) *
      ∏ l, MvPolynomial.X ((Sum.inr ∘ b) l)
    rw [word_monomial (Sum.inl ∘ a), word_monomial (Sum.inr ∘ b),
      mul_assoc, MvPolynomial.monomial_mul, mul_one, MvPolynomial.C_mul_monomial, mul_one]
    rfl
  have hp : p = 0 := by
    apply MvPolynomial.eq_zero_of_conj_diag
    intro z
    unfold p
    simp_rw [he, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr]
    have hz := h z
    simp only [pairing, dotProduct, Pi.star_apply, Matrix.mulVec, tensorPower, star_prod,
      Finset.mul_sum] at hz
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hz
  ext a b
  let s := (Finset.univ : Finset (J × J)).filter fun c => bidegree c.1 c.2 = bidegree a b
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨(a, b), by simp [s]⟩
  have hc := congrArg (MvPolynomial.coeff (bidegree a b)) hp
  have hz : (∑ c ∈ s, A c.1 c.2) = 0 := by
    simpa [p, s, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_filter,
      Fintype.sum_prod_type] using hc
  have hA' (c : J × J) (hc' : c ∈ s) : A c.1 c.2 = A a b := by
    have hh := (Finset.mem_filter.mp hc').2
    obtain ⟨σ, τ, hσ, hτ⟩ := bidegree_inv hh.symm
    rw [← hσ, ← hτ, (hA a (b ∘ τ) σ).1, (hA a b τ).2]
  rw [Finset.sum_congr rfl hA', Finset.sum_const, nsmul_eq_mul, mul_eq_zero] at hz
  exact hz.resolve_left (by exact_mod_cast hpos.ne')

/-! The symmetrizing projection and the coherent-state resolution of the identity. -/

private def permTensor {ι κ : Type*} (π : Equiv.Perm κ) : Matrix (κ → ι) (κ → ι) ℂ := by
  classical
  exact fun a b => if a ∘ π = b then 1 else 0

private lemma permTensor_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (π : Equiv.Perm κ) (v : (κ → ι) → ℂ) (a : κ → ι) :
    (permTensor π *ᵥ v) a = v (a ∘ π) := by
  classical
  simp [permTensor, Matrix.mulVec, dotProduct, ite_mul]

private def symmetrize (ι κ : Type*) [Fintype κ] [DecidableEq κ] : Matrix (κ → ι) (κ → ι) ℂ :=
  (Fintype.card (Equiv.Perm κ) : ℂ)⁻¹ • ∑ π : Equiv.Perm κ, permTensor π

private lemma symmetrize_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (v : (κ → ι) → ℂ)
    (a : κ → ι) :
    (symmetrize ι κ *ᵥ v) a =
      (Fintype.card (Equiv.Perm κ) : ℂ)⁻¹ * ∑ π : Equiv.Perm κ, v (a ∘ π) := by
  simp [symmetrize, Matrix.smul_mulVec, Matrix.sum_mulVec, permTensor_mulVec, smul_eq_mul]

private lemma symmetrize_fix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (v : (κ → ι) → ℂ)
    (h : ∀ a (σ : Equiv.Perm κ), v (a ∘ σ) = v a) :
    symmetrize ι κ *ᵥ v = v := by
  funext a
  rw [symmetrize_mulVec]
  have hcard : (Fintype.card (Equiv.Perm κ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [h, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

private lemma symmetrize_rows {ι κ : Type*} [Fintype κ] [DecidableEq κ] (a b : κ → ι) (σ : Equiv.Perm κ) :
    symmetrize ι κ (a ∘ σ) b = symmetrize ι κ a b := by
  classical
  simp only [symmetrize, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  let g (π : Equiv.Perm κ) : ℂ := permTensor π a b
  calc
    _ = ∑ π, g ((Equiv.mulLeft σ) π) := by
      apply Finset.sum_congr rfl
      intro π _
      rfl
    _ = _ := Equiv.sum_comp (Equiv.mulLeft σ) g

private lemma permTensor_adj {ι κ : Type*} (π : Equiv.Perm κ) :
    (permTensor (ι := ι) π)ᴴ = permTensor π⁻¹ := by
  classical
  ext a b
  have he : b ∘ π = a ↔ a ∘ π.symm = b := by
    constructor
    · intro h
      funext x
      have := congrFun h (π.symm x)
      simpa using this.symm
    · intro h
      funext x
      have := congrFun h (π x)
      simpa using this.symm
  simp only [conjTranspose_apply, permTensor, apply_ite, star_one, star_zero]
  by_cases h : a ∘ π.symm = b <;> simp [h, he]

private lemma symmetrize_hermitian (ι κ : Type*) [Fintype κ] [DecidableEq κ] :
    (symmetrize ι κ).IsHermitian := by
  classical
  change (symmetrize ι κ)ᴴ = _
  rw [symmetrize, conjTranspose_smul, conjTranspose_sum]
  simp only [star_inv₀, star_natCast, permTensor_adj]
  congr 1
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm κ)) (permTensor (ι := ι))

private lemma symmetrize_supported (n m : ℕ) :
    SupportedOnSymmetricTensors (symmetrize (Fin (n + 2)) (Fin m)) := by
  let P := symmetrize (Fin (n + 2)) (Fin m)
  intro a b σ
  refine ⟨symmetrize_rows a b σ, ?_⟩
  have he (x y : TensorIndex n m) : star (P y x) = P x y :=
    congrArg (fun M : Matrix (TensorIndex n m) (TensorIndex n m) ℂ => M x y)
      (symmetrize_hermitian _ _).eq
  change P a (b ∘ σ) = P a b
  calc
    _ = star (P (b ∘ σ) a) := (he a (b ∘ σ)).symm
    _ = star (P b a) := congrArg star (symmetrize_rows b a σ)
    _ = _ := he a b

private lemma tensorPower_permute {n m : ℕ} (z : Fin (n + 2) → ℂ)
    (a : TensorIndex n m) (σ : Equiv.Perm (Fin m)) :
    tensorPower z (a ∘ σ) = tensorPower z a :=
  Equiv.prod_comp σ fun l => z (a l)

private lemma symmetrize_tensorPower {n m : ℕ} (z : Fin (n + 2) → ℂ) :
    (symmetrize (Fin (n + 2)) (Fin m)) *ᵥ tensorPower (m := m) z = tensorPower z :=
  symmetrize_fix _ (tensorPower_permute z)

private lemma symmetrize_idempotent {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    symmetrize ι κ * symmetrize ι κ = symmetrize ι κ := by
  classical
  ext a b
  have h := symmetrize_fix (symmetrize ι κ · b) (fun a σ => symmetrize_rows a b σ)
  exact congrFun h a

private lemma continuous_tensorPower_col {n m : ℕ} (a : TensorIndex n m) :
    Continuous (fun U : SU n => tensorPower (fun i => U.val i 0) a) := by
  unfold tensorPower
  exact continuous_finsetProd _ fun l _ => continuous_subtype_val.matrix_elem (a l) 0

private lemma coherent_supported {n m : ℕ} (z : Fin (n + 2) → ℂ) :
    SupportedOnSymmetricTensors (coherentMatrix (m := m) z) := by
  intro a b σ
  unfold coherentMatrix
  rw [tensorPower_permute, tensorPower_permute]
  exact ⟨rfl, rfl⟩

private def coherentAverage {n : ℕ} (m : ℕ) (μ : Measure (SU n)) :
    Matrix (TensorIndex n m) (TensorIndex n m) ℂ :=
  fun a b => ∫ U : SU n, coherentMatrix (fun i => U.val i 0) a b ∂μ

private lemma coherentAverage_supported {n m : ℕ} (μ : Measure (SU n)) :
    SupportedOnSymmetricTensors (coherentAverage m μ) := by
  intro a b σ
  constructor <;> apply integral_congr_ae <;> filter_upwards with U
  · exact (coherent_supported (fun i => U.val i 0) a b σ).1
  · exact (coherent_supported (fun i => U.val i 0) a b σ).2

private lemma avg_integral_pairing {n m : ℕ} (μ : Measure (SU n)) [IsFiniteMeasure μ]
    (v : TensorIndex n m → ℂ) :
    pairing v (coherentAverage m μ *ᵥ v) =
      ∫ U : SU n, pairing v (coherentMatrix (fun i => U.val i 0) *ᵥ v) ∂μ := by
  let := compact_su n
  have hc (a b : TensorIndex n m) :
      Continuous (fun U : SU n => star (v a) * (coherentMatrix (fun i => U.val i 0) a b) * v b) :=
    (continuous_const.mul ((continuous_tensorPower_col a).mul
      (continuous_tensorPower_col b).star)).mul continuous_const
  have hi (a b : TensorIndex n m) :
      Integrable (fun U : SU n => star (v a) * (coherentMatrix (fun i => U.val i 0) a b) * v b) μ :=
    (hc a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [pairing, dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hi a b)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ fun b _ => hi a b]
  simp only [coherentAverage, integral_mul_const, integral_const_mul]

private lemma tensorPower_real_smul {n m : ℕ} (r : ℝ) (z : Fin (n + 2) → ℂ) :
    tensorPower (m := m) (r • z) = ((r : ℂ) ^ m) • tensorPower z := by
  ext a
  simp [tensorPower, Complex.real_smul, Finset.prod_mul_distrib]

private lemma resolution_of_identity {n m : ℕ} (hm : 0 < m)
    (μ : Measure (SU n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    coherentAverage m μ =
      (↑(∫ U : SU n, reference m U ∂μ) : ℂ) • symmetrize (Fin (n + 2)) (Fin m) := by
  let c : ℝ := ∫ U : SU n, reference m U ∂μ
  let P := symmetrize (Fin (n + 2)) (Fin m)
  let A := coherentAverage m μ
  have hU (z : Fin (n + 2) → ℂ) (hz : quadraticNorm z = 1) :
      pairing (tensorPower z) (A *ᵥ tensorPower z) = (c : ℂ) := by
    change pairing (tensorPower z) (coherentAverage m μ *ᵥ tensorPower z) = _
    rw [avg_integral_pairing]
    have hpoint (U : SU n) :
        pairing (tensorPower (m := m) z) (coherentMatrix (fun i => U.val i 0) *ᵥ tensorPower z) =
          (↑(husimi (coherentMatrix (m := m) z) U) : ℂ) := by
      change pairing (tensorPower z)
        (projector (tensorPower (fun i => U.val i 0)) *ᵥ tensorPower z) = _
      rw [pairing_projector, husimi_coherent, tensor_pairing, norm_pow, ← pow_mul, mul_comm m 2]
      have hn : ‖pairing (fun i => U.val i 0) z‖ = ‖pairing z (fun i => U.val i 0)‖ := by
        calc
          _ = ‖star (pairing z (fun i => U.val i 0))‖ :=
            congrArg norm (pairing_conj _ _)
          _ = _ := norm_star _
      rw [hn]
    simp_rw [hpoint]
    rw [integral_complex_ofReal, show (∫ U : SU n, husimi (coherentMatrix (m := m) z) U ∂μ) = c from
      coherent_integral_rotation μ id z hz]
  have hS : SupportedOnSymmetricTensors (A - (c : ℂ) • P) := by
    intro a b σ
    simp only [Matrix.sub_apply, Matrix.smul_apply, A, P,
      (coherentAverage_supported μ a b σ).1, (coherentAverage_supported μ a b σ).2,
      (symmetrize_supported n m a b σ).1, (symmetrize_supported n m a b σ).2, and_self]
  apply sub_eq_zero.mp
  apply coherent_symbol_injective _ hS
  intro z
  have hun (y : Fin (n + 2) → ℂ) (hy : quadraticNorm y = 1) :
      pairing (tensorPower y) ((A - (c : ℂ) • P) *ᵥ tensorPower y) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
    change pairing (tensorPower y) (A *ᵥ tensorPower y -
      (c : ℂ) • (symmetrize (Fin (n + 2)) (Fin m) *ᵥ tensorPower y)) = 0
    rw [symmetrize_tensorPower]
    simp only [pairing, dotProduct_sub, dotProduct_smul]
    change pairing (tensorPower y) (A *ᵥ tensorPower y) - (c : ℂ) •
      pairing (tensorPower (m := m) y) (tensorPower y) = 0
    rw [hU y hy, tensor_pairing, pairing_self, show ∑ i, ‖y i‖ ^ 2 = 1 from hy]
    simp
  by_cases hz : 0 < quadraticNorm z
  · let r := Real.sqrt (quadraticNorm z)
    let y : Fin (n + 2) → ℂ := r⁻¹ • z
    have hr : r ^ 2 = quadraticNorm z := Real.sq_sqrt hz.le
    have hn : r ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
    have hY : quadraticNorm y = 1 := by
      change quadraticNorm (r⁻¹ • z) = 1
      rw [quadraticNorm_smul, inv_pow, hr, inv_mul_cancel₀ hz.ne']
    have hv : z = r • y := by simp [y, smul_smul, hn]
    rw [hv, tensorPower_real_smul, Matrix.mulVec_smul]
    simp only [pairing, star_smul, smul_dotProduct, dotProduct_smul]
    change _ • (_ • pairing (tensorPower y) ((A - (c : ℂ) • P) *ᵥ tensorPower y)) = 0
    rw [hun y hY, smul_zero, smul_zero]
  · have hq : quadraticNorm z = 0 := le_antisymm (le_of_not_gt hz) (quadraticNorm_nonneg z)
    have h0 : z = 0 := by
      ext i
      have h := Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i)
      have := h.trans_eq hq
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (z i)])
    have hv : tensorPower (m := m) z = 0 := by
      ext a
      rw [h0]
      simp [tensorPower, Nat.ne_of_gt hm]
    rw [hv, Matrix.mulVec_zero]
    simp [pairing]

private lemma symmetrize_mul_supported {n m : ℕ}
    (ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ) (hs : SupportedOnSymmetricTensors ρ) :
    symmetrize (Fin (n + 2)) (Fin m) * ρ = ρ := by
  ext a b
  exact congrFun (symmetrize_fix (ρ · b) fun a σ => (hs a b σ).1) a

private lemma integral_trace_coherent {n m : ℕ} (μ : Measure (SU n)) [IsFiniteMeasure μ]
    (ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ) :
    (ρ * coherentAverage m μ).trace =
      ∫ U : SU n, (ρ * coherentMatrix (fun i => U.val i 0)).trace ∂μ := by
  let := compact_su n
  have hc (a b : TensorIndex n m) :
      Continuous (fun U : SU n => ρ a b * coherentMatrix (fun i => U.val i 0) b a) :=
    continuous_const.mul ((continuous_tensorPower_col b).mul (continuous_tensorPower_col a).star)
  have hi (a b : TensorIndex n m) :
      Integrable (fun U : SU n => ρ a b * coherentMatrix (fun i => U.val i 0) b a) μ :=
    (hc a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hi a b)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => hi a b)]
  simp only [coherentAverage, integral_const_mul]

private lemma integral_husimi_eq_reference_mul_trace {n m : ℕ} (hm : 0 < m)
    (μ : Measure (SU n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ)
    (hs : SupportedOnSymmetricTensors ρ) :
    (∫ U : SU n, husimi ρ U ∂μ) = (∫ U : SU n, reference m U ∂μ) * ρ.trace.re := by
  let := compact_su n
  have hin : Integrable (fun U : SU n =>
      (ρ * coherentMatrix (fun i => U.val i 0)).trace) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply continuous_finsetSum
    intro a _
    exact continuous_finsetSum _ fun b _ =>
      continuous_const.mul ((continuous_tensorPower_col b).mul (continuous_tensorPower_col a).star)
  have he (U : SU n) : husimi ρ U = (ρ * coherentMatrix (fun i => U.val i 0)).trace.re := by
    change _ = (ρ * projector (tensorPower (fun i => U.val i 0))).trace.re
    rw [trace_mul_projector]
    rfl
  simp_rw [he]
  change (∫ U : SU n, RCLike.re ((ρ * coherentMatrix (fun i => U.val i 0)).trace) ∂μ) = _
  rw [integral_re hin, ← integral_trace_coherent, resolution_of_identity hm,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm, symmetrize_mul_supported ρ hs, smul_eq_mul]
  simp

private lemma integral_husimi_eq_reference_mean {n m : ℕ} (hm : 0 < m)
    (μ : Measure (SU n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ)
    (htr : ρ.trace = 1) (hs : SupportedOnSymmetricTensors ρ) :
    (∫ U : SU n, husimi ρ U ∂μ) = ∫ U : SU n, reference m U ∂μ := by
  rw [integral_husimi_eq_reference_mul_trace hm μ ρ hs, htr, Complex.one_re, mul_one]

/-! The spectral Jensen bound and symmetric tensor compression. -/

private lemma eigenvector_projectors_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∑ i, projector (fun j => hA.eigenvectorUnitary j i) = 1 := by
  let V := hA.eigenvectorUnitary
  have h := Matrix.mem_unitaryGroup_iff.mp V.2
  calc
    _ = V.val * star V.val := by
      ext i j
      simp only [Matrix.sum_apply, projector, vecMulVec_apply, Pi.star_apply, Matrix.mul_apply,
        Matrix.star_apply, V]
    _ = 1 := h

private lemma husimi_one {n m : ℕ} (U : SU n) :
    husimi (1 : Matrix (TensorIndex n m) (TensorIndex n m) ℂ) U = 1 := by
  simp only [husimi, Matrix.one_mulVec]
  change (pairing (tensorPower (m := m) (fun i => U.val i 0))
    (tensorPower (m := m) (fun i => U.val i 0))).re = 1
  rw [tensor_column_unit, Complex.one_re]

private lemma projector_supported_of_symmetric {n m : ℕ}
    (v : TensorIndex n m → ℂ) (h : SymmetricVector v) :
    SupportedOnSymmetricTensors (projector v) := by
  intro a b σ
  unfold projector
  simp only [vecMulVec_apply, Pi.star_apply, h a σ, h b σ, and_self]

/-- The finite-dimensional Jensen bound uses the coherent-state resolution of the identity. -/
private lemma convex_integral_le_eigenvalue_sum {n m : ℕ} (hm : 0 < m)
    (μ : Measure (SU n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {A : Matrix (TensorIndex n m) (TensorIndex n m) ℂ} (hA : A.IsHermitian)
    (hI : ∀ i, hA.eigenvalues i ∈ Icc (0 : ℝ) 1) (hs : SupportedOnSymmetricTensors A)
    {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Icc 0 1) Φ) (hΦ0 : Φ 0 = 0) :
    (∫ U : SU n, Φ (husimi A U) ∂μ) ≤
      (∫ U : SU n, reference m U ∂μ) * ∑ i, Φ (hA.eigenvalues i) := by
  classical
  let ι := TensorIndex n m
  let w : ι → ℝ := hA.eigenvalues
  let v (i : ι) : ι → ℂ := fun j => hA.eigenvectorUnitary j i
  let C (i : ι) : Matrix ι ι ℂ := projector (v i)
  let p (U : SU n) (i : ι) := husimi (C i) U
  have ht (i : ι) : (C i).trace = 1 := projector_trace_of_unit _ (unit_eigenvector hA i)
  have hp (U : SU n) (i : ι) : p U i ∈ Icc (0 : ℝ) 1 :=
    husimi_mem_interval (posSemidef_vecMulVec_self_star _) (ht i) U
  have hsum (U : SU n) : ∑ i, p U i = 1 := by
    have H := husimi_smul_sum (fun _ : ι => 1) C U
    simp only [Complex.ofReal_one, one_smul, one_mul, C, v, eigenvector_projectors_sum,
      husimi_one] at H
    exact H.symm
  have hmixed (U : SU n) : husimi A U = ∑ i, p U i * w i := by
    calc
      _ = husimi (∑ i, (w i : ℂ) • C i) U :=
        congrArg (husimi · U) (spectral_sum_projectors hA)
      _ = _ := by
        rw [husimi_smul_sum]
        simp only [p, mul_comm]
  have hbound (U : SU n) : husimi A U ∈ Icc (0 : ℝ) 1 := by
    rw [hmixed]
    exact (convex_Icc 0 1).sum_mem (fun i _ => (hp U i).1) (hsum U) (fun i _ => hI i)
  let f (i : ι) (U : SU n) : ℝ := p U i * Φ (w i)
  have hf (i : ι) : Integrable (f i) μ := by
    let := compact_su n
    exact ((continuous_husimi (C i)).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfin : Integrable (fun U : SU n => ∑ i, f i U) μ :=
    integrable_finsetSum _ (fun i _ => hf i)
  calc
    _ ≤ ∫ U : SU n, ∑ i, f i U ∂μ := by
      refine integral_mono (conv_integrable (continuous_husimi A).measurable
        (Filter.Eventually.of_forall hbound) hΦ) hfin ?_
      intro U
      dsimp only
      rw [hmixed]
      exact hΦ.map_sum_le (fun i _ => (hp U i).1) (hsum U) (fun i _ => hI i)
    _ = ∑ i, (∫ U : SU n, p U i ∂μ) * Φ (w i) := by
      rw [integral_finsetSum _ (fun i _ => hf i)]
      simp only [f, integral_mul_const]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hw : w i = 0
      · simp [w, hw, hΦ0]
      · congr 1
        exact integral_husimi_eq_reference_mean hm μ (C i) (ht i)
          (projector_supported_of_symmetric _ (eigenvector_symmetric hA hs i hw))

private def splitTensorIndex (n m k : ℕ) :
    TensorIndex n (m + k) ≃ TensorIndex n m × TensorIndex n k :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

private lemma tensorPower_split {n m k : ℕ} (z : Fin (n + 2) → ℂ) (a : TensorIndex n (m + k)) :
    tensorPower z a = tensorPower z (splitTensorIndex n m k a).1 *
      tensorPower z (splitTensorIndex n m k a).2 := by
  calc
    _ = ∏ l : Fin m ⊕ Fin k, z (a (finSumFinEquiv l)) :=
      (Equiv.prod_comp finSumFinEquiv _).symm
    _ = _ := by
      rw [Fintype.prod_sum_type]
      rfl

open scoped Kronecker

private def amplify {n m : ℕ} (ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ) (k : ℕ) :
    Matrix (TensorIndex n (m + k)) (TensorIndex n (m + k)) ℂ :=
  (ρ ⊗ₖ (1 : Matrix (TensorIndex n k) (TensorIndex n k) ℂ)).submatrix
    (splitTensorIndex n m k) (splitTensorIndex n m k)

private def symmetrizeAmplify {n m : ℕ}
    (ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ) (k : ℕ) :
    Matrix (TensorIndex n (m + k)) (TensorIndex n (m + k)) ℂ :=
  symmetrize (Fin (n + 2)) (Fin (m + k)) * amplify ρ k *
    symmetrize (Fin (n + 2)) (Fin (m + k))

private lemma amplify_husimi {n m : ℕ} (ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ)
    (k : ℕ) (U : SU n) : husimi (amplify ρ k) U = husimi ρ U := by
  let z : Fin (n + 2) → ℂ := fun i => U.val i 0
  let v : TensorIndex n (m + k) → ℂ := tensorPower z
  let v₁ : TensorIndex n m → ℂ := tensorPower z
  let v₂ : TensorIndex n k → ℂ := tensorPower z
  let e := splitTensorIndex n m k
  have hv (a : TensorIndex n (m + k)) : v a = v₁ (e a).1 * v₂ (e a).2 :=
    tensorPower_split z a
  have hm (a : TensorIndex n (m + k)) :
      ((amplify ρ k) *ᵥ v) a = (ρ *ᵥ v₁) (e a).1 * v₂ (e a).2 := by
    change (∑ b, (ρ (e a).1 (e b).1 *
      (1 : Matrix (TensorIndex n k) (TensorIndex n k) ℂ) (e a).2 (e b).2) * v b) = _
    simp_rw [hv]
    have H := Equiv.sum_comp e (fun b =>
      (ρ (e a).1 b.1 * (1 : Matrix (TensorIndex n k) (TensorIndex n k) ℂ) (e a).2 b.2) *
        (v₁ b.1 * v₂ b.2))
    rw [H, Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    classical
    rw [Finset.sum_eq_single (e a).2]
    · simp [mul_assoc]
    · intro c _ hc
      simp [Matrix.one_apply_ne (Ne.symm hc)]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have h : pairing v ((amplify ρ k) *ᵥ v) = pairing v₁ (ρ *ᵥ v₁) * pairing v₂ v₂ := by
    unfold pairing dotProduct
    simp_rw [Pi.star_apply, hm, hv, star_mul]
    have H := Equiv.sum_comp e (fun b => (star (v₂ b.2) * star (v₁ b.1)) *
      ((ρ *ᵥ v₁) b.1 * v₂ b.2))
    rw [H, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  change (pairing v ((amplify ρ k) *ᵥ v)).re = (pairing v₁ (ρ *ᵥ v₁)).re
  rw [h, show pairing v₂ v₂ = 1 from tensor_column_unit U, mul_one]

private lemma symmetrizeAmplify_husimi {n m : ℕ}
    (ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ) (k : ℕ) (U : SU n) :
    husimi (symmetrizeAmplify ρ k) U = husimi ρ U := by
  let z : Fin (n + 2) → ℂ := fun i => U.val i 0
  let v : TensorIndex n (m + k) → ℂ := tensorPower z
  let P := symmetrize (Fin (n + 2)) (Fin (m + k))
  have hv : P *ᵥ v = v := symmetrize_tensorPower z
  have hP : Pᴴ = P := (symmetrize_hermitian _ _).eq
  change (pairing v ((P * amplify ρ k * P) *ᵥ v)).re = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, hv, ← hP, pairing_adjoint, hv]
  exact amplify_husimi ρ k U

private lemma symmetrizeAmplify_supported {n m : ℕ}
    (ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ) (k : ℕ) :
    SupportedOnSymmetricTensors (symmetrizeAmplify ρ k) := by
  intro a b π
  constructor
  · rw [symmetrizeAmplify, mul_assoc]
    simp only [Matrix.mul_apply, symmetrize_rows]
  · unfold symmetrizeAmplify
    simp only [Matrix.mul_apply, fun i => (symmetrize_supported n (m + k) i b π).2]

private lemma amplify_psd {n m : ℕ}
    {ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ} (hρ : ρ.PosSemidef) (k : ℕ) :
    (amplify ρ k).PosSemidef :=
  (hρ.kronecker Matrix.PosSemidef.one).submatrix (splitTensorIndex n m k)

private lemma amplify_sub {n m : ℕ}
    (A B : Matrix (TensorIndex n m) (TensorIndex n m) ℂ) (k : ℕ) :
    amplify (A - B) k = amplify A k - amplify B k := by
  ext i j
  simp [amplify, sub_mul]

private lemma amplify_one {n m : ℕ} (k : ℕ) :
    amplify (1 : Matrix (TensorIndex n m) (TensorIndex n m) ℂ) k = 1 := by
  unfold amplify
  rw [one_kronecker_one]
  ext i j
  simp [Matrix.one_apply, (splitTensorIndex n m k).injective.eq_iff]

private lemma symmetrizeAmplify_psd {n m : ℕ}
    {ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ} (hρ : ρ.PosSemidef) (k : ℕ) :
    (symmetrizeAmplify ρ k).PosSemidef := by
  have h := (amplify_psd hρ k).conjTranspose_mul_mul_same
    (symmetrize (Fin (n + 2)) (Fin (m + k)))
  rw [(symmetrize_hermitian _ _).eq] at h
  exact h

private lemma symmetrizeAmplify_compl_psd {n m : ℕ}
    {ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ} (hρ : (1 - ρ).PosSemidef) (k : ℕ) :
    (1 - symmetrizeAmplify ρ k).PosSemidef := by
  let P := symmetrize (Fin (n + 2)) (Fin (m + k))
  have hP : Pᴴ = P := (symmetrize_hermitian _ _).eq
  have hPP : P * P = P := symmetrize_idempotent
  have h1 := (amplify_psd hρ k).conjTranspose_mul_mul_same P
  rw [amplify_sub, amplify_one, hP, mul_sub, mul_one, sub_mul, hPP] at h1
  have h2 := posSemidef_conjTranspose_mul_self (1 - P)
  rw [conjTranspose_sub, conjTranspose_one, hP, sub_mul, one_mul, mul_sub, mul_one, hPP,
    sub_self, sub_zero] at h2
  have h := h2.add h1
  rw [← add_sub_assoc, sub_add_cancel] at h
  exact h

private lemma psd_complement_of_trace_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (ht : A.trace = 1) :
    (1 - A).PosSemidef := by
  let h := hA.isHermitian
  have he : ∑ i, h.eigenvalues i = 1 := by
    have hh := congrArg Complex.re (h.trace_eq_sum_eigenvalues.symm.trans ht)
    simpa [Complex.re_sum] using hh
  have hval (i : ι) : h.eigenvalues i ≤ 1 := by
    rw [← he]
    exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ _)
  let d : ι → ℂ := fun i => (1 : ℂ) - h.eigenvalues i
  have hd (i : ι) : 0 ≤ d i :=
    Complex.nonneg_iff.mpr ⟨by simpa [d, sub_nonneg] using hval i, by simp [d]⟩
  have hdiag : (Matrix.diagonal d).PosSemidef := Matrix.PosSemidef.diagonal hd
  let V := h.eigenvectorUnitary
  have H := hdiag.mul_mul_conjTranspose_same V.val
  have hv : V.val * V.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
  have hD : Matrix.diagonal d = 1 - Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [d]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hD, mul_sub, mul_one, sub_mul, hv] at H
  have hAe := h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hAe
  have hAe' : V.val * Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) * V.valᴴ = A := hAe.symm
  rwa [hAe'] at H

private lemma eigenvalues_mem_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hcomp : (1 - A).PosSemidef) (i : ι) :
    hA.isHermitian.eigenvalues i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨hA.eigenvalues_nonneg i, ?_⟩
  let v : ι → ℂ := fun j => hA.isHermitian.eigenvectorUnitary j i
  have hv : pairing v v = 1 := by
    rw [pairing_self, show ∑ j, ‖v j‖ ^ 2 = 1 from unit_eigenvector hA.isHermitian i,
      Complex.ofReal_one]
  have he : A *ᵥ v = (hA.isHermitian.eigenvalues i : ℂ) • v := hA.isHermitian.mulVec_eigenvectorBasis i
  have h := (Complex.nonneg_iff.mp (hcomp.dotProduct_mulVec_nonneg v)).1
  change 0 ≤ (pairing v ((1 - A) *ᵥ v)).re at h
  rw [sub_mulVec, one_mulVec, he, pairing, dotProduct_sub, dotProduct_smul] at h
  change 0 ≤ (pairing v v - (hA.isHermitian.eigenvalues i : ℂ) • pairing v v).re at h
  simpa [hv, smul_eq_mul, sub_nonneg] using h

/-- Symmetric tensor compression preserves the Husimi symbol, so Jensen bounds its integral
    by a normalized sum over the compressed spectrum. This is the finite bound in
    Lieb and Solovej, arXiv:1506.07633, Lemma 5.1. -/
private lemma convex_integral_le_amplified_sum {n m : ℕ}
    (μ : Measure (SU n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {A : Matrix (TensorIndex n m) (TensorIndex n m) ℂ} (hA : A.PosSemidef) (ht : A.trace = 1)
    {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Icc 0 1) Φ) (hΦ0 : Φ 0 = 0)
    (k : ℕ) (hk : 0 < m + k) :
    (∫ U : SU n, Φ (husimi A U) ∂μ) ≤
      (∫ U : SU n, reference (m + k) U ∂μ) *
        ∑ i, Φ ((symmetrizeAmplify_psd hA k).isHermitian.eigenvalues i) := by
  have hp := symmetrizeAmplify_psd hA k
  have hpc := symmetrizeAmplify_compl_psd (psd_complement_of_trace_one hA ht) k
  have h := convex_integral_le_eigenvalue_sum hk μ hp.isHermitian (eigenvalues_mem_unit hp hpc)
    (symmetrizeAmplify_supported A k) hΦ hΦ0
  simpa only [symmetrizeAmplify_husimi] using h

private def axis (n : ℕ) : Fin (n + 2) → ℂ := Pi.single 0 1

private lemma axis_unit (n : ℕ) : ∑ i, ‖axis n i‖ ^ 2 = 1 := by
  simp [axis, Pi.single_apply, apply_ite]

private lemma axis_psd (n m : ℕ) : (coherentMatrix (m := m) (axis n)).PosSemidef :=
  posSemidef_vecMulVec_self_star _

private def amplifiedEigenvalueSum {n m : ℕ}
    {ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ} (hρ : ρ.PosSemidef)
    (k : ℕ) (Φ : ℝ → ℝ) : ℝ :=
  ∑ i, Φ ((symmetrizeAmplify_psd hρ k).isHermitian.eigenvalues i)

private lemma eigenvalue_sum_gram {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ ℂ)
    (hu : (M * Mᴴ).IsHermitian) (hv : (Mᴴ * M).IsHermitian)
    (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 0) :
    ∑ i, Φ (hu.eigenvalues i) = ∑ j, Φ (hv.eigenvalues j) := by
  let f : ℂ → ℝ := Φ ∘ Complex.re
  have hc := congrArg Polynomial.roots (Matrix.charpoly_mul_comm' M Mᴴ)
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_X_pow, Polynomial.roots_X_pow, hu.roots_charpoly_eq_eigenvalues,
    hv.roots_charpoly_eq_eigenvalues] at hc
  have H := congrArg (fun s : Multiset ℂ => (s.map f).sum) hc
  simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_add,
    Multiset.sum_nsmul, Multiset.sum_singleton, f, Function.comp_apply, Complex.zero_re, hΦ0,
    nsmul_zero, zero_add, Multiset.map_map] at H
  exact H

private def insertTensorVector {n m : ℕ} (v : TensorIndex n m → ℂ) (k : ℕ) :
    Matrix (TensorIndex n (m + k)) (TensorIndex n k) ℂ :=
  fun i j => if (splitTensorIndex n m k i).2 = j then v (splitTensorIndex n m k i).1 else 0

private lemma insertTensorVector_mul_adj {n m : ℕ} (v : TensorIndex n m → ℂ) (k : ℕ) :
    insertTensorVector v k * (insertTensorVector v k)ᴴ = amplify (projector v) k := by
  classical
  ext i j
  let e := splitTensorIndex n m k
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i).2]
  · have hh (a b : TensorIndex n k) :
        (1 : Matrix (TensorIndex n k) (TensorIndex n k) ℂ) a b = if a = b then 1 else 0 :=
      Matrix.one_apply
    change (if (e i).2 = (e i).2 then v (e i).1 else 0) *
        star (if (e j).2 = (e i).2 then v (e j).1 else 0) =
      (v (e i).1 * star (v (e j).1)) *
        (1 : Matrix (TensorIndex n k) (TensorIndex n k) ℂ) (e i).2 (e j).2
    rw [hh]
    by_cases h : (e i).2 = (e j).2
    · simp [h]
    · simp [h, Ne.symm h]
  · intro l _ hl
    have H : insertTensorVector v k i l = 0 := if_neg (Ne.symm hl)
    rw [H, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- For a pure input the compressed spectrum, with its zero eigenvalues omitted,
    is the spectrum of the Gram matrix on the added tensor factors. -/
theorem amplified_eigenvalue_sum_pure_gram {n m : ℕ}
    (v : TensorIndex n m → ℂ) (k : ℕ) (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 0) :
    let M := symmetrize (Fin (n + 2)) (Fin (m + k)) * insertTensorVector v k
    amplifiedEigenvalueSum (posSemidef_vecMulVec_self_star v) k Φ =
      ∑ i, Φ ((posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i) := by
  dsimp only
  let L := insertTensorVector v k
  let P := symmetrize (Fin (n + 2)) (Fin (m + k))
  let M := P * L
  have he : symmetrizeAmplify (projector v) k = M * Mᴴ := by
    change P * amplify (projector v) k * P = (P * L) * (P * L)ᴴ
    rw [conjTranspose_mul, (symmetrize_hermitian _ _).eq, ← insertTensorVector_mul_adj v k]
    change P * (L * Lᴴ) * P = (P * L) * (Lᴴ * P)
    simp only [Matrix.mul_assoc]
  unfold amplifiedEigenvalueSum
  change _ = ∑ i, Φ ((posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i)
  have hc (A : Matrix (TensorIndex n (m + k)) (TensorIndex n (m + k)) ℂ) (hA : A.IsHermitian) :
      ∑ i, Φ (hA.eigenvalues i) = (A.charpoly.roots.map (Φ ∘ Complex.re)).sum := by
    rw [hA.roots_charpoly_eq_eigenvalues]
    simp [Multiset.map_map]
  rw [hc _ _]
  change ((symmetrizeAmplify (projector v) k).charpoly.roots.map (Φ ∘ Complex.re)).sum = _
  rw [he, ← hc _ (posSemidef_self_mul_conjTranspose M).isHermitian]
  exact eigenvalue_sum_gram M _ _ Φ hΦ0

/-! Coherent spectral approximation by disjoint blocks of tensor factors. -/

private lemma projector_mulVec_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (P : Matrix ι ι ℂ)
    (hP : P.IsHermitian) (hPP : P * P = P) (a : ι) :
    ∑ i, ‖(P *ᵥ (fun j => hA.eigenvectorUnitary j i)) a‖ ^ 2 = (P a a).re := by
  let V := hA.eigenvectorUnitary
  have hV : V.val * V.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
  have h : (P * V.val) * (P * V.val)ᴴ = P := by
    rw [conjTranspose_mul, hP.eq, ← Matrix.mul_assoc, Matrix.mul_assoc P, hV, mul_one, hPP]
  have h' := congrArg (fun M : Matrix ι ι ℂ => (M a a).re) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum] at h'
  convert h' using 1
  apply Finset.sum_congr rfl
  intro i _
  exact (Complex.normSq_eq_norm_sq _).symm.trans
    (congrArg Complex.re (Complex.mul_conj _)).symm

private lemma coherent_trace_le_word_average {n l : ℕ} (hl : 0 < l)
    (μ : Measure (SU n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (d : TensorIndex n l → ℝ) (hd : ∀ a, d a ∈ Icc (0 : ℝ) 1)
    {A : Matrix (TensorIndex n l) (TensorIndex n l) ℂ} (hA : A.IsHermitian)
    (hAP : A = symmetrize (Fin (n + 2)) (Fin l) * diagonal (fun a => (d a : ℂ)) *
      symmetrize (Fin (n + 2)) (Fin l))
    (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ (Icc 0 1) Φ) (hΦ0 : Φ 0 = 0) :
    (∫ U : SU n, reference l U ∂μ) * ∑ i, Φ (hA.eigenvalues i) ≤
      ∫ U : SU n, ∑ a : TensorIndex n l, ‖tensorPower (fun j => U.val j 0) a‖ ^ 2 * Φ (d a) ∂μ := by
  classical
  let P := symmetrize (Fin (n + 2)) (Fin l)
  have hP : P.IsHermitian := symmetrize_hermitian _ _
  have hPP : P * P = P := symmetrize_idempotent
  let v (i : TensorIndex n l) : TensorIndex n l → ℂ := fun j => hA.eigenvectorUnitary j i
  let w (i : TensorIndex n l) (a : TensorIndex n l) := ‖(P *ᵥ v i) a‖ ^ 2
  have hlambda (i : TensorIndex n l) : hA.eigenvalues i = ∑ a, w i a * d a := by
    have hv : pairing (v i) (v i) = 1 := by rw [pairing_self, unit_eigenvector hA i, Complex.ofReal_one]
    have hu := congrArg (fun x => (pairing (v i) x).re) (hA.mulVec_eigenvectorBasis i)
    change (pairing (v i) (A *ᵥ v i)).re =
      (pairing (v i) ((hA.eigenvalues i : ℂ) • v i)).re at hu
    have hr : pairing (v i) ((hA.eigenvalues i : ℂ) • v i) = hA.eigenvalues i := by
      rw [pairing, dotProduct_smul]
      change (hA.eigenvalues i : ℂ) * pairing (v i) (v i) = _
      rw [hv, mul_one]
    rw [hr, Complex.ofReal_re] at hu
    have hh := congrArg (fun M => (pairing (v i) (M *ᵥ v i)).re) hAP
    change (pairing (v i) (A *ᵥ v i)).re = (pairing (v i)
      ((P * diagonal (fun a => (d a : ℂ)) * P) *ᵥ v i)).re at hh
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hP.eq, pairing_adjoint, hP.eq] at hh
    rw [← hu, hh]
    simp only [pairing, dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Complex.re_sum, w, P]
    refine Finset.sum_congr rfl fun a _ => ?_
    let u := (symmetrize (Fin (n + 2)) (Fin l) *ᵥ v i) a
    change (star u * ((d a : ℂ) * u)).re = ‖u‖ ^ 2 * d a
    rw [show star u * ((d a : ℂ) * u) = (d a : ℂ) * (star u * u) by ring,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]
  have hJ (i : TensorIndex n l) : Φ (hA.eigenvalues i) ≤ ∑ a, w i a * Φ (d a) := by
    by_cases h0 : hA.eigenvalues i = 0
    · simp only [h0, hΦ0]
      apply le_of_eq
      symm
      apply Finset.sum_eq_zero
      intro a ha
      have hh := Finset.single_le_sum (f := fun b => w i b * d b)
        (fun b _ => mul_nonneg (sq_nonneg _) (hd b).1) ha
      rw [← hlambda, h0] at hh
      rcases mul_eq_zero.mp (le_antisymm hh (mul_nonneg (sq_nonneg _) (hd a).1)) with hw | hd0
      · simp [hw]
      · simp [hd0, hΦ0]
    · have hpA : P * A = A := by
        conv_lhs => rw [hAP]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
        exact hAP.symm
      have he := hA.mulVec_eigenvectorBasis i
      change A *ᵥ v i = (hA.eigenvalues i : ℂ) • v i at he
      have hp := congrArg (P *ᵥ ·) he
      rw [mulVec_mulVec, hpA, he, Matrix.mulVec_smul] at hp
      have hv : P *ᵥ v i = v i := by
        funext a
        exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h0) (congrFun hp a)).symm
      have hsum : ∑ a, w i a = 1 := by
        change ∑ a, ‖(P *ᵥ v i) a‖ ^ 2 = 1
        rw [hv]
        exact unit_eigenvector hA i
      rw [hlambda]
      exact hΦ.map_sum_le (fun a _ => sq_nonneg _) hsum (fun a _ => hd a)
  let c := ∫ U : SU n, reference l U ∂μ
  have hc : 0 ≤ c := integral_nonneg fun U => (reference_unit U).1
  have hdiag (a : TensorIndex n l) :
      c * (P a a).re = ∫ U : SU n, ‖tensorPower (fun j => U.val j 0) a‖ ^ 2 ∂μ := by
    have hh := congrArg (fun M : Matrix (TensorIndex n l) (TensorIndex n l) ℂ => (M a a).re)
      (resolution_of_identity hl μ)
    have hcont : Continuous fun U : SU n =>
        coherentMatrix (fun j => U.val j 0) a a :=
      (continuous_tensorPower_col a).mul (continuous_tensorPower_col a).star
    let := compact_su n
    have hi := hcont.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    change (∫ U : SU n, coherentMatrix (fun j => U.val j 0) a a ∂μ).re =
      ((c : ℂ) * P a a).re at hh
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hh
    rw [← hh]
    change RCLike.re (∫ U : SU n, coherentMatrix (fun j => U.val j 0) a a ∂μ) = _
    rw [← integral_re hi]
    apply integral_congr_ae
    filter_upwards with U
    change (tensorPower (fun j => U.val j 0) a * star (tensorPower (fun j => U.val j 0) a)).re = _
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hint (a : TensorIndex n l) :
      Integrable (fun U : SU n => ‖tensorPower (fun j => U.val j 0) a‖ ^ 2 * Φ (d a)) μ := by
    let := compact_su n
    exact (((continuous_tensorPower_col a).norm.pow 2).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ c * ∑ i, ∑ a, w i a * Φ (d a) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hJ i) hc
    _ = ∑ a, (c * (P a a).re) * Φ (d a) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_mul, projector_mulVec_sum hA P hP hPP]
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun a _ => hint a)]
      simp_rw [integral_mul_const, hdiag]

private def blockPos (m k : ℕ) : Fin (k + 1) × Fin m ≃ Fin (m + k * m) :=
  finProdFinEquiv.trans (finCongr (by rw [Nat.succ_mul, Nat.add_comm]))

private lemma blockPos_zero (m k : ℕ) (i : Fin m) :
    blockPos m k (0, i) = Fin.castAdd (k * m) i := by
  apply Fin.ext
  simp [blockPos, finProdFinEquiv]

private def blockWord {n m k : ℕ} (a : TensorIndex n (m + k * m)) (j : Fin (k + 1)) :
    TensorIndex n m := fun i => a (blockPos m k (j, i))

private def zeroWordIndicator {n m : ℕ} (a : TensorIndex n m) : ℝ :=
  if a = fun _ => 0 then 1 else 0

private lemma zeroWordIndicator_mem {n m : ℕ} (a : TensorIndex n m) :
    zeroWordIndicator a ∈ Icc (0 : ℝ) 1 := by
  unfold zeroWordIndicator
  split <;> simp

private lemma tensor_axis {n m : ℕ} (a : TensorIndex n m) :
    tensorPower (axis n) a = (zeroWordIndicator a : ℂ) := by
  by_cases ha : a = fun _ => 0
  · simp [ha, tensorPower, axis, zeroWordIndicator]
  · have hn : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    obtain ⟨i, hi⟩ := hn
    rw [zeroWordIndicator, if_neg ha, Complex.ofReal_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [axis, hi])

private lemma amplify_axis_diagonal {n m k : ℕ} :
    amplify (coherentMatrix (m := m) (axis n)) (k * m) =
      diagonal (fun a => (zeroWordIndicator (blockWord a 0) : ℂ)) := by
  classical
  let e := splitTensorIndex n m (k * m)
  have he (a : TensorIndex n (m + k * m)) : (e a).1 = blockWord a 0 := by
    funext i
    change a (Fin.castAdd (k * m) i) = a (blockPos m k (0, i))
    rw [blockPos_zero]
  ext a b
  change (tensorPower (axis n) (e a).1 * star (tensorPower (axis n) (e b).1)) *
    (1 : Matrix (TensorIndex n (k * m)) (TensorIndex n (k * m)) ℂ) (e a).2 (e b).2 = _
  rw [tensor_axis, tensor_axis, Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
  by_cases hab : a = b
  · subst b
    rw [Matrix.diagonal_apply_eq, he]
    simp only [if_true, mul_one]
    unfold zeroWordIndicator
    split <;> simp
  · rw [Matrix.diagonal_apply_ne _ hab]
    by_cases h₂ : (e a).2 = (e b).2
    · have h₁ : (e a).1 ≠ (e b).1 := fun h =>
        hab (e.injective (Prod.ext h h₂))
      by_cases ha : (e a).1 = fun _ => 0
      · have hb : (e b).1 ≠ fun _ => 0 := fun h => h₁ (ha.trans h.symm)
        simp [zeroWordIndicator, hb]
      · simp [zeroWordIndicator, ha]
    · simp [h₂]

private lemma compress_diagonal_permute {n l : ℕ} (d : TensorIndex n l → ℂ) (π : Equiv.Perm (Fin l)) :
    let P := symmetrize (Fin (n + 2)) (Fin l)
    P * diagonal (fun a => d (a ∘ π)) * P = P * diagonal d * P := by
  classical
  dsimp only
  let P := symmetrize (Fin (n + 2)) (Fin l)
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  let e : TensorIndex n l ≃ TensorIndex n l := Equiv.arrowCongr π.symm (Equiv.refl _)
  have he (i : TensorIndex n l) : e i = i ∘ π := rfl
  calc
    _ = ∑ i, (P a (e i) * d (e i)) * P (e i) b := by
      apply Finset.sum_congr rfl
      intro i _
      change P a i * d (i ∘ π) * P i b = _
      rw [he]
      have h₁ : P a (i ∘ π) = P a i := (symmetrize_supported n l a i π).2
      have h₂ : P (i ∘ π) b = P i b := (symmetrize_supported n l i b π).1
      rw [h₁, h₂]
    _ = _ := Equiv.sum_comp e (fun i => (P a i * d i) * P i b)

private def blockMean {n m k : ℕ} (a : TensorIndex n (m + k * m)) : ℝ :=
  ((k + 1 : ℝ)⁻¹) * ∑ j : Fin (k + 1), zeroWordIndicator (blockWord a j)

private lemma blockMean_mem {n m k : ℕ} (a : TensorIndex n (m + k * m)) :
    blockMean a ∈ Icc (0 : ℝ) 1 := by
  have hk : 0 < (k + 1 : ℝ) := by positivity
  refine ⟨mul_nonneg (inv_nonneg.mpr hk.le) (Finset.sum_nonneg fun j _ => (zeroWordIndicator_mem _).1), ?_⟩
  have hs : (∑ j : Fin (k + 1), zeroWordIndicator (blockWord a j)) ≤ k + 1 := by
    calc
      _ ≤ ∑ _ : Fin (k + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ => (zeroWordIndicator_mem _).2
      _ = _ := by simp
  exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hk.le)).trans_eq (inv_mul_cancel₀ hk.ne')

private lemma coherent_compress_blockMean (n m k : ℕ) :
    symmetrizeAmplify (coherentMatrix (m := m) (axis n)) (k * m) =
      symmetrize (Fin (n + 2)) (Fin (m + k * m)) * diagonal (fun a => (blockMean a : ℂ)) *
      symmetrize (Fin (n + 2)) (Fin (m + k * m)) := by
  classical
  let P := symmetrize (Fin (n + 2)) (Fin (m + k * m))
  let D (j : Fin (k + 1)) : Matrix (TensorIndex n (m + k * m)) _ ℂ :=
    diagonal (fun a => (zeroWordIndicator (blockWord a j) : ℂ))
  have hD (j : Fin (k + 1)) : P * D j * P = P * D 0 * P := by
    let π : Equiv.Perm (Fin (m + k * m)) := Equiv.permCongr (blockPos m k)
      ((Equiv.swap 0 j).prodCongr (Equiv.refl _))
    have hword (a : TensorIndex n (m + k * m)) : blockWord (a ∘ π) 0 = blockWord a j := by
      funext i
      change a (π (blockPos m k (0, i))) = a (blockPos m k (j, i))
      simp [π, Equiv.swap_apply_left]
    have h := compress_diagonal_permute
      (fun a : TensorIndex n (m + k * m) => (zeroWordIndicator (blockWord a 0) : ℂ)) π
    simpa only [hword] using h
  have hd : diagonal (fun a : TensorIndex n (m + k * m) => (blockMean a : ℂ)) =
      ((k + 1 : ℂ)⁻¹) • ∑ j, D j := by
    ext a b
    by_cases hab : a = b
    · subst b
      simp [blockMean, D, Complex.ofReal_sum, Matrix.sum_apply]
    · simp [D, Matrix.sum_apply, Matrix.diagonal_apply_ne _ hab]
  rw [symmetrizeAmplify, amplify_axis_diagonal, hd]
  change P * D 0 * P = P * (((k + 1 : ℂ)⁻¹) • ∑ j, D j) * P
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, hD]
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul]
  simp [Nat.cast_add, show (k + 1 : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero k]


private def sampleWeight {α ι : Type*} [Fintype ι] (w : α → ℝ) (a : ι → α) : ℝ :=
  ∏ i, w (a i)

private def sampleMean {α : Type*} {k : ℕ} (f : α → ℝ) (a : Fin (k + 1) → α) : ℝ :=
  (k + 1 : ℝ)⁻¹ * ∑ i, f (a i)

private lemma sampleMean_mem {α : Type*} {k : ℕ} {f : α → ℝ}
    (hf : ∀ a, f a ∈ Icc (0 : ℝ) 1) (a : Fin (k + 1) → α) :
    sampleMean f a ∈ Icc (0 : ℝ) 1 := by
  have hk : 0 < (k + 1 : ℝ) := by positivity
  refine ⟨mul_nonneg (inv_nonneg.mpr hk.le) (Finset.sum_nonneg fun i _ => (hf _).1), ?_⟩
  have h : (∑ i, f (a i)) ≤ ∑ _ : Fin (k + 1), (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => (hf _).2
  simp at h
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hk.le)).trans_eq (inv_mul_cancel₀ hk.ne')

private lemma sampleWeight_sum {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {w : α → ℝ} (hw : ∑ a, w a = 1) : ∑ a : ι → α, sampleWeight w a = 1 := by
  unfold sampleWeight
  rw [← Fintype.prod_sum (fun (_ : ι) (a : α) => w a)]
  simp [hw]

private lemma sampleVariance_le {α : Type*} [Fintype α]
    {w f : α → ℝ} (hw₀ : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1)
    (hf : ∀ a, f a ∈ Icc (0 : ℝ) 1)
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (he : ∑ a, w a * f a = p) (k : ℕ) :
    (∑ a : Fin (k + 1) → α, sampleWeight w a * (sampleMean f a - p) ^ 2) ≤ (k + 1 : ℝ)⁻¹ := by
  let c : ℝ := (k + 1 : ℝ)⁻¹
  let I := Fin (k + 1)
  let g (a : α) := f a - p
  have hmass : c * (k + 1) = 1 := inv_mul_cancel₀ (by positivity)
  have hg : ∑ a, w a * g a = 0 := by
    simp [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, he]
  have hsplit (a : I → α) : sampleMean f a - p = c * ∑ i, g (a i) := by
    simp only [sampleMean, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_sub, ← mul_assoc]
    have hcard : (Fintype.card I : ℝ) = k + 1 := by simp [I]
    rw [hcard, hmass, one_mul]
  have hd (i j : I) :
      ∑ a : I → α, sampleWeight w a * (g (a i) * g (a j)) ≤ if i = j then 1 else 0 := by
    classical
    let B (i t : I) (a : α) : ℝ := if t = i then g a else 1
    have HB (a : I → α) (i : I) : ∏ t, B i t (a t) = g (a i) := by
      change (∏ t : I, if t = i then g (a t) else 1) = _
      rw [Finset.prod_ite_eq']
      simp
    have hprod :
        (∑ a : I → α, sampleWeight w a * (g (a i) * g (a j))) =
          ∏ t : I, ∑ a, w a * (B i t a * B j t a) := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [sampleWeight, Finset.prod_mul_distrib, HB]
    rw [hprod]
    by_cases hij : i = j
    · subst j
      simp only [if_true]
      have hterm (t : I) : (∑ a, w a * (B i t a * B i t a)) =
          if t = i then ∑ a, w a * (g a * g a) else 1 := by
        by_cases ht : t = i <;> simp [B, ht, hw₁]
      simp_rw [hterm]
      rw [Finset.prod_ite_eq']
      simp only [Finset.mem_univ, if_true]
      refine (Finset.sum_le_sum (g := w) fun a _ => ?_).trans_eq hw₁
      apply mul_le_of_le_one_right (hw₀ a)
      have := (hf a).1
      have := (hf a).2
      have := hp.1
      have := hp.2
      have h₁ : -1 ≤ g a := by dsimp [g]; linarith
      have h₂ : g a ≤ 1 := by dsimp [g]; linarith
      nlinarith [mul_nonneg (show 0 ≤ 1 + g a by linarith) (show 0 ≤ 1 - g a by linarith)]
    · rw [if_neg hij, Finset.prod_eq_zero (Finset.mem_univ i)]
      simp [B, hij, hg]
  simp_rw [hsplit, mul_pow, ← mul_assoc, mul_comm (sampleWeight w _) (c ^ 2),
    mul_assoc (c ^ 2), ← Finset.mul_sum]
  have calcEq : (∑ a : I → α, sampleWeight w a * (∑ i, g (a i)) ^ 2) =
      ∑ i : I, ∑ j : I, ∑ a : I → α, sampleWeight w a * (g (a i) * g (a j)) := by
    simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  rw [calcEq]
  calc
    _ ≤ c ^ 2 * ∑ i : I, ∑ j : I, if i = j then (1 : ℝ) else 0 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hd i j)
        (sq_nonneg _)
    _ = _ := by
      have hh : (∑ i : I, ∑ j : I, if i = j then (1 : ℝ) else 0) = k + 1 := by
        simp [I]
      rw [hh, pow_two, mul_assoc, hmass, mul_one]

private lemma tendsto_sample_expectation {α : Type*} [Fintype α]
    {w f : α → ℝ} (hw₀ : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1)
    (hf : ∀ a, f a ∈ Icc (0 : ℝ) 1)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (he : ∑ a, w a * f a = p)
    {Φ : ℝ → ℝ} (hc : ContinuousAt Φ p)
    {C : ℝ} (hC : ∀ x ∈ Icc (0 : ℝ) 1, ‖Φ x‖ ≤ C) :
    Filter.Tendsto (fun k : ℕ => ∑ a : Fin (k + 1) → α, sampleWeight w a * Φ (sampleMean f a))
      Filter.atTop (nhds (Φ p)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (by linarith)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC p hp)
  have hbound {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
      |Φ y - Φ p| ≤ ε / 2 + (2 * C / δ ^ 2) * (y - p) ^ 2 := by
    by_cases hh : |y - p| < δ
    · have h := hclose (show dist y p < δ by simpa [Real.dist_eq] using hh)
      rw [Real.dist_eq] at h
      exact h.le.trans (le_add_of_nonneg_right (by positivity))
    · have hs : δ ^ 2 ≤ (y - p) ^ 2 := by
        rw [← sq_abs (y - p)]
        exact pow_le_pow_left₀ hδ.le (le_of_not_gt hh) 2
      have hb : |Φ y - Φ p| ≤ 2 * C := by
        rw [← Real.norm_eq_abs]
        linarith [norm_sub_le (Φ y) (Φ p), hC y hy, hC p hp]
      have ht := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * C / δ ^ 2 by positivity)
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne')] at ht
      linarith
  have hseq : Filter.Tendsto (fun k : ℕ => (2 * C / δ ^ 2) * (k + 1 : ℝ)⁻¹)
      Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa only [mul_zero] using ht.const_mul (2 * C / δ ^ 2)
  filter_upwards [hseq.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))] with k hk
  let I := Fin (k + 1)
  have hprob : ∑ a : I → α, sampleWeight w a = 1 := sampleWeight_sum hw₁
  have hnon (a : I → α) : 0 ≤ sampleWeight w a := Finset.prod_nonneg fun _ _ => hw₀ _
  rw [Real.dist_eq, show Φ p = (∑ a : I → α, sampleWeight w a) * Φ p by rw [hprob, one_mul],
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a : I → α, |sampleWeight w a * Φ (sampleMean f a) - sampleWeight w a * Φ p| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : I → α, sampleWeight w a * (ε / 2 + (2 * C / δ ^ 2) * (sampleMean f a - p) ^ 2) := by
      apply Finset.sum_le_sum
      intro a _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hnon a)]
      exact mul_le_mul_of_nonneg_left (hbound (sampleMean_mem hf a)) (hnon a)
    _ ≤ ε / 2 + (2 * C / δ ^ 2) * (k + 1 : ℝ)⁻¹ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hprob, one_mul]
      have hh : (∑ a : I → α, sampleWeight w a * (2 * C / δ ^ 2 * (sampleMean f a - p) ^ 2)) =
          (2 * C / δ ^ 2) * ∑ a : I → α, sampleWeight w a * (sampleMean f a - p) ^ 2 := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hh]
      have hcoef : 0 ≤ 2 * C / δ ^ 2 := div_nonneg (mul_nonneg (by norm_num) hC₀) (sq_nonneg δ)
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (sampleVariance_le hw₀ hw₁ hf p hp he k) hcoef) _
    _ < ε := by linarith


private def blockExpectation {n m : ℕ} (Φ : ℝ → ℝ) (k : ℕ) (U : SU n) : ℝ :=
  ∑ a : TensorIndex n (m + k * m),
    ‖tensorPower (fun j => U.val j 0) a‖ ^ 2 * Φ (blockMean a)

private lemma blockExpectation_eq {n m : ℕ} (Φ : ℝ → ℝ) (k : ℕ) (U : SU n) :
    blockExpectation (m := m) Φ k U =
      ∑ a : Fin (k + 1) → TensorIndex n m,
        sampleWeight (fun b => ‖tensorPower (fun j => U.val j 0) b‖ ^ 2) a *
          Φ (sampleMean zeroWordIndicator a) := by
  let e : TensorIndex n (m + k * m) ≃ (Fin (k + 1) → TensorIndex n m) :=
    ((blockPos m k).symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)
  let z : Fin (n + 2) → ℂ := fun j => U.val j 0
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro a _
  have h : tensorPower z a = ∏ j : Fin (k + 1), tensorPower z (e a j) := by
    change (∏ i : Fin (m + k * m), z (a i)) = ∏ j : Fin (k + 1), ∏ i : Fin m, z (a (blockPos m k (j, i)))
    calc
      _ = ∏ r : Fin (k + 1) × Fin m, z (a (blockPos m k r)) :=
        (Equiv.prod_comp (blockPos m k) _).symm
      _ = _ := Fintype.prod_prod_type _
  change ‖tensorPower z a‖ ^ 2 * Φ (blockMean a) =
    sampleWeight (fun b => ‖tensorPower z b‖ ^ 2) (e a) * Φ (blockMean a)
  rw [h, norm_prod, ← Finset.prod_pow]
  rfl

private lemma reference_ae_mem_open {n m : ℕ} (hm : 0 < m)
    (μ : Measure (SU n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    ∀ᵐ U ∂μ, reference m U ∈ Ioo (0 : ℝ) 1 := by
  let f : SU n → ℝ := fun U => ‖U.val 0 0‖ ^ 2
  have hf : Measurable f := ((continuous_subtype_val.matrix_elem 0 0).norm.pow 2).measurable
  have hg := (scalarModel_continuous n).measurable
  have h : ∀ᵐ U ∂μ, f U ∈ Ioo (0 : ℝ) 1 := by
    apply (ae_map_iff hf.aemeasurable measurableSet_Ioo).mp
    rw [show μ.map f = _ from reference_law μ]
    apply (ae_map_iff hg.aemeasurable measurableSet_Ioo).mpr
    rw [← restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun s hs => ?_
    have hs' : s ∈ Ioo (0 : ℝ) 1 := hs
    have hr : 0 < (1 / ((n : ℝ) + 1)) := by positivity
    exact ⟨sub_pos.mpr (Real.rpow_lt_one hs'.1.le hs'.2 hr), sub_lt_self _ (Real.rpow_pos_of_pos hs'.1 _)⟩
  filter_upwards [h] with U hU
  exact ⟨pow_pos hU.1 _, pow_lt_one₀ hU.1.le hU.2 hm.ne'⟩

private lemma blockExpectation_tendsto {n m : ℕ} (hm : 0 < m)
    (μ : Measure (SU n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ (Icc 0 1) Φ) :
    Filter.Tendsto (fun k : ℕ => ∫ U : SU n, blockExpectation (m := m) Φ k U ∂μ)
      Filter.atTop (nhds (∫ U : SU n, Φ (reference m U) ∂μ)) := by
  obtain ⟨C, hC⟩ := conv_bounded hΦ
  have hweight (k : ℕ) (U : SU n) :
      ∑ a : TensorIndex n k, ‖tensorPower (fun j => U.val j 0) a‖ ^ 2 = 1 := by
    have hh := tensor_column_unit (m := k) U
    rw [pairing_self] at hh
    exact Complex.ofReal_injective (hh.trans Complex.ofReal_one.symm)
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const C) ?_ ?_
  · intro k
    unfold blockExpectation
    exact (continuous_finsetSum _ fun a _ => ((continuous_tensorPower_col a).norm.pow 2).mul
      continuous_const).aestronglyMeasurable
  · intro k
    refine Filter.Eventually.of_forall fun U => ?_
    unfold blockExpectation
    calc
      _ ≤ ∑ a : TensorIndex n (m + k * m),
          ‖tensorPower (fun j => U.val j 0) a‖ ^ 2 * ‖Φ (blockMean a)‖ := by
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        apply Finset.sum_congr rfl
        intro a _
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      _ ≤ _ := by
        rw [show C = (∑ a : TensorIndex n (m + k * m), ‖tensorPower (fun j => U.val j 0) a‖ ^ 2) * C by
          rw [hweight, one_mul], Finset.sum_mul]
        exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hC _ (blockMean_mem a)) (sq_nonneg _)
  · filter_upwards [reference_ae_mem_open hm μ] with U hU
    let W (b : TensorIndex n m) := ‖tensorPower (fun j => U.val j 0) b‖ ^ 2
    have he : ∑ b, W b * zeroWordIndicator b = reference m U := by
      classical
      rw [Finset.sum_eq_single (fun _ => 0)]
      · simp [W, zeroWordIndicator, tensorPower, reference, ← pow_mul, mul_comm m 2]
      · intro b _ hb
        simp [zeroWordIndicator, hb]
      · simp
    have hcont : ContinuousOn Φ (Ioo (0 : ℝ) 1) := by simpa using hΦ.continuousOn_interior
    simp_rw [blockExpectation_eq]
    exact tendsto_sample_expectation (w := W) (fun _ => sq_nonneg _) (hweight m U)
      zeroWordIndicator_mem (Ioo_subset_Icc_self hU) he (hcont.continuousAt (isOpen_Ioo.mem_nhds hU)) hC


/-! Decomposing a permutation by the tensor factors it exchanges. -/

private def leftSide {α β : Type*} : α ⊕ β → Bool
  | .inl _ => true
  | .inr _ => false

private def leftSideEquiv (α β : Type*) : {x : α ⊕ β // leftSide x = true} ≃ α where
  toFun
    | ⟨.inl a, _⟩ => a
  invFun a := ⟨.inl a, rfl⟩
  left_inv := by rintro ⟨a | b, h⟩
                 · rfl
                 · cases h
  right_inv _ := rfl

private def rightSideEquiv (α β : Type*) : {x : α ⊕ β // leftSide x = false} ≃ β where
  toFun
    | ⟨.inr b, _⟩ => b
  invFun b := ⟨.inr b, rfl⟩
  left_inv := by rintro ⟨a | b, h⟩
                 · cases h
                 · rfl
  right_inv _ := rfl

private lemma eq_sumCongr_of_leftSide {α β : Type*} (τ : Equiv.Perm (α ⊕ β))
    (hτ : ∀ x, leftSide (τ x) = leftSide x) :
    ∃ (τa : Equiv.Perm α) (τb : Equiv.Perm β), τ = τa.sumCongr τb := by
  let L := leftSideEquiv α β
  let R := rightSideEquiv α β
  let EL : Equiv.Perm {x : α ⊕ β // leftSide x = true} :=
    τ.subtypeEquiv fun x => by rw [hτ]
  let ER : Equiv.Perm {x : α ⊕ β // leftSide x = false} :=
    τ.subtypeEquiv fun x => by rw [hτ]
  refine ⟨L.permCongr EL, R.permCongr ER, ?_⟩
  apply Equiv.ext
  rintro (a | b)
  · change τ (.inl a) = ((L.symm (L (EL ⟨.inl a, rfl⟩))) : α ⊕ β)
    rw [L.symm_apply_apply]
    rfl
  · change τ (.inr b) = ((R.symm (R (ER ⟨.inr b, rfl⟩))) : α ⊕ β)
    rw [R.symm_apply_apply]
    rfl

private def swapShared {α β γ : Type*} :
    (α ⊕ β) ⊕ (α ⊕ γ) → (α ⊕ β) ⊕ (α ⊕ γ)
  | .inl (.inl x) => .inr (.inl x)
  | .inr (.inl x) => .inl (.inl x)
  | .inl (.inr x) => .inl (.inr x)
  | .inr (.inr x) => .inr (.inr x)

private def swapSharedPerm (α β γ : Type*) : Equiv.Perm ((α ⊕ β) ⊕ (α ⊕ γ)) where
  toFun := swapShared
  invFun := swapShared
  left_inv := by rintro ((x | x) | (x | x)) <;> rfl
  right_inv := by rintro ((x | x) | (x | x)) <;> rfl

private def crossSwap {m k r t u : ℕ} (f : Fin r ⊕ Fin t ≃ Fin m)
    (g : Fin r ⊕ Fin u ≃ Fin k) : Equiv.Perm (Fin m ⊕ Fin k) :=
  (f.sumCongr g).permCongr (swapSharedPerm _ _ _)

private lemma exists_crossSwap {m k : ℕ} (σ : Equiv.Perm (Fin m ⊕ Fin k)) :
    ∃ (r t u : ℕ) (f : Fin r ⊕ Fin t ≃ Fin m) (g : Fin r ⊕ Fin u ≃ Fin k)
      (τa : Equiv.Perm (Fin m)) (τb : Equiv.Perm (Fin k)),
      σ = (crossSwap f g).trans (τa.sumCongr τb) := by
  classical
  let p (x : Fin m) := leftSide (σ (.inl x)) = false
  let q (x : Fin k) := leftSide (σ (.inr x)) = true
  have hn (x : Fin k) : (leftSide (σ (.inr x)) = false) ↔ ¬ q x := by
    unfold q
    cases leftSide (σ (.inr x)) <;> simp
  let eR : {x : Fin m ⊕ Fin k // leftSide (σ x) = false} ≃ Fin k :=
    σ.subtypeEquivOfSubtype.trans (rightSideEquiv _ _)
  let eS : {x : Fin m ⊕ Fin k // leftSide (σ x) = false} ≃
      {x : Fin m // p x} ⊕ {x : Fin k // ¬ q x} :=
    Equiv.subtypeSum.trans ((Equiv.refl _).sumCongr (Equiv.subtypeEquivRight hn))
  have hs : Fintype.card {x : Fin m // p x} + Fintype.card {x : Fin k // ¬ q x} = k := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr (eS.symm.trans eR)
  have ht : Fintype.card {x : Fin k // q x} + Fintype.card {x : Fin k // ¬ q x} = k := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr (Equiv.sumCompl q)
  let r := Fintype.card {x : Fin m // p x}
  let t := Fintype.card {x : Fin m // ¬ p x}
  let u := Fintype.card {x : Fin k // ¬ q x}
  have hr : Fintype.card {x : Fin k // q x} = r := by omega
  let f : Fin r ⊕ Fin t ≃ Fin m :=
    ((Fintype.equivFin _).symm.sumCongr (Fintype.equivFin _).symm).trans (Equiv.sumCompl p)
  let g : Fin r ⊕ Fin u ≃ Fin k :=
    ((Fintype.equivFinOfCardEq hr).symm.sumCongr (Fintype.equivFin _).symm).trans (Equiv.sumCompl q)
  let s := crossSwap f g
  have hmatch (x : Fin m ⊕ Fin k) : leftSide (σ x) = leftSide (s x) := by
    obtain ⟨((a | a) | (b | b)), rfl⟩ := (f.sumCongr g).surjective x
    · have h : p (f (.inl a)) := ((Fintype.equivFin _).symm a).2
      simpa [s, crossSwap, swapSharedPerm, swapShared, p, leftSide] using h
    · have h : ¬ p (f (.inr a)) := ((Fintype.equivFin _).symm a).2
      have hh : leftSide (σ (.inl (f (.inr a)))) = true := by
        dsimp [p] at h
        cases hE : leftSide (σ (.inl (f (.inr a)))) <;> simp [hE] at h ⊢
      simpa [s, crossSwap, swapSharedPerm, swapShared, leftSide] using hh
    · have h : q (g (.inl b)) := ((Fintype.equivFinOfCardEq hr).symm b).2
      simpa [s, crossSwap, swapSharedPerm, swapShared, q, leftSide] using h
    · have h : ¬ q (g (.inr b)) := ((Fintype.equivFin _).symm b).2
      have hh := (hn (g (.inr b))).mpr h
      simpa [s, crossSwap, swapSharedPerm, swapShared, leftSide] using hh
  obtain ⟨τa, τb, hτ⟩ := eq_sumCongr_of_leftSide (s.symm.trans σ) fun x => by
    change leftSide (σ (s.symm x)) = _
    rw [hmatch, s.apply_symm_apply]
  refine ⟨r, t, u, f, g, τa, τb, ?_⟩
  rw [← hτ, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]

private def mergeWord {α β γ ι : Type*} (e : α ⊕ β ≃ γ)
    (a : α → ι) (b : β → ι) : γ → ι := (Sum.elim a b) ∘ e.symm

private lemma mergeWord_inl {α β γ ι : Type*} (e : α ⊕ β ≃ γ)
    (a : α → ι) (b : β → ι) (i : α) : mergeWord e a b (e (.inl i)) = a i := by
  simp [mergeWord]

private lemma mergeWord_inr {α β γ ι : Type*} (e : α ⊕ β ≃ γ)
    (a : α → ι) (b : β → ι) (i : β) : mergeWord e a b (e (.inr i)) = b i := by
  simp [mergeWord]

private def mergeWordEquiv {α β γ ι : Type*} (e : α ⊕ β ≃ γ) :
    (α → ι) × (β → ι) ≃ (γ → ι) :=
  (Equiv.sumArrowEquivProdArrow α β ι).symm.trans (e.arrowCongr (Equiv.refl ι))

private lemma mergeWordEquiv_apply {α β γ ι : Type*} (e : α ⊕ β ≃ γ)
    (a : α → ι) (b : β → ι) : mergeWordEquiv e (a, b) = mergeWord e a b := rfl

private def reducedMatrix {n m r t : ℕ} (f : Fin r ⊕ Fin t ≃ Fin m)
    (v : TensorIndex n m → ℂ) : Matrix (TensorIndex n r) (TensorIndex n r) ℂ :=
  let V : Matrix (TensorIndex n r) (TensorIndex n t) ℂ := fun a b => v (mergeWord f a b)
  V * Vᴴ

private lemma reducedMatrix_apply {n m r t : ℕ} (f : Fin r ⊕ Fin t ≃ Fin m)
    (v : TensorIndex n m → ℂ) (a b : TensorIndex n r) :
    reducedMatrix f v a b = ∑ c : TensorIndex n t, v (mergeWord f a c) * star (v (mergeWord f b c)) := rfl

private lemma reducedMatrix_psd {n m r t : ℕ} (f : Fin r ⊕ Fin t ≃ Fin m)
    (v : TensorIndex n m → ℂ) : (reducedMatrix f v).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

private lemma reducedMatrix_trace {n m r t : ℕ} (f : Fin r ⊕ Fin t ≃ Fin m)
    (v : TensorIndex n m → ℂ) (hv : ∑ a, ‖v a‖ ^ 2 = 1) : (reducedMatrix f v).trace = 1 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, reducedMatrix_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
  have h :
      ∑ a : TensorIndex n r, ∑ b : TensorIndex n t, ‖v (mergeWord f a b)‖ ^ 2 = 1 := by
    calc
      _ = ∑ a : TensorIndex n r × TensorIndex n t, ‖v (mergeWordEquiv f a)‖ ^ 2 :=
        (Fintype.sum_prod_type _).symm
      _ = ∑ a, ‖v a‖ ^ 2 := Equiv.sum_comp (mergeWordEquiv f) (fun a : TensorIndex n m => ‖v a‖ ^ 2)
      _ = 1 := hv
  rw [h, Complex.ofReal_one]

private lemma reducedMatrix_supported {n m r t : ℕ} (f : Fin r ⊕ Fin t ≃ Fin m)
    (v : TensorIndex n m → ℂ) (hv : SymmetricVector v) :
    SupportedOnSymmetricTensors (reducedMatrix f v) := by
  intro a b σ
  have h (x : TensorIndex n r) (y : TensorIndex n t) :
      v (mergeWord f (x ∘ σ) y) = v (mergeWord f x y) := by
    let π : Equiv.Perm (Fin m) := f.permCongr (σ.sumCongr (Equiv.refl _))
    have he : mergeWord f (x ∘ σ) y = mergeWord f x y ∘ π := by
      funext i
      obtain ⟨(i | i), rfl⟩ := f.surjective i <;>
        simp [π, mergeWord, Function.comp_apply]
    rw [he, hv]
  simp only [reducedMatrix_apply, h, and_self]

private lemma reducedMatrix_axis {n m r t : ℕ} (f : Fin r ⊕ Fin t ≃ Fin m) :
    reducedMatrix f (tensorPower (m := m) (axis n)) = coherentMatrix (m := r) (axis n) := by
  classical
  have hprod (a : TensorIndex n r) (b : TensorIndex n t) :
      tensorPower (axis n) (mergeWord f a b) = tensorPower (axis n) a * tensorPower (axis n) b := by
    calc
      _ = ∏ j : Fin r ⊕ Fin t, axis n (mergeWord f a b (f j)) := (Equiv.prod_comp f _).symm
      _ = _ := by simp [Fintype.prod_sum_type, mergeWord_inl, mergeWord_inr, tensorPower]
  ext a b
  rw [reducedMatrix_apply]
  simp_rw [hprod, star_mul, show ∀ x y z w : ℂ, (x * y) * (z * w) = (x * w) * (y * z) by
    intros; ring, ← Finset.mul_sum]
  have h : (∑ c : TensorIndex n t, tensorPower (axis n) c * star (tensorPower (axis n) c)) = 1 := by
    simp only [mul_comm (tensorPower _ _)]
    change pairing (tensorPower (m := t) (axis n)) (tensorPower (axis n)) = 1
    rw [tensor_pairing, pairing_self, axis_unit, Complex.ofReal_one, one_pow]
  rw [h, mul_one]
  rfl


private lemma permTensor_mul_apply {ι κ J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (π : Equiv.Perm κ) (B : Matrix (κ → ι) J ℂ)
    (a : κ → ι) (j : J) : (permTensor (ι := ι) π * B) a j = B (a ∘ π) j :=
  permTensor_mulVec π (B · j) a

private lemma symmetrize_mul_permTensor {n l : ℕ} (π : Equiv.Perm (Fin l)) :
    symmetrize (Fin (n + 2)) (Fin l) * permTensor π = symmetrize (Fin (n + 2)) (Fin l) := by
  let P := symmetrize (Fin (n + 2)) (Fin l)
  have he : permTensor π⁻¹ * P = P := by
    ext a b
    rw [permTensor_mul_apply]
    exact symmetrize_rows _ _ _
  have h := congrArg conjTranspose he
  simpa only [conjTranspose_mul, permTensor_adj, inv_inv,
    (symmetrize_hermitian (Fin (n + 2)) (Fin l)).eq, P] using h

private def liftPerm {m k : ℕ} (σ : Equiv.Perm (Fin m ⊕ Fin k)) :
    Equiv.Perm (Fin (m + k)) := finSumFinEquiv.permCongr σ

private lemma liftPerm_inl {m k : ℕ} (τ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin k))
    (i : Fin m) : liftPerm (τ.sumCongr σ) (Fin.castAdd k i) = Fin.castAdd k (τ i) := by
  change liftPerm (τ.sumCongr σ) (finSumFinEquiv (.inl i)) = finSumFinEquiv (.inl (τ i))
  simp [liftPerm]

private lemma liftPerm_inr {m k : ℕ} (τ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin k))
    (i : Fin k) : liftPerm (τ.sumCongr σ) (Fin.natAdd m i) = Fin.natAdd m (σ i) := by
  change liftPerm (τ.sumCongr σ) (finSumFinEquiv (.inr i)) = finSumFinEquiv (.inr (σ i))
  simp [liftPerm]

private lemma splitTensorIndex_comp {n m k : ℕ} (a : TensorIndex n (m + k))
    (τ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin k)) :
    splitTensorIndex n m k (a ∘ liftPerm (τ.sumCongr σ)) =
      ((splitTensorIndex n m k a).1 ∘ τ, (splitTensorIndex n m k a).2 ∘ σ) := by
  apply Prod.ext
  · funext i
    exact congrArg a (liftPerm_inl τ σ i)
  · funext i
    exact congrArg a (liftPerm_inr τ σ i)

private def insertSymmetric {n m : ℕ} (v : TensorIndex n m → ℂ) (k : ℕ) :
    Matrix (TensorIndex n (m + k)) (TensorIndex n k) ℂ :=
  insertTensorVector v k * symmetrize (Fin (n + 2)) (Fin k)

private lemma insertSymmetric_apply {n m : ℕ} (v : TensorIndex n m → ℂ) (k : ℕ)
    (a : TensorIndex n (m + k)) (b : TensorIndex n k) :
    insertSymmetric v k a b =
      v (splitTensorIndex n m k a).1 *
        symmetrize (Fin (n + 2)) (Fin k) (splitTensorIndex n m k a).2 b := by
  classical
  rw [insertSymmetric, Matrix.mul_apply, Finset.sum_eq_single (splitTensorIndex n m k a).2]
  · simp [insertTensorVector]
  · intro j _ hj
    simp [insertTensorVector, Ne.symm hj]
  · simp

private lemma symmetrize_insertSymmetric {n m : ℕ} (v : TensorIndex n m → ℂ) (k : ℕ) :
    symmetrize (Fin (n + 2)) (Fin (m + k)) * insertSymmetric v k =
      symmetrize (Fin (n + 2)) (Fin (m + k)) * insertTensorVector v k := by
  classical
  let P := symmetrize (Fin (n + 2)) (Fin (m + k))
  let L := insertTensorVector v k
  let e := splitTensorIndex n m k
  have he (σ : Equiv.Perm (Fin k)) :
      L * permTensor (ι := Fin (n + 2)) σ = permTensor (ι := Fin (n + 2)) (liftPerm ((Equiv.refl (Fin m)).sumCongr σ)) * L := by
    ext a b
    rw [permTensor_mul_apply, Matrix.mul_apply, Finset.sum_eq_single (e a).2]
    · have h := splitTensorIndex_comp a (Equiv.refl _) σ
      simp only [L, insertTensorVector]
      rw [h]
      by_cases hh : (e a).2 ∘ σ = b <;> simp [e, permTensor, hh]
    · intro c _ hc
      simp [L, insertTensorVector, e, Ne.symm hc]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have h (σ : Equiv.Perm (Fin k)) : (P * L) * permTensor (ι := Fin (n + 2)) σ = P * L := by
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, symmetrize_mul_permTensor]
  change P * (L * symmetrize (Fin (n + 2)) (Fin k)) = P * L
  rw [← Matrix.mul_assoc, symmetrize, Matrix.mul_smul, Matrix.mul_sum]
  simp only [h, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul]
  rw [Finset.card_univ, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

private def gramTerm {n m : ℕ} (v : TensorIndex n m → ℂ) {k : ℕ}
    (σ : Equiv.Perm (Fin m ⊕ Fin k)) : Matrix (TensorIndex n k) (TensorIndex n k) ℂ :=
  let L : Matrix (TensorIndex n (m + k)) (TensorIndex n k) ℂ := insertSymmetric v k
  Lᴴ * (permTensor (ι := Fin (n + 2)) (liftPerm σ) * L)

private lemma gramTerm_apply {n m : ℕ} (v : TensorIndex n m → ℂ) {k : ℕ}
    (σ : Equiv.Perm (Fin m ⊕ Fin k)) (a b : TensorIndex n k) :
    gramTerm v σ a b = ∑ x, star (insertSymmetric v k x a) *
      insertSymmetric v k (x ∘ liftPerm σ) b := by
  rw [gramTerm, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, permTensor_mul_apply]

private lemma gramTerm_block_invariant {n m : ℕ} (v : TensorIndex n m → ℂ) (hv : SymmetricVector v)
    {k : ℕ} (σ : Equiv.Perm (Fin m ⊕ Fin k)) (τa : Equiv.Perm (Fin m)) (τb : Equiv.Perm (Fin k)) :
    gramTerm v (σ.trans (τa.sumCongr τb)) = gramTerm v σ := by
  let τ := liftPerm (τa.sumCongr τb)
  let e : TensorIndex n (m + k) ≃ TensorIndex n (m + k) := τ.symm.arrowCongr (Equiv.refl _)
  have he (x : TensorIndex n (m + k)) : e x = x ∘ τ := rfl
  have hh (x : TensorIndex n (m + k)) (a : TensorIndex n k) :
      insertSymmetric v k (e x) a = insertSymmetric v k x a := by
    rw [he, insertSymmetric_apply, insertSymmetric_apply, splitTensorIndex_comp, hv, symmetrize_rows]
  ext a b
  rw [gramTerm_apply, gramTerm_apply, ← Equiv.sum_comp e (fun x =>
    star (insertSymmetric v k x a) * insertSymmetric v k (x ∘ liftPerm σ) b)]
  apply Finset.sum_congr rfl
  intro x _
  rw [hh]
  congr 2
  funext i
  change x (liftPerm (σ.trans (τa.sumCongr τb)) i) =
    x (τ (liftPerm σ i))
  simp [τ, liftPerm]

private lemma gram_eq_average {n m : ℕ} (v : TensorIndex n m → ℂ) (k : ℕ) :
    let M := symmetrize (Fin (n + 2)) (Fin (m + k)) * insertTensorVector v k
    Mᴴ * M = (Fintype.card (Equiv.Perm (Fin m ⊕ Fin k)) : ℂ)⁻¹ • ∑ σ, gramTerm v σ := by
  let P := symmetrize (Fin (n + 2)) (Fin (m + k))
  let L := insertSymmetric v k
  change (P * insertTensorVector v k)ᴴ * (P * insertTensorVector v k) = _
  rw [← symmetrize_insertSymmetric, conjTranspose_mul, (symmetrize_hermitian (Fin (n + 2)) (Fin (m + k))).eq,
    Matrix.mul_assoc, ← Matrix.mul_assoc P, symmetrize_idempotent]
  change Lᴴ * (P * L) = _
  let e := finSumFinEquiv.permCongr (α' := Fin m ⊕ Fin k) (β' := Fin (m + k))
  have hP : P = (Fintype.card (Equiv.Perm (Fin m ⊕ Fin k)) : ℂ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin m ⊕ Fin k), permTensor (liftPerm σ) := by
    unfold P symmetrize
    rw [← Fintype.card_congr e, ← Equiv.sum_comp e]
    rfl
  rw [hP, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  rfl


private def extendAlong {n r u k : ℕ} (g : Fin r ⊕ Fin u ≃ Fin k)
    (B : Matrix (TensorIndex n r) (TensorIndex n r) ℂ) :
    Matrix (TensorIndex n k) (TensorIndex n k) ℂ :=
  let e := (mergeWordEquiv g (ι := Fin (n + 2))).symm
  (B ⊗ₖ (1 : Matrix (TensorIndex n u) (TensorIndex n u) ℂ)).submatrix e e

private def compressAlong {n r u k : ℕ} (g : Fin r ⊕ Fin u ≃ Fin k)
    (B : Matrix (TensorIndex n r) (TensorIndex n r) ℂ) :
    Matrix (TensorIndex n k) (TensorIndex n k) ℂ :=
  let P := symmetrize (Fin (n + 2)) (Fin k)
  P * extendAlong g B * P

private lemma compressAlong_apply {n r u k : ℕ} (g : Fin r ⊕ Fin u ≃ Fin k)
    (B : Matrix (TensorIndex n r) (TensorIndex n r) ℂ) (a b : TensorIndex n k) :
    compressAlong g B a b =
      ∑ x : TensorIndex n r, ∑ z : TensorIndex n u, ∑ y : TensorIndex n r,
        symmetrize (Fin (n + 2)) (Fin k) a (mergeWord g x z) *
          (B x y * symmetrize (Fin (n + 2)) (Fin k) (mergeWord g y z) b) := by
  classical
  let P := symmetrize (Fin (n + 2)) (Fin k)
  let e := mergeWordEquiv g (ι := Fin (n + 2))
  have h (x : TensorIndex n r) (z : TensorIndex n u) (y : TensorIndex n r) (w : TensorIndex n u) :
      extendAlong g B (e (x, z)) (e (y, w)) = B x y * if z = w then 1 else 0 := by
    change B (e.symm (e (x, z))).1 (e.symm (e (y, w))).1 *
      (1 : Matrix (TensorIndex n u) (TensorIndex n u) ℂ) (e.symm (e (x, z))).2 (e.symm (e (y, w))).2 = _
    rw [e.symm_apply_apply, e.symm_apply_apply, Matrix.one_apply]
  rw [compressAlong, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.mul_apply]
  rw [← Equiv.sum_comp e (fun x => P a x * ∑ y, extendAlong g B x y * P y b), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.mul_sum]
  congr 1
  rw [← Equiv.sum_comp e (fun y => extendAlong g B (e (x, z)) y * P y b), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single z]
  · rw [h, if_pos rfl, mul_one]
    rfl
  · intro j _ hj
    rw [h, if_neg (Ne.symm hj), mul_zero, zero_mul]
  · simp

private lemma split_crossSwap {n m k r t u : ℕ} (f : Fin r ⊕ Fin t ≃ Fin m) (g : Fin r ⊕ Fin u ≃ Fin k)
    (x y : TensorIndex n r) (z : TensorIndex n u) (w : TensorIndex n t) :
    let a := (splitTensorIndex n m k).symm (mergeWord f y w, mergeWord g x z)
    splitTensorIndex n m k (a ∘ liftPerm (crossSwap f g)) = (mergeWord f x w, mergeWord g y z) := by
  dsimp only
  apply Prod.ext
  · funext i
    change (splitTensorIndex n m k).symm (mergeWord f y w, mergeWord g x z)
      (liftPerm (crossSwap f g) (finSumFinEquiv (.inl i))) = mergeWord f x w i
    obtain ⟨(i | i), rfl⟩ := f.surjective i <;>
      simp [liftPerm, crossSwap, swapSharedPerm, swapShared, splitTensorIndex, mergeWord]
  · funext i
    change (splitTensorIndex n m k).symm (mergeWord f y w, mergeWord g x z)
      (liftPerm (crossSwap f g) (finSumFinEquiv (.inr i))) = mergeWord g y z i
    obtain ⟨(i | i), rfl⟩ := g.surjective i <;>
      simp [liftPerm, crossSwap, swapSharedPerm, swapShared, splitTensorIndex, mergeWord]

private lemma gramTerm_crossSwap {n m k r t u : ℕ} (f : Fin r ⊕ Fin t ≃ Fin m) (g : Fin r ⊕ Fin u ≃ Fin k)
    (v : TensorIndex n m → ℂ) :
    gramTerm v (crossSwap f g) = compressAlong g (reducedMatrix f v) := by
  classical
  let I := Fin (n + 2)
  let e₀ := splitTensorIndex n m k
  let e₁ := mergeWordEquiv f (ι := I)
  let e₂ := mergeWordEquiv g (ι := I)
  let e := (Equiv.prodComm _ _).trans ((e₁.prodCongr e₂).trans e₀.symm)
  let P := symmetrize I (Fin k)
  ext a b
  rw [gramTerm_apply, compressAlong_apply, ← Equiv.sum_comp e (fun x =>
    star (insertSymmetric v k x a) * insertSymmetric v k (x ∘ liftPerm (crossSwap f g)) b),
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  simp only [reducedMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  have h1 : e₀ (e ((x,z),(y,w))) = (mergeWord f y w, mergeWord g x z) :=
    e₀.apply_symm_apply _
  have h2 := split_crossSwap f g x y z w
  rw [insertSymmetric_apply, insertSymmetric_apply]
  change star (v (e₀ (e ((x,z),(y,w)))).1 * P (e₀ (e ((x,z),(y,w)))).2 a) *
    (v (e₀ (e ((x,z),(y,w)) ∘ liftPerm (crossSwap f g))).1 *
      P (e₀ (e ((x,z),(y,w)) ∘ liftPerm (crossSwap f g))).2 b) = _
  rw [h1]
  change _ * (v (e₀ ((e₀.symm (mergeWord f y w, mergeWord g x z)) ∘ liftPerm (crossSwap f g))).1 *
    P (e₀ ((e₀.symm (mergeWord f y w, mergeWord g x z)) ∘ liftPerm (crossSwap f g))).2 b) = _
  rw [h2, star_mul]
  have hP (i j : TensorIndex n k) : star (P i j) = P j i :=
    congrArg (fun M : Matrix (TensorIndex n k) (TensorIndex n k) ℂ => M j i)
      (symmetrize_hermitian I (Fin k)).eq
  rw [hP]
  ring

private lemma permTensor_mul_right_apply {ι κ J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (π : Equiv.Perm κ) (B : Matrix J (κ → ι) ℂ)
    (i : J) (a : κ → ι) : (B * permTensor (ι := ι) π) i a = B i (a ∘ π.symm) := by
  have h := permTensor_mul_apply π⁻¹ Bᴴ a i
  rw [← permTensor_adj, ← conjTranspose_mul] at h
  exact star_injective h

private lemma compressAlong_eq {n r u : ℕ} (g : Fin r ⊕ Fin u ≃ Fin (r + u))
    (B : Matrix (TensorIndex n r) (TensorIndex n r) ℂ) :
    compressAlong g B = symmetrizeAmplify B u := by
  let P := symmetrize (Fin (n + 2)) (Fin (r + u))
  let σ : Equiv.Perm (Fin (r + u)) := finSumFinEquiv.symm.trans g
  have he (a : TensorIndex n (r + u)) :
      (mergeWordEquiv g).symm a = splitTensorIndex n r u (a ∘ σ) := by
    apply Prod.ext
    · funext i
      change a (g (.inl i)) = a (g (finSumFinEquiv.symm (finSumFinEquiv (.inl i))))
      rw [Equiv.symm_apply_apply]
    · funext i
      change a (g (.inr i)) = a (g (finSumFinEquiv.symm (finSumFinEquiv (.inr i))))
      rw [Equiv.symm_apply_apply]
  have ht : extendAlong g B = permTensor σ * amplify B u * permTensor σ⁻¹ := by
    ext a b
    rw [permTensor_mul_right_apply, permTensor_mul_apply]
    change (B ⊗ₖ (1 : Matrix (TensorIndex n u) (TensorIndex n u) ℂ))
      ((mergeWordEquiv g).symm a) ((mergeWordEquiv g).symm b) = _
    rw [he, he]
    rfl
  have hp : permTensor σ⁻¹ * P = P := by
    ext a b
    rw [permTensor_mul_apply]
    exact symmetrize_rows _ _ _
  rw [compressAlong, ht, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    symmetrize_mul_permTensor, Matrix.mul_assoc, hp]
  rfl

private lemma gramTerm_reduction {n m k : ℕ} (v : TensorIndex n m → ℂ) (hv : SymmetricVector v)
    (σ : Equiv.Perm (Fin m ⊕ Fin k)) :
    ∃ (r t u : ℕ) (f : Fin r ⊕ Fin t ≃ Fin m) (g : Fin r ⊕ Fin u ≃ Fin k),
      gramTerm v σ = compressAlong g (reducedMatrix f v) ∧
        gramTerm (tensorPower (m := m) (axis n)) σ = compressAlong g (coherentMatrix (m := r) (axis n)) := by
  obtain ⟨r, t, u, f, g, τa, τb, rfl⟩ := exists_crossSwap σ
  refine ⟨r, t, u, f, g, ?_, ?_⟩
  · rw [gramTerm_block_invariant v hv, gramTerm_crossSwap]
  · rw [gramTerm_block_invariant _ (tensorPower_permute (axis n)), gramTerm_crossSwap, reducedMatrix_axis]


/-! The variational characterization of the sum of positive shifted eigenvalues. -/

private def spectralHinge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) : ℝ :=
  ∑ i, max (hA.eigenvalues i - t) 0

private def matrixEffect {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℂ) : Prop :=
  Q.PosSemidef ∧ (1 - Q).PosSemidef

private def traceScore {ι : Type*} [Fintype ι] (A Q : Matrix ι ι ℂ) : ℝ :=
  (A * Q).trace.re

private lemma traceScore_sum {ι J : Type*} [Fintype ι] [Fintype J] (w : J → ℝ)
    (A : J → Matrix ι ι ℂ) (Q : Matrix ι ι ℂ) :
    traceScore (∑ j, (w j : ℂ) • A j) Q = ∑ j, w j * traceScore (A j) Q := by
  simp only [traceScore, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private lemma traceScore_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (w : ι → ℝ) (Q : Matrix ι ι ℂ) :
    traceScore (∑ i, (w i : ℂ) • projector (fun j => hA.eigenvectorUnitary j i)) Q =
      ∑ i, w i * (pairing (fun j => hA.eigenvectorUnitary j i)
        (Q *ᵥ fun j => hA.eigenvectorUnitary j i)).re := by
  rw [traceScore_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [traceScore, trace_mul_comm, trace_mul_projector]

private lemma effect_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {Q : Matrix ι ι ℂ} (hQ : matrixEffect Q) :
    let w := fun i => (pairing (fun j => hA.eigenvectorUnitary j i)
      (Q *ᵥ fun j => hA.eigenvectorUnitary j i)).re
    (∀ i, w i ∈ Icc (0 : ℝ) 1) ∧ (∑ i, w i) = Q.trace.re := by
  dsimp only
  constructor
  · intro i
    let v : ι → ℂ := fun j => hA.eigenvectorUnitary j i
    have hu : pairing v v = 1 := by rw [pairing_self, unit_eigenvector hA i, Complex.ofReal_one]
    have hn := (Complex.nonneg_iff.mp (hQ.2.dotProduct_mulVec_nonneg v)).1
    change 0 ≤ (pairing v ((1 - Q) *ᵥ v)).re at hn
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hn
    have hsub : pairing v (v - Q *ᵥ v) = pairing v v - pairing v (Q *ᵥ v) := dotProduct_sub _ _ _
    rw [hsub, hu, Complex.sub_re, Complex.one_re] at hn
    exact ⟨(Complex.nonneg_iff.mp (hQ.1.dotProduct_mulVec_nonneg v)).1, sub_nonneg.mp hn⟩
  · have h := traceScore_basis hA (fun _ => 1) Q
    simp only [Complex.ofReal_one, one_smul, eigenvector_projectors_sum, traceScore, one_mul] at h
    exact h.symm

private lemma eigenvector_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i j : ι) :
    pairing (fun a => hA.eigenvectorUnitary a i) (fun a => hA.eigenvectorUnitary a j) =
      if i = j then 1 else 0 := by
  let V := hA.eigenvectorUnitary
  have hn := Matrix.mem_unitaryGroup_iff'.mp V.2
  have h := congrArg (fun M : Matrix ι ι ℂ => M i j) hn
  simpa only [pairing, Matrix.mul_apply, dotProduct, Pi.star_apply, Matrix.star_apply, Matrix.one_apply, V] using h

private def basisSelector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (S : Finset ι) : Matrix ι ι ℂ :=
  ∑ i ∈ S, projector (fun a => hA.eigenvectorUnitary a i)

private lemma basisSelector_effect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (S : Finset ι) : matrixEffect (basisSelector hA S) := by
  have hp (s : Finset ι) : (basisSelector hA s).PosSemidef := by
    unfold basisSelector
    exact Matrix.posSemidef_sum _ fun i _ => posSemidef_vecMulVec_self_star _
  refine ⟨hp S, ?_⟩
  have h := Finset.sum_sdiff (f := fun i => projector (fun a => hA.eigenvectorUnitary a i))
    (Finset.subset_univ S)
  rw [eigenvector_projectors_sum hA] at h
  change basisSelector hA (Finset.univ \ S) + basisSelector hA S = 1 at h
  rw [← eq_sub_iff_add_eq.mpr h]
  exact hp _

private lemma basisSelector_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (S : Finset ι) (i : ι) :
    (pairing (fun a => hA.eigenvectorUnitary a i)
      (basisSelector hA S *ᵥ fun a => hA.eigenvectorUnitary a i)).re = if i ∈ S then 1 else 0 := by
  let v (i : ι) : ι → ℂ := fun a => hA.eigenvectorUnitary a i
  have hp (j : ι) : pairing (v i) (projector (v j) *ᵥ v i) = if i = j then 1 else 0 := by
    rw [projector_mulVec, pairing, dotProduct_smul]
    change pairing (v j) (v i) * pairing (v i) (v j) = _
    rw [eigenvector_pairing, eigenvector_pairing]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  change (pairing (v i) (basisSelector hA S *ᵥ v i)).re = _
  rw [basisSelector, Matrix.sum_mulVec]
  have h : pairing (v i) (∑ j ∈ S, projector (v j) *ᵥ v i) =
      ∑ j ∈ S, pairing (v i) (projector (v j) *ᵥ v i) := dotProduct_sum _ _ _
  rw [h]
  simp only [hp, apply_ite Complex.re, Complex.one_re, Complex.zero_re,
    Finset.sum_ite_eq]
  
private lemma traceScore_sub_le_hinge_of_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℝ)
    {Q : Matrix ι ι ℂ} (hQ : matrixEffect Q) (t : ℝ) :
    traceScore (∑ i, (x i : ℂ) • projector (fun j => hA.eigenvectorUnitary j i)) Q -
      t * Q.trace.re ≤ ∑ i, max (x i - t) 0 := by
  obtain ⟨hI, hsum⟩ := effect_weights hA hQ
  rw [traceScore_basis, ← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  let w := (pairing (fun j => hA.eigenvectorUnitary j i)
    (Q *ᵥ fun j => hA.eigenvectorUnitary j i)).re
  change x i * w - t * w ≤ _
  rw [← sub_mul]
  have hw : w ∈ Icc (0 : ℝ) 1 := hI i
  rcases le_or_gt (x i - t) 0 with hn | hp
  · exact (mul_nonpos_of_nonpos_of_nonneg hn hw.1).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_right hp.le hw.2).trans (le_max_left _ _)

private lemma traceScore_sub_le_hinge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q : Matrix ι ι ℂ} (hA : A.IsHermitian) (hQ : matrixEffect Q) (t : ℝ) :
    traceScore A Q - t * Q.trace.re ≤ spectralHinge hA t := by
  conv_lhs => arg 1; arg 1; rw [spectral_sum_projectors hA]
  exact traceScore_sub_le_hinge_of_basis hA _ hQ t

private lemma traceScore_basisSelector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℝ) (S : Finset ι) :
    traceScore (∑ i, (x i : ℂ) • projector (fun j => hA.eigenvectorUnitary j i))
      (basisSelector hA S) = ∑ i ∈ S, x i := by
  classical
  rw [traceScore_basis]
  simp only [basisSelector_weights, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  congr 1
  ext i
  simp

private lemma basisSelector_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (S : Finset ι) :
    (basisSelector hA S).trace.re = S.card := by
  have h := traceScore_basisSelector hA (fun _ => 1) S
  simpa only [Complex.ofReal_one, one_smul, eigenvector_projectors_sum, traceScore,
    Matrix.one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] using h

private lemma spectralHinge_realized {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    ∃ (Q : Matrix ι ι ℂ) (s : ℕ), matrixEffect Q ∧ s ≤ Fintype.card ι ∧
      Q.trace.re = s ∧ spectralHinge hA t = traceScore A Q - t * s := by
  classical
  let S := Finset.univ.filter fun i => t < hA.eigenvalues i
  let Q := basisSelector hA S
  refine ⟨Q, S.card, basisSelector_effect hA S, Finset.card_le_univ _, basisSelector_trace hA S, ?_⟩
  have hs : traceScore A Q = ∑ i ∈ S, hA.eigenvalues i := by
    conv_lhs => arg 1; rw [spectral_sum_projectors hA]
    exact traceScore_basisSelector hA _ _
  rw [hs, ← show (∑ _ ∈ S, t) = t * S.card by simp [mul_comm], ← Finset.sum_sub_distrib]
  unfold spectralHinge S
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : t < hA.eigenvalues i
  · simp [hi, max_eq_left (sub_nonneg.mpr hi.le)]
  · simp [hi, max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]

private lemma spectralHinge_of_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (x : ι → ℝ)
    (hx : B = ∑ i, (x i : ℂ) • projector (fun j => hA.eigenvectorUnitary j i)) (t : ℝ) :
    spectralHinge hB t = ∑ i, max (x i - t) 0 := by
  classical
  apply le_antisymm
  · obtain ⟨Q,s,hQ,_,htr,he⟩ := spectralHinge_realized hB t
    rw [he, ← htr, hx]
    exact traceScore_sub_le_hinge_of_basis hA x hQ t
  · let S := Finset.univ.filter fun i => t < x i
    let Q := basisSelector hA S
    have h := traceScore_sub_le_hinge hB (basisSelector_effect hA S) t
    have he : traceScore B Q = ∑ i ∈ S, x i := by
      rw [hx]
      exact traceScore_basisSelector hA x S
    change traceScore B Q - t * Q.trace.re ≤ _ at h
    rw [he, basisSelector_trace, ← show (∑ _ ∈ S, t) = t * S.card by simp [mul_comm],
      ← Finset.sum_sub_distrib] at h
    refine le_trans (le_of_eq ?_) h
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : t < x i
    · simp [hi, max_eq_left (sub_nonneg.mpr hi.le)]
    · simp [hi, max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]


/-! Coherent compressions are ordered by the number of occurrences of the first basis vector. -/

private def orbitAverage {n k : ℕ} (d : TensorIndex n k → ℝ) (a : TensorIndex n k) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin k), d (a ∘ π)

private lemma orbitAverage_permute {n k : ℕ} (d : TensorIndex n k → ℝ) (a : TensorIndex n k)
    (σ : Equiv.Perm (Fin k)) : orbitAverage d (a ∘ σ) = orbitAverage d a := by
  unfold orbitAverage
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun π : Equiv.Perm (Fin k) => d (a ∘ π))

private lemma symmetrized_diagonal {n k : ℕ} (d : TensorIndex n k → ℝ) :
    let P := symmetrize (Fin (n + 2)) (Fin k)
    P * diagonal (fun a => (d a : ℂ)) * P =
      diagonal (fun a => (orbitAverage d a : ℂ)) * P := by
  let P := symmetrize (Fin (n + 2)) (Fin k)
  ext a b
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.diagonal_mul]
  have h := symmetrize_mulVec (ι := Fin (n + 2)) (κ := Fin k) (fun x => (d x : ℂ) * P x b) a
  change (∑ j, P a j * ((d j : ℂ) * P j b)) = _ at h
  change (∑ j, P a j * ((d j : ℂ) * P j b)) = (orbitAverage d a : ℂ) * P a b
  rw [h]
  have hh (π : Equiv.Perm (Fin k)) : P (a ∘ π) b = P a b := symmetrize_rows _ _ _
  simp only [hh, ← Finset.sum_mul, orbitAverage, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_sum, Complex.ofReal_natCast, mul_assoc]

private def prefixIndicator {n r u k : ℕ} (g : Fin r ⊕ Fin u ≃ Fin k) (a : TensorIndex n k) : ℝ :=
  zeroWordIndicator ((mergeWordEquiv g).symm a).1

private lemma extendAlong_axis_diagonal {n r u k : ℕ} (g : Fin r ⊕ Fin u ≃ Fin k) :
    extendAlong g (coherentMatrix (m := r) (axis n)) =
      diagonal (fun a => (prefixIndicator g a : ℂ)) := by
  classical
  let e := (mergeWordEquiv g (ι := Fin (n + 2))).symm
  ext a b
  change (tensorPower (axis n) (e a).1 * star (tensorPower (axis n) (e b).1)) *
    (1 : Matrix (TensorIndex n u) (TensorIndex n u) ℂ) (e a).2 (e b).2 = _
  rw [tensor_axis, tensor_axis, Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
  by_cases hab : a = b
  · subst b
    change _ = (diagonal fun a => (zeroWordIndicator (e a).1 : ℂ)) a a
    rw [Matrix.diagonal_apply_eq]
    simp only [if_true, mul_one]
    unfold zeroWordIndicator
    split <;> simp
  · rw [Matrix.diagonal_apply_ne _ hab]
    by_cases h₂ : (e a).2 = (e b).2
    · have h₁ : (e a).1 ≠ (e b).1 := fun h =>
        hab (e.injective (Prod.ext h h₂))
      by_cases ha : (e a).1 = fun _ => 0
      · have hb : (e b).1 ≠ fun _ => 0 := fun h => h₁ (ha.trans h.symm)
        simp [zeroWordIndicator, hb]
      · simp [zeroWordIndicator, ha]
    · simp [h₂]

private lemma compressAlong_axis_diagonal {n r u k : ℕ} (g : Fin r ⊕ Fin u ≃ Fin k) :
    compressAlong g (coherentMatrix (m := r) (axis n)) =
      diagonal (fun a => (orbitAverage (prefixIndicator g) a : ℂ)) * symmetrize (Fin (n + 2)) (Fin k) := by
  rw [compressAlong, extendAlong_axis_diagonal]
  exact symmetrized_diagonal _

private lemma orbitAverage_prefix_mono {n r u k : ℕ} (g : Fin r ⊕ Fin u ≃ Fin k)
    {a b : TensorIndex n k} (h : wordCounts a 0 ≤ wordCounts b 0) :
    orbitAverage (prefixIndicator g) a ≤ orbitAverage (prefixIndicator g) b := by
  classical
  rw [wordCounts_apply, wordCounts_apply] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : {j : Fin k // a j = 0} => i.val)
    (fun i : {j : Fin k // a j = 0} => (e i).val)
    Subtype.val_injective (Subtype.val_injective.comp e.injective)
  have hz (i : Fin k) (hi : a i = 0) : b (σ i) = 0 := by
    rw [hσ ⟨i, hi⟩]
    exact (e ⟨i, hi⟩).2
  rw [← orbitAverage_permute (prefixIndicator g) b σ]
  unfold orbitAverage
  apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => ?_) (by positivity)
  unfold prefixIndicator zeroWordIndicator
  split_ifs with ha hb hb
  · rfl
  · exfalso
    apply hb
    funext j
    have hh := congrFun ha j
    change a (π (g (.inl j))) = 0 at hh
    exact hz _ hh
  · norm_num
  · rfl

private lemma wordCounts_permute {n k : ℕ} (a : TensorIndex n k) (π : Equiv.Perm (Fin k)) :
    wordCounts (a ∘ π) = wordCounts a :=
  Equiv.sum_comp π (fun j => Finsupp.single (a j) 1)

private lemma symmetrize_diagonal_comm {n k : ℕ} (d : TensorIndex n k → ℂ)
    (hd : ∀ a (σ : Equiv.Perm (Fin k)), d (a ∘ σ) = d a) :
    let P := symmetrize (Fin (n + 2)) (Fin k)
    P * diagonal d = diagonal d * P := by
  classical
  let P := symmetrize (Fin (n + 2)) (Fin k)
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change P a b * d b = d a * P a b
  by_cases h : d a = d b
  · rw [h, mul_comm]
  · have hP : P a b = 0 := by
      have hh (π : Equiv.Perm (Fin k)) : a ∘ π ≠ b := by
        intro he
        exact h ((hd a π).symm.trans (congrArg d he))
      simp [P, symmetrize, Matrix.sum_apply, permTensor, hh]
    simp [hP]

private lemma matrix_eq_sum_of_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (B : Matrix ι ι ℂ) (w : ι → ℝ)
    (h : ∀ i, B *ᵥ (fun j => hA.eigenvectorUnitary j i) =
      (w i : ℂ) • (fun j => hA.eigenvectorUnitary j i)) :
    B = ∑ i, (w i : ℂ) • projector (fun j => hA.eigenvectorUnitary j i) := by
  let V := hA.eigenvectorUnitary
  have hV : V.val * V.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
  have he : B * V.val = V.val * diagonal (fun i => (w i : ℂ)) := by
    ext a b
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrFun (h b) a
  calc
    B = (B * V.val) * V.valᴴ := by rw [Matrix.mul_assoc, hV, mul_one]
    _ = _ := by
      rw [he]
      ext a b
      simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, projector,
        vecMulVec_apply, Matrix.conjTranspose_apply, Pi.star_apply, ← mul_assoc, smul_eq_mul]
      simp only [← Matrix.mul_apply, Matrix.mul_diagonal]
      apply Finset.sum_congr rfl
      intro i _
      ring

private lemma coherent_compressions_aligned (n k : ℕ) :
    ∃ (C : Matrix (TensorIndex n k) (TensorIndex n k) ℂ) (hC : C.IsHermitian),
      ∀ (r u : ℕ) (g : Fin r ⊕ Fin u ≃ Fin k), ∃ x : TensorIndex n k → ℝ,
        (∀ i, 0 ≤ x i) ∧ (∀ i j, hC.eigenvalues i ≤ hC.eigenvalues j → x i ≤ x j) ∧
        compressAlong g (coherentMatrix (m := r) (axis n)) =
          ∑ i, (x i : ℂ) • projector (fun j => hC.eigenvectorUnitary j i) := by
  classical
  let I := TensorIndex n k
  let d (a : I) : ℝ := (wordCounts a 0 : ℝ) + 1
  let D : Matrix I I ℂ := diagonal (fun a => (d a : ℂ))
  let P := symmetrize (Fin (n + 2)) (Fin k)
  let C := D * P
  have hDP : P * D = D * P :=
    symmetrize_diagonal_comm _ (by intro a π; simp only [d, wordCounts_permute])
  have hPP : P * P = P := symmetrize_idempotent
  have hP : P.IsHermitian := symmetrize_hermitian _ _
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun a =>
    Complex.nonneg_iff.mpr ⟨by dsimp [d]; positivity, by simp⟩
  have hpC : C.PosSemidef := by
    have h := hD.conjTranspose_mul_mul_same P
    rw [hP.eq, hDP, Matrix.mul_assoc, hPP] at h
    exact h
  let hC := hpC.isHermitian
  refine ⟨C, hC, ?_⟩
  intro r u g
  let b := orbitAverage (prefixIndicator (n := n) g)
  let v (i : I) : I → ℂ := fun a => hC.eigenvectorUnitary a i
  have hlambda (i : I) : C *ᵥ v i = (hC.eigenvalues i : ℂ) • v i := hC.mulVec_eigenvectorBasis i
  have hv (i : I) : ∃ a : I, v i a ≠ 0 := by
    by_contra! h
    have hn := unit_eigenvector hC i
    change ∑ a, ‖v i a‖ ^ 2 = 1 at hn
    simp [h] at hn
  let a (i : I) := Classical.choose (hv i)
  have ha (i : I) : v i (a i) ≠ 0 := Classical.choose_spec (hv i)
  have hd0 (j : I) : (d j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [d]; positivity)
  have hPC : P * C = C := by
    change P * (D * P) = D * P
    rw [← Matrix.mul_assoc, hDP, Matrix.mul_assoc, hPP]
  have hfix (i : I) (hi : hC.eigenvalues i ≠ 0) : P *ᵥ v i = v i := by
    have h := congrArg (P *ᵥ ·) (hlambda i)
    rw [mulVec_mulVec, hPC, hlambda, Matrix.mulVec_smul] at h
    funext j
    exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hi) (congrFun h j)).symm
  have hzero (i : I) (hi : hC.eigenvalues i = 0) : P *ᵥ v i = 0 := by
    have h := hlambda i
    rw [hi, Complex.ofReal_zero, zero_smul] at h
    change (D * P) *ᵥ v i = 0 at h
    rw [← mulVec_mulVec] at h
    funext j
    have hj : (d j : ℂ) * (P *ᵥ v i) j = 0 := by simpa [D, Matrix.mulVec_diagonal] using congrFun h j
    exact (mul_eq_zero.mp hj).resolve_left (hd0 j)
  have he (i j : I) (hi : hC.eigenvalues i ≠ 0) (hj : v i j ≠ 0) :
      d j = hC.eigenvalues i := by
    have h := hlambda i
    change (D * P) *ᵥ v i = _ at h
    rw [← mulVec_mulVec, hfix i hi] at h
    have hh : (d j : ℂ) * v i j = (hC.eigenvalues i : ℂ) * v i j := by
      simpa [D, Matrix.mulVec_diagonal] using congrFun h j
    exact Complex.ofReal_injective (mul_right_cancel₀ hj hh)
  have hb (j : I) : 0 ≤ b j := by
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (zeroWordIndicator_mem _).1)
  have hmono (i j : I) (h : d i ≤ d j) : b i ≤ b j := by
    apply orbitAverage_prefix_mono g
    apply_mod_cast (add_le_add_iff_right (1 : ℝ)).mp h
  let x (i : I) := if hC.eigenvalues i = 0 then 0 else b (a i)
  refine ⟨x, fun i => by dsimp [x]; split <;> simp_all, ?_, ?_⟩
  · intro i j hij
    by_cases hi : hC.eigenvalues i = 0
    · simp only [x, if_pos hi]
      split <;> simp_all
    · have hj : hC.eigenvalues j ≠ 0 := (lt_of_lt_of_le
        (lt_of_le_of_ne (hpC.eigenvalues_nonneg i) (Ne.symm hi)) hij).ne'
      rw [show x i = b (a i) by simp [x, hi], show x j = b (a j) by simp [x, hj]]
      exact hmono _ _ (by rw [he i _ hi (ha i), he j _ hj (ha j)]; exact hij)
  · apply matrix_eq_sum_of_eigenbasis hC
    intro i
    rw [compressAlong_axis_diagonal]
    change (diagonal (fun a => (b a : ℂ)) * P) *ᵥ v i = (x i : ℂ) • v i
    rw [← mulVec_mulVec]
    by_cases hi : hC.eigenvalues i = 0
    · simp [x, hi, hzero i hi]
    · rw [hfix i hi]
      funext j
      change ((diagonal fun a => (b a : ℂ)) *ᵥ v i) j = (x i : ℂ) * v i j
      rw [Matrix.mulVec_diagonal]
      by_cases hj : v i j = 0
      · simp [hj]
      · have e : d j = d (a i) := (he i j hi hj).trans (he i _ hi (ha i)).symm
        have h := le_antisymm (hmono _ _ e.le) (hmono _ _ e.ge)
        simp [x, hi, h]

private def spectralOrderEquiv (ι : Type*) [Fintype ι] : Fin (Fintype.card ι) ≃ ι :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

private def spectralPrefix {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℕ) : Finset ι :=
  Finset.univ.filter fun i => ((spectralOrderEquiv ι).symm i).val < s

private lemma spectralPrefix_card {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (hs : s ≤ Fintype.card ι) : (spectralPrefix (ι := ι) s).card = s := by
  let e := spectralOrderEquiv ι
  have he : spectralPrefix (ι := ι) s =
      (Finset.univ.filter (fun i : Fin (Fintype.card ι) => i.val < s)).map e.toEmbedding := by
    ext i
    simp [spectralPrefix, e, Finset.mem_map_equiv]
  rw [he, Finset.card_map, Fin.card_filter_val_lt, min_eq_right hs]

private lemma exists_spectral_cut {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (hs : s ≤ Fintype.card ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hanti : Antitone (x ∘ spectralOrderEquiv ι)) :
    ∃ c ≥ 0, (∑ i ∈ spectralPrefix (ι := ι) s, x i) = (∑ i, max (x i - c) 0) + c * s := by
  let S := spectralPrefix (ι := ι) s
  let e := spectralOrderEquiv ι
  let c := if ht : s < Fintype.card ι then x (e ⟨s, ht⟩) else 0
  have hc : 0 ≤ c := by dsimp [c]; split <;> simp [hx]
  refine ⟨c, hc, ?_⟩
  have hcᵢ (i : ι) (hi : i ∈ S) : c ≤ x i := by
    by_cases ht : s < Fintype.card ι
    · have hval : (e.symm i).val < s := by simpa [S, spectralPrefix, e] using hi
      have h := hanti (show e.symm i ≤ (⟨s, ht⟩ : Fin (Fintype.card ι)) from hval.le)
      change x (e ⟨s, ht⟩) ≤ x (e (e.symm i)) at h
      simpa only [e.apply_symm_apply, c, dif_pos ht] using h
    · simp [c, ht, hx]
  have hci (i : ι) (hi : i ∉ S) : x i ≤ c := by
    have hval : s ≤ (e.symm i).val := by simpa [S, spectralPrefix, e] using hi
    have ht : s < Fintype.card ι := hval.trans_lt (e.symm i).isLt
    have h := hanti (show (⟨s, ht⟩ : Fin (Fintype.card ι)) ≤ e.symm i from hval)
    change x (e (e.symm i)) ≤ x (e ⟨s, ht⟩) at h
    simpa only [e.apply_symm_apply, c, dif_pos ht] using h
  have h : ∑ i, max (x i - c) 0 = ∑ i ∈ S, (x i - c) := by
    rw [← Finset.filter_mem_eq_of_subset (Finset.subset_univ S), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp [hi, max_eq_left (sub_nonneg.mpr (hcᵢ i hi))]
    · simp [hi, max_eq_right (sub_nonpos.mpr (hci i hi))]
  rw [h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, spectralPrefix_card hs]
  ring

private lemma traceScore_le_of_aligned {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C A B Q : Matrix ι ι ℂ} (hC : C.IsHermitian) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hQ : matrixEffect Q) {s : ℕ} (hs : s ≤ Fintype.card ι) (htr : Q.trace.re = s)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hxmono : ∀ i j, hC.eigenvalues i ≤ hC.eigenvalues j → x i ≤ x j)
    (he : B = ∑ i, (x i : ℂ) • projector (fun j => hC.eigenvectorUnitary j i))
    (hdom : ∀ t ≥ 0, spectralHinge hA t ≤ spectralHinge hB t) :
    traceScore A Q ≤ traceScore B (basisSelector hC (spectralPrefix s)) := by
  have hanti : Antitone (x ∘ spectralOrderEquiv ι) := by
    intro i j hij
    apply hxmono
    have h (i : Fin (Fintype.card ι)) :
        hC.eigenvalues (spectralOrderEquiv ι i) = hC.eigenvalues₀ i := by
      simp only [Matrix.IsHermitian.eigenvalues, spectralOrderEquiv, Equiv.symm_apply_apply]
    rw [h, h]
    exact hC.eigenvalues₀_antitone hij
  obtain ⟨c, hc, hcut⟩ := exists_spectral_cut hs x hx hanti
  have hright : traceScore B (basisSelector hC (spectralPrefix s)) = spectralHinge hB c + c * s := by
    rw [spectralHinge_of_basis hC hB x he, ← hcut, he, traceScore_basisSelector]
  rw [hright]
  have h := (traceScore_sub_le_hinge hA hQ c).trans (hdom c hc)
  rw [htr] at h
  linarith

private lemma symmetrizeAmplify_smul_sum {n m : ℕ} {J : Type*} [Fintype J]
    (w : J → ℝ) (A : J → Matrix (TensorIndex n m) (TensorIndex n m) ℂ) (k : ℕ) :
    symmetrizeAmplify (∑ j, (w j : ℂ) • A j) k =
      ∑ j, (w j : ℂ) • symmetrizeAmplify (A j) k := by
  have h : amplify (∑ j, (w j : ℂ) • A j) k = ∑ j, (w j : ℂ) • amplify (A j) k := by
    ext a b
    simp only [amplify, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  simp only [symmetrizeAmplify, h, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

private lemma compressAlong_psd {n r u k : ℕ} (g : Fin r ⊕ Fin u ≃ Fin k)
    {B : Matrix (TensorIndex n r) (TensorIndex n r) ℂ} (hB : B.PosSemidef) :
    (compressAlong g B).PosSemidef := by
  have h := ((hB.kronecker Matrix.PosSemidef.one).submatrix
    (mergeWordEquiv g (ι := Fin (n + 2))).symm).conjTranspose_mul_mul_same
      (symmetrize (Fin (n + 2)) (Fin k))
  rw [(symmetrize_hermitian (Fin (n + 2)) (Fin k)).eq] at h
  exact h

private lemma zero_degree_of_trace_one {n : ℕ}
    (A : Matrix (TensorIndex n 0) (TensorIndex n 0) ℂ) (h : A.trace = 1) :
    A = coherentMatrix (axis n) := by
  ext i j
  have hj : j = i := Subsingleton.elim _ _
  subst j
  have he : (Finset.univ : Finset (TensorIndex n 0)) = {i} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim _ _
  rw [Matrix.trace, he, Finset.sum_singleton, Matrix.diag_apply] at h
  simpa [tensorPower, coherentMatrix] using h

private lemma spectralHinge_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) (t : ℝ) :
    spectralHinge hA t = spectralHinge hB t := by
  subst B
  rfl

private def HingeComparisonAt (n k : ℕ) : Prop :=
  ∀ (m : ℕ) (ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ) (hρ : ρ.PosSemidef),
    ρ.trace = 1 → SupportedOnSymmetricTensors ρ →
    ∀ t ≥ 0, spectralHinge (symmetrizeAmplify_psd hρ k).isHermitian t ≤
      spectralHinge (symmetrizeAmplify_psd (axis_psd n m) k).isHermitian t

/-- The induction on the number of added factors uses the reduced density matrices
    of Lieb and Solovej, arXiv:1506.07633, Theorem 4.1. -/
private lemma finite_hinge_comparison (n k : ℕ) : HingeComparisonAt n k := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have pure (m : ℕ) (v : TensorIndex n m → ℂ) (hunit : ∑ a, ‖v a‖ ^ 2 = 1) (hv : SymmetricVector v) :
        ∀ t ≥ 0, spectralHinge (symmetrizeAmplify_psd (posSemidef_vecMulVec_self_star v) k).isHermitian t ≤
          spectralHinge (symmetrizeAmplify_psd (axis_psd n m) k).isHermitian t := by
      intro t ht
      let S := Equiv.Perm (Fin m ⊕ Fin k)
      let w : TensorIndex n m → ℂ := tensorPower (axis n)
      let M (z : TensorIndex n m → ℂ) :=
        symmetrize (Fin (n + 2)) (Fin (m + k)) * insertTensorVector z k
      let G (z : TensorIndex n m → ℂ) := (M z)ᴴ * M z
      have hG (z : TensorIndex n m → ℂ) : (G z).IsHermitian :=
        (posSemidef_conjTranspose_mul_self (M z)).isHermitian
      have H (z : TensorIndex n m → ℂ) :
          spectralHinge (symmetrizeAmplify_psd (posSemidef_vecMulVec_self_star z) k).isHermitian t =
          spectralHinge (hG z) t := by
        exact amplified_eigenvalue_sum_pure_gram z k (fun x => max (x - t) 0) (by simp [ht])
      rw [H v, show spectralHinge (symmetrizeAmplify_psd (axis_psd n m) k).isHermitian t =
        spectralHinge (hG w) t from H w]
      obtain ⟨Q, s, hQ, hs, hQtr, hscore⟩ := spectralHinge_realized (hG v) t
      obtain ⟨C, hC, hC'⟩ := coherent_compressions_aligned n k
      let Q' := basisSelector hC (spectralPrefix s)
      have hQ'tr : Q'.trace.re = s := (basisSelector_trace _ _).trans (by rw [spectralPrefix_card hs])
      have hterm (σ : S) : traceScore (gramTerm v σ) Q ≤ traceScore (gramTerm w σ) Q' := by
        obtain ⟨r, l, u, f, g, ha, hb⟩ := gramTerm_reduction v hv σ
        change gramTerm w σ = compressAlong g (coherentMatrix (m := r) (axis n)) at hb
        rw [ha, hb]
        let B := reducedMatrix f v
        have hB := reducedMatrix_psd f v
        have hBtr := reducedMatrix_trace f v hunit
        have hBs := reducedMatrix_supported f v hv
        obtain ⟨x, hx, hxm, hxe⟩ := hC' r u g
        apply traceScore_le_of_aligned hC (compressAlong_psd g hB).isHermitian
          (compressAlong_psd g (axis_psd n r)).isHermitian hQ hs hQtr x hx hxm hxe
        intro c hc
        by_cases h0 : r = 0
        · subst r
          exact le_of_eq (spectralHinge_congr _ _ (congrArg (compressAlong g)
            (zero_degree_of_trace_one B hBtr)) c)
        · have hk : r + u = k := by simpa using Fintype.card_congr g
          have hu : u < k := by omega
          obtain rfl := hk.symm
          have H' := ih u hu r B hB hBtr hBs c hc
          simpa only [compressAlong_eq] using H'
      have hsum : traceScore (G v) Q ≤ traceScore (G w) Q' := by
        let c : ℝ := (Fintype.card S : ℝ)⁻¹
        have hc : (c : ℂ) = (Fintype.card S : ℂ)⁻¹ := by
          simp only [c, Complex.ofReal_inv, Complex.ofReal_natCast]
        have he (z : TensorIndex n m → ℂ) :
            G z = ∑ σ : S, (c : ℂ) • gramTerm z σ := by
          rw [show G z = (Fintype.card S : ℂ)⁻¹ • ∑ σ : S, gramTerm z σ from gram_eq_average z k]
          rw [← hc, Finset.smul_sum]
        rw [he v, he w, traceScore_sum (fun _ : S => c) _ Q,
          traceScore_sum (fun _ : S => c) _ Q']
        exact Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hterm σ) (by positivity)
      rw [hscore]
      have h := traceScore_sub_le_hinge (hG w) (basisSelector_effect hC (spectralPrefix s)) t
      change traceScore (G w) Q' - t * Q'.trace.re ≤ _ at h
      rw [hQ'tr] at h
      linarith
    intro m ρ hρ htr hs t ht
    let h := hρ.isHermitian
    let w := h.eigenvalues
    let v (i : TensorIndex n m) : TensorIndex n m → ℂ := fun j => h.eigenvectorUnitary j i
    let A (i : TensorIndex n m) := projector (v i)
    have hw (i : TensorIndex n m) : 0 ≤ w i := hρ.eigenvalues_nonneg i
    have hwt : ∑ i, w i = 1 := by
      have hh := congrArg Complex.re (h.trace_eq_sum_eigenvalues.symm.trans htr)
      simpa [w, Complex.re_sum] using hh
    have hsum : symmetrizeAmplify ρ k = ∑ i, (w i : ℂ) • symmetrizeAmplify (A i) k := by
      have hh : ρ = ∑ i, (w i : ℂ) • A i := spectral_sum_projectors h
      rw [hh, symmetrizeAmplify_smul_sum]
    obtain ⟨Q, s, hQ, _, hQtr, hscore⟩ := spectralHinge_realized (symmetrizeAmplify_psd hρ k).isHermitian t
    let q := spectralHinge (symmetrizeAmplify_psd (axis_psd n m) k).isHermitian t
    have hb (i : TensorIndex n m) :
        w i * traceScore (symmetrizeAmplify (A i) k) Q ≤ w i * (q + t * s) := by
      by_cases hi : w i = 0
      · simp [hi]
      · apply mul_le_mul_of_nonneg_left _ (hw i)
        have h₁ := traceScore_sub_le_hinge
          (symmetrizeAmplify_psd (posSemidef_vecMulVec_self_star (v i)) k).isHermitian hQ t
        have h₂ := pure m (v i) (unit_eigenvector h i) (eigenvector_symmetric h hs i hi) t ht
        have hh := h₁.trans h₂
        rw [hQtr] at hh
        exact (sub_le_iff_le_add).mp hh
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
    rw [← traceScore_sum, ← hsum, ← Finset.sum_mul, hwt, one_mul] at h
    rw [hscore]
    exact (sub_le_iff_le_add).mpr h


/-! Finite convex comparison from the sums of positive shifted eigenvalues. -/

private lemma finite_supporting_slope {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Icc 0 1) Φ)
    (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : c ∈ S) :
    ∃ d : ℝ, ∀ x ∈ S, Φ c + d * (x - c) ≤ Φ x := by
  classical
  let L := (S.filter fun x => x < c).image fun x => slope Φ x c
  let R := (S.filter fun x => c < x).image fun x => slope Φ c x
  have hL (x : ℝ) (hx : x ∈ S) (hxc : x < c) : slope Φ x c ∈ L :=
    Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxc⟩, rfl⟩
  have hR (x : ℝ) (hx : x ∈ S) (hcx : c < x) : slope Φ c x ∈ R :=
    Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hcx⟩, rfl⟩
  have hsep (l : ℝ) (hl : l ∈ L) (r : ℝ) (hr : r ∈ R) : l ≤ r := by
    rcases Finset.mem_image.mp hl with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hr with ⟨b, hb, rfl⟩
    rw [slope_def_field, slope_def_field]
    exact hΦ.slope_mono_adjacent (hS _ (Finset.mem_filter.mp ha).1)
      (hS _ (Finset.mem_filter.mp hb).1) (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  obtain ⟨d, hl, hr⟩ : ∃ d : ℝ, (∀ l ∈ L, l ≤ d) ∧ (∀ r ∈ R, d ≤ r) := by
    by_cases h : L.Nonempty
    · exact ⟨L.max' h, fun l h' => Finset.le_max' _ _ h', fun r h' => hsep _ (Finset.max'_mem _ _) _ h'⟩
    by_cases h' : R.Nonempty
    · exact ⟨R.min' h', fun l hl => (h ⟨l, hl⟩).elim, fun r hr => Finset.min'_le _ _ hr⟩
    · exact ⟨0, fun l hl => (h ⟨l, hl⟩).elim, fun r hr => (h' ⟨r, hr⟩).elim⟩
  refine ⟨d, fun x hx => ?_⟩
  rcases lt_trichotomy x c with hxc | rfl | hcx
  · have h := hl _ (hL x hx hxc)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxc)] at h
    linarith
  · simp
  · have h := hr _ (hR x hx hcx)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hcx)] at h
    linarith

private lemma sum_spectralPrefix {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (hs : s ≤ Fintype.card ι) (x : ι → ℝ) :
    (∑ i ∈ spectralPrefix (ι := ι) s, x i) =
      ∑ i : Fin s, x (spectralOrderEquiv ι (Fin.castLE hs i)) := by
  let e := spectralOrderEquiv ι
  let f := (Fin.castLEEmb hs).trans e.toEmbedding
  have hS : spectralPrefix (ι := ι) s = Finset.univ.map f := by
    ext i
    constructor
    · intro hi
      have hh : (e.symm i).val < s := (Finset.mem_filter.mp hi).2
      refine Finset.mem_map.mpr ⟨⟨(e.symm i).val, hh⟩, Finset.mem_univ _, ?_⟩
      change e (Fin.castLE hs ⟨(e.symm i).val, hh⟩) = i
      rw [show Fin.castLE hs ⟨(e.symm i).val, hh⟩ = e.symm i from Fin.ext rfl, e.apply_symm_apply]
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, e]⟩
  rw [hS, Finset.sum_map]
  rfl

private lemma sum_prefix_le_hinge {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (hs : s ≤ Fintype.card ι) (x : ι → ℝ) (c : ℝ) :
    (∑ i ∈ spectralPrefix (ι := ι) s, x i) ≤ (∑ i, max (x i - c) 0) + c * s := by
  have h (i : ι) : x i ≤ max (x i - c) 0 + c := by linarith [le_max_left (x i - c) 0]
  calc
    _ ≤ ∑ i ∈ spectralPrefix (ι := ι) s, (max (x i - c) 0 + c) := Finset.sum_le_sum fun i _ => h i
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, spectralPrefix_card hs, mul_comm (s : ℝ)]
      apply add_le_add_left
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (spectralPrefix (ι := ι) s))
        (fun i _ _ => le_max_right (x i - c) 0)

private lemma convex_sum_of_hinges {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → ℝ) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1)
    (hxanti : Antitone (x ∘ spectralOrderEquiv ι))
    (hyanti : Antitone (y ∘ spectralOrderEquiv ι))
    (heq : ∑ i, x i = ∑ i, y i)
    (hhinges : ∀ t ≥ 0, (∑ i, max (x i - t) 0) ≤ ∑ i, max (y i - t) 0)
    {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Icc 0 1) Φ) :
    (∑ i, Φ (x i)) ≤ ∑ i, Φ (y i) := by
  classical
  let S := (Finset.univ.image x) ∪ (Finset.univ.image y)
  have hS (z : ℝ) (hz : z ∈ S) : z ∈ Icc (0 : ℝ) 1 := by
    rcases Finset.mem_union.mp hz with h | h <;> obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    · exact hx i
    · exact hy i
  have hxS (i : ι) : x i ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ _))
  have hyS (i : ι) : y i ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ _))
  let g (z : ℝ) := if hz : z ∈ S then Classical.choose (finite_supporting_slope hΦ S hS hz) else 0
  have hg (z : ℝ) (hz : z ∈ S) (v : ℝ) (hv : v ∈ S) : Φ z + g z * (v - z) ≤ Φ v := by
    simp only [g, dif_pos hz]
    exact Classical.choose_spec (finite_supporting_slope hΦ S hS hz) v hv
  have hgm {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) : g a ≤ g b := by
    rcases hab.eq_or_lt with rfl | hlt
    · rfl
    by_contra! h
    have := mul_pos (sub_pos.mpr h) (sub_pos.mpr hlt)
    nlinarith only [this, hg a ha b hb, hg b hb a ha]
  let d := Fintype.card ι
  let e := spectralOrderEquiv ι
  let G (j : ℕ) := if hj : j < d then g (x (e ⟨j,hj⟩)) else 0
  let D (j : ℕ) := if hj : j < d then y (e ⟨j,hj⟩) - x (e ⟨j,hj⟩) else 0
  have hprefix (s : ℕ) (hs : s ≤ d) : 0 ≤ ∑ j ∈ Finset.range s, D j := by
    obtain ⟨c, hc, hcut⟩ := exists_spectral_cut hs y (fun i => (hy i).1) hyanti
    have h := (sum_prefix_le_hinge hs x c).trans (add_le_add_left (hhinges c hc) (c * s))
    rw [← hcut] at h
    have he (f : ι → ℝ) :
        (∑ i ∈ spectralPrefix (ι := ι) s, f i) = ∑ i : Fin s, f (e (Fin.castLE hs i)) :=
      sum_spectralPrefix hs f
    rw [he x, he y] at h
    rw [← Fin.sum_univ_eq_sum_range]
    have hp (i : Fin s) : D i.val = y (e (Fin.castLE hs i)) - x (e (Fin.castLE hs i)) := by
      exact dif_pos (i.isLt.trans_le hs)
    simp only [hp, Finset.sum_sub_distrib, sub_nonneg]
    exact h
  have hD : ∑ j ∈ Finset.range d, D j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [D, Fin.isLt, dif_pos, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp e y, Equiv.sum_comp e x, heq, sub_self]
  have habel : 0 ≤ ∑ j ∈ Finset.range d, G j * D j := by
    change 0 ≤ ∑ j ∈ Finset.range d, G j • D j
    rw [Finset.sum_range_by_parts, hD, smul_zero, zero_sub, neg_nonneg]
    refine Finset.sum_nonpos fun j hj => ?_
    have hj' : j + 1 < d := by have := Finset.mem_range.mp hj; omega
    have hj'' : j < d := by omega
    have hmon : G (j + 1) ≤ G j := by
      simp only [G, dif_pos hj', dif_pos hj'']
      exact hgm (hxS _) (hxS _) (hxanti (show (⟨j,hj''⟩ : Fin d) ≤ ⟨j+1,hj'⟩ from Nat.le_succ _))
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmon) (hprefix _ hj'.le)
  have hfin : 0 ≤ ∑ i, g (x i) * (y i - x i) := by
    rw [← Fin.sum_univ_eq_sum_range] at habel
    simp only [G, D, Fin.isLt, dif_pos] at habel
    rwa [Equiv.sum_comp e (fun i => g (x i) * (y i - x i))] at habel
  have hh := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hg (x i) (hxS i) (y i) (hyS i)
  rw [Finset.sum_add_distrib] at hh
  linarith

private lemma eigenvalues_antitone_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    Antitone (hA.eigenvalues ∘ spectralOrderEquiv ι) := by
  intro i j hij
  simpa only [Function.comp_apply, Matrix.IsHermitian.eigenvalues, spectralOrderEquiv,
    Equiv.symm_apply_apply] using hA.eigenvalues₀_antitone hij

-- The finite comparison concerns the spectra of the two symmetrically compressed matrices.
def FiniteComparison : Prop :=
  ∀ (n m : ℕ) (μ : Measure (SU n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ) (hρ : ρ.PosSemidef),
    1 ≤ m → ρ.trace = 1 → SupportedOnSymmetricTensors ρ →
    ∀ (Φ : ℝ → ℝ), ConvexOn ℝ (Icc 0 1) Φ → Φ 0 = 0 →
    ∀ k, amplifiedEigenvalueSum hρ k Φ ≤ amplifiedEigenvalueSum (axis_psd n m) k Φ

-- Only the coherent spectrum enters the limit.
def CoherentSpectralLimit : Prop :=
  ∀ (n m : ℕ) (μ : Measure (SU n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant],
    1 ≤ m → ∀ (Φ : ℝ → ℝ), ConvexOn ℝ (Icc 0 1) Φ → Φ 0 = 0 →
    Filter.Tendsto
      (fun k : ℕ =>
        (∫ U : SU n, reference (m + k * m) U ∂μ) * amplifiedEigenvalueSum (axis_psd n m) (k * m) Φ)
      Filter.atTop (nhds (∫ U : SU n, Φ (reference m U) ∂μ))

theorem coherent_spectral_limit : CoherentSpectralLimit := by
  intro n m μ hμ hInv hm Φ hΦ hΦ0
  have hm' : 0 < m := hm
  let A := coherentMatrix (m := m) (axis n)
  have ht : A.trace = 1 := by
    apply projector_trace_of_unit
    have h : pairing (tensorPower (m := m) (axis n)) (tensorPower (axis n)) = 1 := by
      rw [tensor_pairing, pairing_self, axis_unit, Complex.ofReal_one, one_pow]
    rw [pairing_self] at h
    exact Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (blockExpectation_tendsto hm' μ Φ hΦ) ?_ ?_
  · intro k
    have hc : (∫ U : SU n, Φ (husimi A U) ∂μ) = ∫ U : SU n, Φ (reference m U) ∂μ :=
      coherent_integral_rotation μ Φ (axis n) (axis_unit n)
    dsimp only
    rw [← hc]
    exact convex_integral_le_amplified_sum μ (axis_psd n m) ht hΦ hΦ0 (k * m) (by omega)
  · intro k
    exact coherent_trace_le_word_average (Nat.lt_of_lt_of_le hm' (Nat.le_add_right _ _)) μ
      blockMean blockMean_mem (symmetrizeAmplify_psd (axis_psd n m) (k * m)).isHermitian
      (coherent_compress_blockMean n m k) Φ hΦ hΦ0

theorem finite_comparison : FiniteComparison := by
  intro n m μ hμ hInv ρ hρ hm ht hs Φ hΦ hΦ0 k
  let A := symmetrizeAmplify ρ k
  let B₀ := coherentMatrix (m := m) (axis n)
  let B := symmetrizeAmplify B₀ k
  let hA := symmetrizeAmplify_psd hρ k
  let hB := symmetrizeAmplify_psd (axis_psd n m) k
  have hb₀ : B₀.trace = 1 := by
    apply projector_trace_of_unit
    have h : pairing (tensorPower (m := m) (axis n)) (tensorPower (axis n)) = 1 := by
      rw [tensor_pairing, pairing_self, axis_unit, Complex.ofReal_one, one_pow]
    rw [pairing_self] at h
    exact Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
  have hc : 0 < (∫ U : SU n, reference (m + k) U ∂μ) := by
    let := compact_su n
    let := probability_haar μ
    have hc := reference_continuous n (m + k)
    rw [integral_pos_iff_support_of_nonneg (fun U => (reference_unit U).1)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hO : IsOpen {U : SU n | 0 < reference (m + k) U} := isOpen_lt continuous_const hc
    exact (hO.measure_pos μ ⟨1, by simp [reference]⟩).trans_le (measure_mono fun U h => ne_of_gt h)
  have htAB : A.trace.re = B.trace.re := by
    have he : (∫ U : SU n, husimi A U ∂μ) = ∫ U : SU n, husimi B U ∂μ := by
      simp only [A, B, symmetrizeAmplify_husimi]
      rw [integral_husimi_eq_reference_mean hm μ ρ ht hs,
        integral_husimi_eq_reference_mean hm μ B₀ hb₀ (coherent_supported (axis n))]
    rwa [integral_husimi_eq_reference_mul_trace (by omega) μ A (symmetrizeAmplify_supported ρ k),
      integral_husimi_eq_reference_mul_trace (by omega) μ B (symmetrizeAmplify_supported B₀ k),
      mul_right_inj' hc.ne'] at he
  have hsum : ∑ i, hA.isHermitian.eigenvalues i = ∑ i, hB.isHermitian.eigenvalues i := by
    have ha := congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
    have hb := congrArg Complex.re hB.isHermitian.trace_eq_sum_eigenvalues
    simp only [Complex.re_sum] at ha hb
    exact ha.symm.trans (htAB.trans hb)
  exact convex_sum_of_hinges _ _
    (eigenvalues_mem_unit hA (symmetrizeAmplify_compl_psd (psd_complement_of_trace_one hρ ht) k))
    (eigenvalues_mem_unit hB (symmetrizeAmplify_compl_psd (psd_complement_of_trace_one (axis_psd n m) hb₀) k))
    (eigenvalues_antitone_equiv hA.isHermitian) (eigenvalues_antitone_equiv hB.isHermitian) hsum
    (finite_hinge_comparison n k m ρ hρ ht hs) hΦ

private lemma reference_bound_from_spectra (hcmp : FiniteComparison) (hl : CoherentSpectralLimit)
    {n m : ℕ} (hm : 1 ≤ m)
    (μ : Measure (SU n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ} (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) (hs : SupportedOnSymmetricTensors ρ)
    (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ (Icc 0 1) Φ) :
    (∫ U : SU n, Φ (husimi ρ U) ∂μ) ≤ ∫ U : SU n, Φ (reference m U) ∂μ := by
  let Ψ : ℝ → ℝ := Φ + fun _ => -Φ 0
  have hΨ : ConvexOn ℝ (Icc 0 1) Ψ := hΦ.add (convexOn_const (-Φ 0) hΦ.1)
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  have h : (∫ U : SU n, Ψ (husimi ρ U) ∂μ) ≤ ∫ U : SU n, Ψ (reference m U) ∂μ := by
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds (hl n m μ hm Ψ hΨ hΨ0) ?_
    intro k
    have hc : 0 ≤ ∫ U : SU n, reference (m + k * m) U ∂μ :=
      integral_nonneg fun U => (reference_unit U).1
    refine (convex_integral_le_amplified_sum μ hρ ht hΨ hΨ0 (k * m) (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_left (hcmp n m μ ρ hρ hm ht hs Ψ hΨ hΨ0 (k * m)) hc
  simp only [Ψ, Pi.add_apply, ← sub_eq_add_neg] at h
  have hf := conv_integrable (continuous_husimi ρ).measurable
    (Filter.Eventually.of_forall (husimi_mem_interval hρ ht)) hΦ (μ := μ)
  have hg := conv_integrable (reference_continuous n m).measurable
    (Filter.Eventually.of_forall reference_unit) hΦ (μ := μ)
  rwa [integral_sub hf (integrable_const _), integral_sub hg (integrable_const _),
    sub_le_sub_iff_right] at h

theorem equality_of_coherent {n m : ℕ} (μ : Measure (SU n))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {Φ : ℝ → ℝ}
    (hΦ : ConvexOn ℝ (Icc 0 1) Φ) (z : Fin (n + 2) → ℂ) (hz : ∑ i, ‖z i‖ ^ 2 = 1) :
    (∫ U : SU n, Φ (husimi (coherentMatrix (m := m) z) U) ∂μ) =
      ∫ s in (0 : ℝ)..1, Φ ((1 - s ^ (1 / ((n : ℝ) + 1))) ^ m) :=
  (coherent_integral_rotation μ Φ z hz).trans (reference_integral μ Φ hΦ)

theorem equality_degree_one {n : ℕ} (μ : Measure (SU n))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {Φ : ℝ → ℝ}
    (hΦ : StrictConvexOn ℝ (Icc 0 1) Φ)
    {ρ : Matrix (TensorIndex n 1) (TensorIndex n 1) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ((∫ U : SU n, Φ (husimi ρ U) ∂μ) =
      ∫ s in (0 : ℝ)..1, Φ ((1 - s ^ (1 / ((n : ℝ) + 1))) ^ (1 : ℕ))) ↔
      ∃ z : Fin (n + 2) → ℂ, (∑ i, ‖z i‖ ^ 2) = 1 ∧ ρ = coherentMatrix z := by
  constructor
  · intro heq
    refine coherent_of_reference_equality μ hρ ht ?_ hΦ (heq.trans ?_)
    · exact fun Ψ hΨ => reference_bound_degree_one μ Ψ hΨ hρ ht
    · exact (reference_integral μ Φ hΦ.convexOn).symm
  · rintro ⟨z, hz, rfl⟩
    exact equality_of_coherent μ hΦ.convexOn z hz

theorem equality_of_spectral_estimates (hcmp : FiniteComparison) (hl : CoherentSpectralLimit) :
    type_of% @OMA.S_arxiv_2412_10940.main := by
  intro n m hm μ hμ hInv Φ hΦ ρ hρ ht hsym
  have hbase := reference_integral (m := m) μ Φ hΦ.convexOn
  change ((∫ U : SU n, Φ (husimi ρ U) ∂μ) = ∫ s in (0 : ℝ)..1, Φ ((scalarModel n s) ^ m)) ↔ _
  rw [← hbase]
  constructor
  · exact coherent_of_reference_equality μ hρ ht
      (reference_bound_from_spectra hcmp hl hm μ hρ ht hsym) hΦ
  · rintro ⟨z, hz, rfl⟩
    exact coherent_integral_rotation μ Φ z hz

end OMA.Wehrl

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_10940.main := by
  apply OMA.Wehrl.equality_of_spectral_estimates
  · exact OMA.Wehrl.finite_comparison
  · exact OMA.Wehrl.coherent_spectral_limit
