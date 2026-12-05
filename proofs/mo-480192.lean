import OMAStatements.S_mo_480192

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder

namespace OMA.P_mo_480192

open OMA.S_mo_480192

private lemma part1a (p n : ℕ) (hnp : n < p) (G : Matrix (Fin p) (Fin n) ℝ) :
    ¬ IsUnit (G * Gᵀ) ∧ (G * Gᵀ).det = 0 := by
  have hnu : ¬ IsUnit (G * Gᵀ) := by
    intro hu
    have hinj : Function.Injective (Matrix.mulVecLin (G * Gᵀ)) :=
      Matrix.mulVec_injective_of_isUnit hu
    have hinjT : Function.Injective (Matrix.mulVecLin Gᵀ) := by
      intro x y hxy
      apply hinj
      change (G * Gᵀ) *ᵥ x = (G * Gᵀ) *ᵥ y
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact congrArg (G *ᵥ ·) hxy
    have hle := LinearMap.finrank_le_finrank_of_injective hinjT
    simp only [Module.finrank_pi, Fintype.card_fin] at hle
    omega
  refine ⟨hnu, ?_⟩
  by_contra hdet
  exact hnu ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))

private lemma pi_gaussianReal_absolutelyContinuous (p : ℕ) :
    Measure.pi (fun _ : Fin p => gaussianReal 0 1) ≪ (volume : Measure (Fin p → ℝ)) := by
  induction p with
  | zero =>
    have hfun : (fun _ : Fin 0 => gaussianReal 0 1) = (fun _ : Fin 0 => (volume : Measure ℝ)) :=
      funext fun i => i.elim0
    change Measure.pi (fun _ : Fin 0 => gaussianReal 0 1) ≪
      Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))
    rw [hfun]
  | succ p ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0
    have he1 : MeasurePreserving e
        (Measure.pi fun _ : Fin (p + 1) => gaussianReal 0 1)
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin p => gaussianReal 0 1)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) => gaussianReal 0 1) 0
    have he2 : MeasurePreserving e
        (volume : Measure (Fin (p + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin p → ℝ))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) => (volume : Measure ℝ)) 0
    have hprod :
        (gaussianReal 0 1).prod (Measure.pi fun _ : Fin p => gaussianReal 0 1) ≪
        (volume : Measure ℝ).prod (volume : Measure (Fin p → ℝ)) :=
      (gaussianReal_absolutelyContinuous 0 one_ne_zero).prod ih
    rw [← he1.symm.map_eq, ← he2.symm.map_eq]
    exact hprod.map e.symm.measurable

private lemma multivariateGaussian_submodule_eq_zero {p : ℕ}
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosDef)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin p))) (hW : W ≠ ⊤) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) V (W : Set _) = 0 := by
  have hsqrt : CFC.sqrt V * CFC.sqrt V = V := CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg
  have hdet : (CFC.sqrt V).det ≠ 0 := by
    intro h0
    have hVd : V.det = 0 := by
      rw [← hsqrt, Matrix.det_mul, h0, mul_zero]
    exact hV.det_pos.ne' hVd
  let A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V)
  let L : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    A.comp (EuclideanSpace.equiv (Fin p) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hsurj : Function.Surjective L := by
    intro y
    refine ⟨(CFC.sqrt V)⁻¹ *ᵥ y.ofLp, ?_⟩
    have hmul : CFC.sqrt V * (CFC.sqrt V)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (CFC.sqrt V) (isUnit_iff_ne_zero.mpr hdet)
    have hA : A (toLp 2 ((CFC.sqrt V)⁻¹ *ᵥ y.ofLp)) =
        toLp 2 ((CFC.sqrt V) *ᵥ ((CFC.sqrt V)⁻¹ *ᵥ y.ofLp)) := by
      rfl
    change A (toLp 2 ((CFC.sqrt V)⁻¹ *ᵥ y.ofLp)) = y
    rw [hA, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hmap : multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) V =
      (Measure.pi fun _ : Fin p => gaussianReal 0 1).map L := by
    unfold multivariateGaussian
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext x i
    simp [L, A]
  have hW' : W.comap L.toLinearMap ≠ ⊤ := by
    intro htop
    apply hW
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := hsurj y
    have hx : x ∈ W.comap L.toLinearMap := by rw [htop]; trivial
    exact hx
  have hWmeas : MeasurableSet (W : Set (EuclideanSpace ℝ (Fin p))) :=
    (Submodule.closed_of_finiteDimensional W).measurableSet
  rw [hmap, Measure.map_apply L.continuous.measurable hWmeas]
  have hpre : L ⁻¹' (W : Set (EuclideanSpace ℝ (Fin p))) =
      ((W.comap L.toLinearMap : Submodule ℝ (Fin p → ℝ)) : Set (Fin p → ℝ)) := rfl
  rw [hpre]
  exact pi_gaussianReal_absolutelyContinuous p (Measure.addHaar_submodule volume _ hW')

private lemma colMatrix_mulVec {p k : ℕ} (g : Fin k → EuclideanSpace ℝ (Fin p))
    (c : Fin k → ℝ) (i : Fin p) :
    (colMatrix g *ᵥ c) i = (∑ j : Fin k, c j • g j) i := by
  simp [colMatrix, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply]

private lemma linearIndependent_iff_gram_posDef {p k : ℕ}
    (g : Fin k → EuclideanSpace ℝ (Fin p)) :
    LinearIndependent ℝ g ↔ ((colMatrix g)ᵀ * colMatrix g).PosDef := by
  set G := colMatrix g
  have hHerm : (Gᵀ * G).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self G
  have hquad : ∀ c : Fin k → ℝ, c ⬝ᵥ (Gᵀ * G) *ᵥ c = (G *ᵥ c) ⬝ᵥ (G *ᵥ c) := by
    intro c
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hzero : ∀ c : Fin k → ℝ, (G *ᵥ c) ⬝ᵥ (G *ᵥ c) = 0 ↔ G *ᵥ c = 0 := by
    intro c
    constructor
    · intro h
      ext i
      have hsum : ∑ j : Fin p, (G *ᵥ c) j * (G *ᵥ c) j = 0 := h
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_self_nonneg ((G *ᵥ c) j))).mp hsum i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hterm
    · intro h
      simp [h]
  have hnonneg : ∀ c : Fin k → ℝ, 0 ≤ (G *ᵥ c) ⬝ᵥ (G *ᵥ c) :=
    fun c => Finset.sum_nonneg fun i _ => mul_self_nonneg ((G *ᵥ c) i)
  rw [Fintype.linearIndependent_iff, Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro hli
    refine ⟨hHerm, fun c hc => ?_⟩
    simp only [star_trivial, hquad]
    refine lt_of_le_of_ne (hnonneg c) ?_
    intro h0
    have hGc : G *ᵥ c = 0 := (hzero c).mp h0.symm
    have hsum : ∑ j : Fin k, c j • g j = 0 := by
      ext i
      have := congrFun hGc i
      rw [colMatrix_mulVec] at this
      simpa using this
    exact hc (funext (hli c hsum))
  · rintro ⟨_, hpos⟩ c hc
    by_contra hne
    have hcne : c ≠ 0 := by
      intro h0
      apply hne
      intro i
      exact congrFun h0 i
    have hlt := hpos hcne
    simp only [star_trivial, hquad] at hlt
    have hGc : G *ᵥ c = 0 := by
      ext i
      rw [colMatrix_mulVec, hc]
      simp
    rw [hGc, dotProduct_zero] at hlt
    exact lt_irrefl 0 hlt

private lemma linearIndependent_iff_gram_det_ne_zero {p k : ℕ}
    (g : Fin k → EuclideanSpace ℝ (Fin p)) :
    LinearIndependent ℝ g ↔ ((colMatrix g)ᵀ * colMatrix g).det ≠ 0 := by
  rw [linearIndependent_iff_gram_posDef]
  constructor
  · intro h
    exact h.det_pos.ne'
  · intro hdet
    have hu : IsUnit ((colMatrix g)ᵀ * colMatrix g) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    rw [← linearIndependent_iff_gram_posDef, Fintype.linearIndependent_iff]
    intro c hc
    have hGc : colMatrix g *ᵥ c = 0 := by
      ext i
      rw [colMatrix_mulVec, hc]
      simp
    have hM : ((colMatrix g)ᵀ * colMatrix g) *ᵥ c = 0 := by
      rw [← Matrix.mulVec_mulVec, hGc, Matrix.mulVec_zero]
    have hc0 : c = 0 := Matrix.mulVec_injective_of_isUnit hu (by simpa using hM)
    intro i
    exact congrFun hc0 i

private lemma measurableSet_linearIndependent (p k : ℕ) :
    MeasurableSet {g : Fin k → EuclideanSpace ℝ (Fin p) | LinearIndependent ℝ g} := by
  have hset : {g : Fin k → EuclideanSpace ℝ (Fin p) | LinearIndependent ℝ g} =
      (fun g => ((colMatrix g)ᵀ * colMatrix g).det) ⁻¹' ({0}ᶜ) := by
    ext g
    simp [linearIndependent_iff_gram_det_ne_zero]
  rw [hset]
  have hcont_gram : Continuous (fun g : Fin k → EuclideanSpace ℝ (Fin p) =>
      (colMatrix g)ᵀ * colMatrix g) := by
    refine continuous_matrix fun i j => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, colMatrix, Matrix.of_apply]
    fun_prop
  have hcont_det : Continuous (fun g : Fin k → EuclideanSpace ℝ (Fin p) =>
      ((colMatrix g)ᵀ * colMatrix g).det) :=
    Continuous.matrix_det hcont_gram
  exact (isOpen_compl_singleton.preimage hcont_det).measurableSet

private lemma ae_linearIndependent_pi {p : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure ν]
    (hν : ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin p)), W ≠ ⊤ → ν (W : Set _) = 0) :
    ∀ k : ℕ, k ≤ p →
      ∀ᵐ g ∂(Measure.pi fun _ : Fin k => ν), LinearIndependent ℝ g := by
  intro k
  induction k with
  | zero =>
    intro _
    exact Filter.Eventually.of_forall fun g => linearIndependent_empty_type
  | succ k ih =>
    intro hkp
    have ihk := ih (Nat.le_of_succ_le hkp)
    let E := EuclideanSpace ℝ (Fin p)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => E) 0
    have he : MeasurePreserving e
        (Measure.pi fun _ : Fin (k + 1) => ν)
        (ν.prod (Measure.pi fun _ : Fin k => ν)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0
    have hmeas_symm : MeasurableSet
        {z : E × (Fin k → E) | LinearIndependent ℝ (e.symm z)} :=
      (measurableSet_linearIndependent p (k + 1)).preimage e.symm.measurable
    have hprod : ∀ᵐ z ∂(ν.prod (Measure.pi fun _ : Fin k => ν)),
        LinearIndependent ℝ (e.symm z) := by
      have hmeas_swap : MeasurableSet
          {z : (Fin k → E) × E | LinearIndependent ℝ (e.symm (z.2, z.1))} :=
        hmeas_symm.preimage measurable_swap
      have hswap : ∀ᵐ z ∂((Measure.pi fun _ : Fin k => ν).prod ν),
          LinearIndependent ℝ (e.symm (z.2, z.1)) := by
        rw [Measure.ae_prod_iff_ae_ae hmeas_swap]
        filter_upwards [ihk] with g' hg'
        let W : Submodule ℝ E := Submodule.span ℝ (Set.range g')
        have hW : W ≠ ⊤ := by
          intro htop
          have hcard : Module.finrank ℝ W = k := by
            rw [finrank_span_eq_card hg', Fintype.card_fin]
          have htop_dim : Module.finrank ℝ W = p := by
            rw [htop, finrank_top, finrank_euclideanSpace_fin]
          omega
        have hzero : ν (W : Set E) = 0 := hν W hW
        have hae : ∀ᵐ x ∂ν, x ∉ (W : Set E) := by
          rw [ae_iff]
          simpa using hzero
        filter_upwards [hae] with x hx
        have hcons : e.symm (x, g') = Fin.cons x g' := by
          ext i
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [hcons]
        exact linearIndependent_finCons.mpr ⟨hg', hx⟩
      rw [← Measure.prod_swap, ae_map_iff measurable_swap.aemeasurable hmeas_symm]
      exact hswap
    rw [← he.symm.map_eq, ae_map_iff e.symm.measurable.aemeasurable
      (measurableSet_linearIndependent p (k + 1))]
    exact hprod

private lemma measurePreserving_castLE {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {p n : ℕ} (hpn : p ≤ n) :
    MeasurePreserving
      (fun (g : Fin n → E) (j : Fin p) => g (Fin.castLE hpn j))
      (Measure.pi fun _ : Fin n => ν)
      (Measure.pi fun _ : Fin p => ν) := by
  induction n with
  | zero =>
    have hp0 : p = 0 := Nat.eq_zero_of_le_zero hpn
    subst hp0
    convert MeasurePreserving.id (Measure.pi fun _ : Fin 0 => ν)
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hpn with rfl | hlt
    · convert MeasurePreserving.id (Measure.pi fun _ : Fin (m + 1) => ν) using 1
      ext g j
      rfl
    · have hpm : p ≤ m := Nat.lt_succ_iff.mp hlt
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E) (Fin.last m)
      have he : MeasurePreserving e
          (Measure.pi fun _ : Fin (m + 1) => ν)
          (ν.prod (Measure.pi fun _ : Fin m => ν)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) (Fin.last m)
      have hsnd : MeasurePreserving Prod.snd
          (ν.prod (Measure.pi fun _ : Fin m => ν))
          (Measure.pi fun _ : Fin m => ν) :=
        measurePreserving_snd
      have hcomp := (ih hpm).comp (hsnd.comp he)
      convert hcomp using 1
      ext g j
      simp [e, Fin.init]

private lemma isMoorePenrose_unique {p q : ℕ}
    {A : Matrix (Fin p) (Fin q) ℝ} {X Y : Matrix (Fin q) (Fin p) ℝ}
    (hX : IsMoorePenrose A X) (hY : IsMoorePenrose A Y) : X = Y := by
  rcases hX with ⟨hX1, hX2, hX3, hX4⟩
  rcases hY with ⟨hY1, hY2, hY3, hY4⟩
  have hAX : A * X = A * Y := by
    calc A * X
        = (A * Y * A) * X := by rw [hY1]
      _ = (A * Y) * (A * X) := by simp only [Matrix.mul_assoc]
      _ = (A * Y)ᵀ * (A * X)ᵀ := by rw [hY3, hX3]
      _ = (A * X * (A * Y))ᵀ := by rw [← Matrix.transpose_mul]
      _ = (A * X * A * Y)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (A * Y)ᵀ := by rw [hX1]
      _ = A * Y := hY3
  have hXA : X * A = Y * A := by
    calc X * A
        = X * (A * Y * A) := by rw [hY1]
      _ = (X * A) * (Y * A) := by simp only [Matrix.mul_assoc]
      _ = (X * A)ᵀ * (Y * A)ᵀ := by rw [hX4, hY4]
      _ = (Y * A * (X * A))ᵀ := by rw [← Matrix.transpose_mul]
      _ = (Y * (A * X * A))ᵀ := by simp only [Matrix.mul_assoc]
      _ = (Y * A)ᵀ := by rw [hX1]
      _ = Y * A := hY4
  calc X = X * A * X := hX2.symm
    _ = (Y * A) * X := by rw [hXA]
    _ = Y * (A * X) := by simp only [Matrix.mul_assoc]
    _ = Y * (A * Y) := by rw [hAX]
    _ = Y * A * Y := by simp only [Matrix.mul_assoc]
    _ = Y := hY2

private lemma part1b (p n : ℕ) (hpn : p ≤ n) (V : Matrix (Fin p) (Fin p) ℝ) (hV : V.PosDef) :
    ∀ᵐ g ∂(Measure.pi fun _ : Fin n =>
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) V),
      (colMatrix g * (colMatrix g)ᵀ).PosDef ∧
      IsUnit (colMatrix g * (colMatrix g)ᵀ) := by
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) V
  let proj : (Fin n → EuclideanSpace ℝ (Fin p)) → (Fin p → EuclideanSpace ℝ (Fin p)) :=
    fun g j => g (Fin.castLE hpn j)
  have hmp : MeasurePreserving proj
      (Measure.pi fun _ : Fin n => ν) (Measure.pi fun _ : Fin p => ν) :=
    measurePreserving_castLE ν hpn
  have hli_p : ∀ᵐ g0 ∂(Measure.pi fun _ : Fin p => ν), LinearIndependent ℝ g0 :=
    ae_linearIndependent_pi ν (fun W hW => multivariateGaussian_submodule_eq_zero hV W hW) p le_rfl
  have hli : ∀ᵐ g ∂(Measure.pi fun _ : Fin n => ν), LinearIndependent ℝ (proj g) :=
    hmp.quasiMeasurePreserving.ae hli_p
  filter_upwards [hli] with g hg
  set G := colMatrix g
  set G0 := colMatrix (proj g)
  have hG0_gram : (G0ᵀ * G0).PosDef := (linearIndependent_iff_gram_posDef (proj g)).mp hg
  have hG0_det : G0.det ≠ 0 := by
    intro h0
    have hd : (G0ᵀ * G0).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    exact hG0_gram.det_pos.ne' hd
  have hG0T_unit : IsUnit G0ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hG0_det
  have hHerm : (G * Gᵀ).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self G
  have hPos : (G * Gᵀ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun x hx => ?_⟩
    simp only [star_trivial]
    have hquad : x ⬝ᵥ (G * Gᵀ) *ᵥ x = (Gᵀ *ᵥ x) ⬝ᵥ (Gᵀ *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      congr 1
      ext j
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hquad]
    have hG0x : G0ᵀ *ᵥ x ≠ 0 := by
      intro h0
      exact hx (Matrix.mulVec_injective_of_isUnit hG0T_unit (by simpa using h0))
    have hex : ∃ j : Fin p, (G0ᵀ *ᵥ x) j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hG0x (funext hall)
    obtain ⟨j0, hj0⟩ := hex
    have hcoord : (Gᵀ *ᵥ x) (Fin.castLE hpn j0) = (G0ᵀ *ᵥ x) j0 := by
      simp [G, G0, proj, colMatrix, Matrix.mulVec, dotProduct]
    have hpos_j0 : 0 < (Gᵀ *ᵥ x) (Fin.castLE hpn j0) * (Gᵀ *ᵥ x) (Fin.castLE hpn j0) := by
      rw [hcoord]
      exact mul_self_pos.mpr hj0
    exact lt_of_lt_of_le hpos_j0 (Finset.single_le_sum
      (f := fun j : Fin n => (Gᵀ *ᵥ x) j * (Gᵀ *ᵥ x) j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ (Fin.castLE hpn j0)))
  exact ⟨hPos, hPos.isUnit⟩

private lemma part2 (p n : ℕ) (hnp : n < p) (V : Matrix (Fin p) (Fin p) ℝ) (hV : V.PosDef) :
    ∀ᵐ g ∂(Measure.pi fun _ : Fin n =>
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) V),
      let G := colMatrix g
      let S := G * Gᵀ
      let H := (Gᵀ * G)⁻¹
      let S_pinv := G * H * H * Gᵀ
      (Gᵀ * G).PosDef ∧
      IsUnit (Gᵀ * G) ∧
      S_pinv.PosSemidef ∧
      S * S_pinv = G * H * Gᵀ ∧
      S_pinv * S = G * H * Gᵀ ∧
      ∀ X : Matrix (Fin p) (Fin p) ℝ, IsMoorePenrose S X ↔ X = S_pinv := by
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) V
  have hli : ∀ᵐ g ∂(Measure.pi fun _ : Fin n => ν), LinearIndependent ℝ g :=
    ae_linearIndependent_pi ν
      (fun W hW => multivariateGaussian_submodule_eq_zero hV W hW) n (Nat.le_of_lt hnp)
  filter_upwards [hli] with g hg
  set G := colMatrix g
  set M := Gᵀ * G
  set S := G * Gᵀ
  set H := M⁻¹
  set S_pinv := G * H * H * Gᵀ
  have hPos : M.PosDef := (linearIndependent_iff_gram_posDef g).mp hg
  have hUnit : IsUnit M := hPos.isUnit
  have hdetU : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hUnit
  have hMH : M * H = 1 := Matrix.mul_nonsing_inv M hdetU
  have hHM : H * M = 1 := Matrix.nonsing_inv_mul M hdetU
  have hMT : Mᵀ = M := by
    simp [M, Matrix.transpose_mul]
  have hHT : Hᵀ = H := by
    rw [show H = M⁻¹ from rfl, Matrix.transpose_nonsing_inv, hMT]
  have hSSp : S * S_pinv = G * H * Gᵀ := by
    calc S * S_pinv
        = G * (M * H) * H * Gᵀ := by simp only [S, S_pinv, M, Matrix.mul_assoc]
      _ = G * H * Gᵀ := by rw [hMH, Matrix.mul_one]
  have hSpS : S_pinv * S = G * H * Gᵀ := by
    calc S_pinv * S
        = G * H * (H * M) * Gᵀ := by simp only [S, S_pinv, M, Matrix.mul_assoc]
      _ = G * H * Gᵀ := by rw [hHM, Matrix.mul_one]
  have hPsd : S_pinv.PosSemidef := by
    have heq : S_pinv = (G * H) * (G * H)ᴴ := by
      simp [S_pinv, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hHT,
        Matrix.mul_assoc]
    rw [heq]
    exact Matrix.posSemidef_self_mul_conjTranspose (G * H)
  have hMP : IsMoorePenrose S S_pinv := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc S * S_pinv * S
          = (G * H * Gᵀ) * (G * Gᵀ) := by rw [hSSp]
        _ = G * (H * M) * Gᵀ := by simp only [M, Matrix.mul_assoc]
        _ = S := by rw [hHM, Matrix.mul_one]
    · calc S_pinv * S * S_pinv
          = (G * H * Gᵀ) * (G * H * H * Gᵀ) := by rw [hSpS]
        _ = G * (H * M) * H * H * Gᵀ := by simp only [M, Matrix.mul_assoc]
        _ = S_pinv := by rw [hHM, Matrix.mul_one]
    · rw [hSSp, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hHT,
        Matrix.mul_assoc]
    · rw [hSpS, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hHT,
        Matrix.mul_assoc]
  refine ⟨hPos, hUnit, hPsd, hSSp, hSpS, fun X => ?_⟩
  exact ⟨fun hX => isMoorePenrose_unique hX hMP, fun hX => hX ▸ hMP⟩

end OMA.P_mo_480192

theorem OMA.solution : type_of% @OMA.S_mo_480192.main :=
  ⟨OMA.P_mo_480192.part1a, OMA.P_mo_480192.part1b, OMA.P_mo_480192.part2⟩
