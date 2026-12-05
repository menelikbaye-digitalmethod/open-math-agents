import OMAStatements.S_arxiv_2611_14091

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace OMA.R_arxiv_2611_14091_R1

/-!
# Reduction R1 for `arxiv-2611.14091` (Chambrion-Mendico, Conjecture 2)

We reduce Conjecture 2 of Chambrion and Mendico (`arXiv:2611.14091v2`) to three clean
random-matrix / random-MST steps (`H1`, `H2`, `H3`) by proving unconditionally in Lean:

1. **Uniqueness and Bi-Invariance of `IsHaarLaw`** (`isHaarLaw_unique`,
   `isHaarLaw_map_conjTranspose`, `isHaarLaw_map_mul_right`): via Von Neumann's Tonelli
   convolution argument on the Borel space `Mat d`, any two measures satisfying `IsHaarLaw d`
   coincide, are invariant under conjugate transposition `U ↦ Uᴴ`, and are right-invariant
   under multiplication `U ↦ U * V` by every unitary matrix `V`.
2. **Exact Haar Off-Diagonal Second-Moment Identity** (`haar_offDiag_lintegral`): using
   right-invariance under permutation matrices and four-phase symmetric Hadamard gates on two
   coordinates together with trace and Frobenius invariants, every off-diagonal entry of
   `Uᴴ * drift d * U` (`j ≠ k`, `2 ≤ d`) has exact second moment `d * v_d / (d^2 - 1)`.
3. **Critical Spectral Growth Limit (`p = 3/2`)** (`tendsto_haar_rms_scale`): using exact
   cubic Faulhaber summation and Mean Value Theorem bounds for `∑ (k + 1)^(3/2)`, the
   normalized RMS off-diagonal coupling `σ_d / d` converges to `3 / 10` (so `d / σ_d → 10 / 3`).
4. **Measurability and Deterministic Unitary Lower Bounds on `minimumWeight`**
   (`measurable_minimumWeight`, `treeWeight_ge_of_bound`, `minimumWeight_unitary_lower_bound`):
   spanning-tree edge counting (`d - 1` undirected edges) and centered operator-norm bounds
   yield a deterministic `Ω(d^(-1/2))` lower bound on `minimumWeight U` across all `U ∈ U(d)`.
-/

def H1 : Prop :=
  ∃ (μ : (d : ℕ) → @Measure (OMA.S_arxiv_2611_14091.Mat d) (borel (OMA.S_arxiv_2611_14091.Mat d)))
    (B : ℝ),
    (∀ d, 0 < d → OMA.S_arxiv_2611_14091.IsHaarLaw d (μ d)) ∧
    0 < B ∧
    ∀ᶠ d : ℕ in atTop,
      OMA.S_arxiv_2611_14091.expectedMinimumWeight d (μ d) ≤
        ENNReal.ofReal (B / Real.sqrt (Real.log (d : ℝ)))

def H2 : Prop :=
  ∃ (μ : (d : ℕ) → @Measure (OMA.S_arxiv_2611_14091.Mat d) (borel (OMA.S_arxiv_2611_14091.Mat d)))
    (b : ℝ),
    (∀ d, 0 < d → OMA.S_arxiv_2611_14091.IsHaarLaw d (μ d)) ∧
    0 < b ∧
    ∀ᶠ d : ℕ in atTop,
      ENNReal.ofReal (b / Real.sqrt (Real.log (d : ℝ))) ≤
        OMA.S_arxiv_2611_14091.expectedMinimumWeight d (μ d)

def H3 : Prop :=
  ∃ μ : (d : ℕ) → @Measure (OMA.S_arxiv_2611_14091.Mat d) (borel (OMA.S_arxiv_2611_14091.Mat d)),
    (∀ d, 0 < d → OMA.S_arxiv_2611_14091.IsHaarLaw d (μ d)) ∧
    CauchySeq (fun d : ℕ =>
      if h : 2 ≤ d then
        Real.sqrt ((@lintegral (OMA.S_arxiv_2611_14091.Mat d)
          (borel (OMA.S_arxiv_2611_14091.Mat d)) (μ d)
          (fun U => ENNReal.ofReal
            (‖(U.conjTranspose * OMA.S_arxiv_2611_14091.drift d * U)
              ⟨0, lt_of_lt_of_le zero_lt_two h⟩ ⟨1, lt_of_lt_of_le one_lt_two h⟩‖ ^ 2))).toReal) *
          Real.sqrt (Real.log (d : ℝ)) / (d : ℝ) *
          (OMA.S_arxiv_2611_14091.expectedMinimumWeight d (μ d)).toReal
      else 0)

open OMA.S_arxiv_2611_14091

noncomputable section

/-! ### Part 1: Uniqueness and Bi-Invariance of `IsHaarLaw` -/

lemma secondCountable_mat (d : ℕ) : SecondCountableTopology (Mat d) :=
  show SecondCountableTopology (Fin d → Fin d → ℂ) from inferInstance

lemma continuous_conjTranspose_mat (d : ℕ) :
    Continuous (fun U : Mat d => U.conjTranspose) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))

lemma isUnitary_conjTranspose {d : ℕ} {U : Mat d} (hU : IsUnitary U) :
    IsUnitary U.conjTranspose := by
  refine ⟨?_, ?_⟩
  · simpa [Matrix.conjTranspose_conjTranspose] using hU.2
  · simpa [Matrix.conjTranspose_conjTranspose] using hU.1

lemma isUnitary_mul {d : ℕ} {U V : Mat d} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (U * V) := by
  refine ⟨?_, ?_⟩
  · calc
      (U * V).conjTranspose * (U * V)
          = V.conjTranspose * (U.conjTranspose * U) * V := by
            rw [Matrix.conjTranspose_mul]; simp only [mul_assoc]
      _ = V.conjTranspose * V := by rw [hU.1, mul_one]
      _ = 1 := hV.1
  · calc
      (U * V) * (U * V).conjTranspose
          = U * (V * V.conjTranspose) * U.conjTranspose := by
            rw [Matrix.conjTranspose_mul]; simp only [mul_assoc]
      _ = U * U.conjTranspose := by rw [hV.2, mul_one]
      _ = 1 := hU.2

lemma isClosed_unitarySet (d : ℕ) : IsClosed {U : Mat d | IsUnitary U} := by
  have hc1 : Continuous (fun U : Mat d => U.conjTranspose * U) :=
    (continuous_conjTranspose_mat d).mul continuous_id
  have hc2 : Continuous (fun U : Mat d => U * U.conjTranspose) :=
    continuous_id.mul (continuous_conjTranspose_mat d)
  exact (isClosed_eq hc1 continuous_const).inter (isClosed_eq hc2 continuous_const)

lemma isHaarLaw_ae_unitary {d : ℕ} {μ : @Measure (Mat d) (borel (Mat d))}
    (hμ : IsHaarLaw d μ) : ∀ᵐ U ∂μ, IsUnitary U := by
  let _ : MeasurableSpace (Mat d) := borel (Mat d)
  have _ : BorelSpace (Mat d) := ⟨rfl⟩
  have _ : IsProbabilityMeasure μ := hμ.1
  have hS_meas : MeasurableSet {U : Mat d | IsUnitary U} := (isClosed_unitarySet d).measurableSet
  rw [ae_iff]
  change μ {U : Mat d | IsUnitary U}ᶜ = 0
  rw [prob_compl_eq_zero_iff hS_meas]
  exact hμ.2.1

lemma isHaarLaw_eq_map_conjTranspose {d : ℕ}
    {μ₁ μ₂ : @Measure (Mat d) (borel (Mat d))}
    (h1 : IsHaarLaw d μ₁) (h2 : IsHaarLaw d μ₂) :
    μ₁ = @Measure.map _ _ (borel (Mat d)) (borel (Mat d)) Matrix.conjTranspose μ₂ := by
  let _ : MeasurableSpace (Mat d) := borel (Mat d)
  have _ : BorelSpace (Mat d) := ⟨rfl⟩
  have _ : SecondCountableTopology (Mat d) := secondCountable_mat d
  have _ : IsProbabilityMeasure μ₁ := h1.1
  have _ : IsProbabilityMeasure μ₂ := h2.1
  have hct_meas : Measurable (Matrix.conjTranspose : Mat d → Mat d) :=
    (continuous_conjTranspose_mat d).measurable
  let ν : Measure (Mat d) := Measure.map Matrix.conjTranspose μ₂
  have _ : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hct_meas.aemeasurable
  have hS_meas : MeasurableSet {U : Mat d | IsUnitary U} := (isClosed_unitarySet d).measurableSet
  have hμ1_ae : ∀ᵐ U ∂μ₁, IsUnitary U := isHaarLaw_ae_unitary h1
  have hν_S : ν {U : Mat d | IsUnitary U} = 1 := by
    rw [Measure.map_apply hct_meas hS_meas]
    have hsub : {U : Mat d | IsUnitary U} ⊆ Matrix.conjTranspose ⁻¹' {U : Mat d | IsUnitary U} :=
      fun U hU => isUnitary_conjTranspose hU
    exact le_antisymm prob_le_one (h2.2.1 ▸ measure_mono hsub)
  have hν_ae : ∀ᵐ V ∂ν, IsUnitary V := by
    rw [ae_iff]
    change ν {U : Mat d | IsUnitary U}ᶜ = 0
    rw [prob_compl_eq_zero_iff hS_meas]
    exact hν_S
  have hν_right : ∀ U : Mat d, IsUnitary U → Measure.map (fun V => V * U) ν = ν := by
    intro U hU
    have hmR : Measurable (fun V : Mat d => V * U) := (continuous_id.mul continuous_const).measurable
    have hmL : Measurable (fun W : Mat d => U.conjTranspose * W) :=
      (continuous_const.mul continuous_id).measurable
    calc
      Measure.map (fun V => V * U) (Measure.map Matrix.conjTranspose μ₂)
          = Measure.map (fun W : Mat d => W.conjTranspose * U) μ₂ :=
            Measure.map_map hmR hct_meas
      _ = Measure.map (Matrix.conjTranspose ∘ fun W : Mat d => U.conjTranspose * W) μ₂ := by
            congr 1; funext W
            rw [Function.comp_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Measure.map Matrix.conjTranspose (Measure.map (fun W => U.conjTranspose * W) μ₂) :=
            (Measure.map_map hct_meas hmL).symm
      _ = ν := by rw [h2.2.2 U.conjTranspose (isUnitary_conjTranspose hU)]
  ext E hE
  have hmul_meas : Measurable (fun p : Mat d × Mat d => p.2 * p.1) :=
    (continuous_snd.mul continuous_fst).measurable
  let f : Mat d × Mat d → ℝ≥0∞ := Set.indicator ((fun p : Mat d × Mat d => p.2 * p.1) ⁻¹' E) 1
  have hf_meas : Measurable f := measurable_const.indicator (hmul_meas hE)
  have hprod1 : ∫⁻ p, f p ∂(μ₁.prod ν) = μ₁ E := by
    rw [lintegral_prod_symm f hf_meas.aemeasurable]
    have hae : ∀ᵐ V ∂ν, (∫⁻ U, f (U, V) ∂μ₁) = μ₁ E := by
      filter_upwards [hν_ae] with V hV
      have hmV : Measurable (fun U : Mat d => V * U) := (continuous_const.mul continuous_id).measurable
      have hfV : (fun U : Mat d => f (U, V)) = Set.indicator ((fun U : Mat d => V * U) ⁻¹' E) 1 := rfl
      rw [hfV, lintegral_indicator_one (hmV hE), ← Measure.map_apply hmV hE, h1.2.2 V hV]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have hprod2 : ∫⁻ p, f p ∂(μ₁.prod ν) = ν E := by
    rw [lintegral_prod f hf_meas.aemeasurable]
    have hae : ∀ᵐ U ∂μ₁, (∫⁻ V, f (U, V) ∂ν) = ν E := by
      filter_upwards [hμ1_ae] with U hU
      have hmU : Measurable (fun V : Mat d => V * U) := (continuous_id.mul continuous_const).measurable
      have hfU : (fun V : Mat d => f (U, V)) = Set.indicator ((fun V : Mat d => V * U) ⁻¹' E) 1 := rfl
      rw [hfU, lintegral_indicator_one (hmU hE), ← Measure.map_apply hmU hE, hν_right U hU]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  exact hprod1.symm.trans hprod2

lemma isHaarLaw_unique {d : ℕ} {μ₁ μ₂ : @Measure (Mat d) (borel (Mat d))}
    (h1 : IsHaarLaw d μ₁) (h2 : IsHaarLaw d μ₂) : μ₁ = μ₂ :=
  (isHaarLaw_eq_map_conjTranspose h1 h2).trans (isHaarLaw_eq_map_conjTranspose h2 h2).symm

lemma isHaarLaw_map_conjTranspose {d : ℕ} {μ : @Measure (Mat d) (borel (Mat d))}
    (hμ : IsHaarLaw d μ) :
    @Measure.map _ _ (borel (Mat d)) (borel (Mat d)) Matrix.conjTranspose μ = μ :=
  (isHaarLaw_eq_map_conjTranspose hμ hμ).symm

lemma isHaarLaw_map_mul_right {d : ℕ} {μ : @Measure (Mat d) (borel (Mat d))}
    (hμ : IsHaarLaw d μ) {V : Mat d} (hV : IsUnitary V) :
    @Measure.map _ _ (borel (Mat d)) (borel (Mat d)) (fun U => U * V) μ = μ := by
  let _ : MeasurableSpace (Mat d) := borel (Mat d)
  have _ : BorelSpace (Mat d) := ⟨rfl⟩
  have hmR : Measurable (fun U : Mat d => U * V) := (continuous_id.mul continuous_const).measurable
  have hmL : Measurable (fun W : Mat d => V.conjTranspose * W) :=
    (continuous_const.mul continuous_id).measurable
  have hct : Measurable (Matrix.conjTranspose : Mat d → Mat d) :=
    (continuous_conjTranspose_mat d).measurable
  calc
    Measure.map (fun U => U * V) μ
        = Measure.map (fun U => U * V) (Measure.map Matrix.conjTranspose μ) := by
          rw [isHaarLaw_map_conjTranspose hμ]
    _ = Measure.map (fun W : Mat d => W.conjTranspose * V) μ :=
          Measure.map_map hmR hct
    _ = Measure.map (Matrix.conjTranspose ∘ fun W : Mat d => V.conjTranspose * W) μ := by
          congr 1; funext W
          rw [Function.comp_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = Measure.map Matrix.conjTranspose (Measure.map (fun W => V.conjTranspose * W) μ) :=
          (Measure.map_map hct hmL).symm
    _ = Measure.map Matrix.conjTranspose μ := by
          rw [hμ.2.2 V.conjTranspose (isUnitary_conjTranspose hV)]
    _ = μ := isHaarLaw_map_conjTranspose hμ

lemma lintegral_mul_right_eq {d : ℕ} {μ : @Measure (Mat d) (borel (Mat d))}
    (hμ : IsHaarLaw d μ) {V : Mat d} (hV : IsUnitary V)
    {g : Mat d → ℝ≥0∞} (hg : @Measurable (Mat d) ℝ≥0∞ (borel (Mat d)) _ g) :
    @lintegral (Mat d) (borel (Mat d)) μ (fun U => g (U * V)) =
      @lintegral (Mat d) (borel (Mat d)) μ g := by
  let _ : MeasurableSpace (Mat d) := borel (Mat d)
  have _ : BorelSpace (Mat d) := ⟨rfl⟩
  have hmR : Measurable (fun U : Mat d => U * V) := (continuous_id.mul continuous_const).measurable
  have hmap := lintegral_map hg hmR (μ := μ)
  rw [isHaarLaw_map_mul_right hμ hV] at hmap
  exact hmap.symm

/-! ### Part 2: Exact Haar Off-Diagonal Second-Moment Identity -/

lemma unitary_entry_norm_le_one {d : ℕ} {U : Mat d} (hU : IsUnitary U) (i j : Fin d) :
    ‖U i j‖ ≤ 1 := by
  have hrow := congr_arg (fun M : Mat d => Complex.re (M i i)) hU.2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Matrix.one_apply_eq,
    Complex.one_re, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re] at hrow
  have hle : Complex.normSq (U i j) ≤ ∑ k : Fin d, Complex.normSq (U i k) :=
    Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (U i k)) (Finset.mem_univ j)
  rw [hrow, Complex.normSq_eq_norm_sq] at hle
  nlinarith [norm_nonneg (U i j)]

lemma isUnitary_diagonal {d : ℕ} (f : Fin d → ℂ) (hf : ∀ j, ‖f j‖ = 1) :
    IsUnitary (Matrix.diagonal f) := by
  have hmul1 : ∀ j, star (f j) * f j = 1 := fun j => by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf j, one_pow,
      Complex.ofReal_one]
  have hmul2 : ∀ j, f j * star (f j) = 1 := fun j => by rw [mul_comm]; exact hmul1 j
  refine ⟨?_, ?_⟩
  · rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    funext j
    exact hmul1 j
  · rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    funext j
    exact hmul2 j

lemma isUnitary_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    IsUnitary (Matrix.of (fun r c : Fin d => if r = σ c then (1 : ℂ) else 0)) := by
  let P : Mat d := Matrix.of (fun r c => if r = σ c then (1 : ℂ) else 0)
  change IsUnitary P
  refine ⟨?_, ?_⟩
  · ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ a)]
    · simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte, star_one, one_mul,
        σ.apply_eq_iff_eq, Matrix.one_apply]
    · intro r _ hra
      simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply, hra, ↓reduceIte, star_zero,
        zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm a)]
    · have ha : σ (σ.symm a) = a := σ.apply_symm_apply a
      simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply, ha, ↓reduceIte, one_mul]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, star_one, Matrix.one_apply_eq]
      · have hne : b ≠ a := Ne.symm hab
        simp only [hne, ↓reduceIte, star_zero, Matrix.one_apply_ne hab]
    · intro c _ hc
      have hne : a ≠ σ c := fun h => hc (σ.symm_apply_eq.mpr h).symm
      simp only [P, Matrix.of_apply, hne, ↓reduceIte, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

lemma fin_sum_pair_erase {d : ℕ} (i0 i1 : Fin d) (hne : i0 ≠ i1) {M : Type*} [AddCommMonoid M]
    (f : Fin d → M) :
    ∑ r : Fin d, f r = f i0 + f i1 + ∑ r ∈ (Finset.univ.erase i0).erase i1, f r := by
  have h0 : i0 ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i0
  have h1 : i1 ∈ (Finset.univ : Finset (Fin d)).erase i0 :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩
  rw [← Finset.add_sum_erase _ f h0, ← Finset.add_sum_erase _ f h1, add_assoc]

lemma isUnitary_symmHadamard {d : ℕ} (i0 i1 : Fin d) (hne : i0 ≠ i1) :
    let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    let S : Mat d := Matrix.of (fun r c =>
      if (r = i0 ∧ c = i0) ∨ (r = i0 ∧ c = i1) ∨ (r = i1 ∧ c = i0) then s
      else if r = i1 ∧ c = i1 then -s
      else if r = c then 1 else 0)
    S.conjTranspose = S ∧ IsUnitary S := by
  intro s S
  have hss : s * s = (2 : ℂ)⁻¹ := by
    dsimp [s]
    rw [← mul_inv]
    congr 1
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  have hstars : star s = s := by
    change (starRingEnd ℂ) (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = _
    rw [map_inv₀, Complex.conj_ofReal]
  have hct : S.conjTranspose = S := by
    ext a b
    change star (S b a) = S a b
    dsimp only [S, Matrix.of_apply]
    by_cases h1 : (b = i0 ∧ a = i0) ∨ (b = i0 ∧ a = i1) ∨ (b = i1 ∧ a = i0)
    · have h1' : (a = i0 ∧ b = i0) ∨ (a = i0 ∧ b = i1) ∨ (a = i1 ∧ b = i0) := by tauto
      rw [if_pos h1, if_pos h1', hstars]
    · have h1' : ¬((a = i0 ∧ b = i0) ∨ (a = i0 ∧ b = i1) ∨ (a = i1 ∧ b = i0)) := by tauto
      rw [if_neg h1, if_neg h1']
      by_cases h2 : b = i1 ∧ a = i1
      · have h2' : a = i1 ∧ b = i1 := ⟨h2.2, h2.1⟩
        rw [if_pos h2, if_pos h2', star_neg, hstars]
      · have h2' : ¬(a = i1 ∧ b = i1) := fun h => h2 ⟨h.2, h.1⟩
        rw [if_neg h2, if_neg h2']
        by_cases h3 : b = a
        · rw [if_pos h3, if_pos h3.symm, star_one]
        · have h3' : a ≠ b := fun h => h3 h.symm
          rw [if_neg h3, if_neg h3', star_zero]
  have hS_out_row : ∀ a r : Fin d, a ≠ i0 → a ≠ i1 → S a r = if a = r then 1 else 0 := by
    intro a r ha0 ha1
    dsimp only [S, Matrix.of_apply]
    have h1 : ¬((a = i0 ∧ r = i0) ∨ (a = i0 ∧ r = i1) ∨ (a = i1 ∧ r = i0)) := by tauto
    have h2 : ¬(a = i1 ∧ r = i1) := by tauto
    rw [if_neg h1, if_neg h2]
  have hS_out_col : ∀ r b : Fin d, r ≠ i0 → r ≠ i1 → S r b = if r = b then 1 else 0 := by
    intro r b hr0 hr1
    exact hS_out_row r b hr0 hr1
  have hmul : S * S = 1 := by
    ext a b
    rw [Matrix.mul_apply, fin_sum_pair_erase i0 i1 hne]
    have hrest_zero_01 : ∀ x : Fin d, (x = i0 ∨ x = i1) →
        ∑ r ∈ (Finset.univ.erase i0).erase i1, S x r * S r b = 0 := by
      intro x hx
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr1 : r ≠ i1 := (Finset.mem_erase.mp hr).1
      have hr0 : r ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hxr : S x r = 0 := by
        dsimp only [S, Matrix.of_apply]
        have p1 : ¬((x = i0 ∧ r = i0) ∨ (x = i0 ∧ r = i1) ∨ (x = i1 ∧ r = i0)) := by tauto
        have p2 : ¬(x = i1 ∧ r = i1) := by tauto
        have p3 : x ≠ r := by rcases hx with rfl | rfl <;> [exact hr0.symm; exact hr1.symm]
        rw [if_neg p1, if_neg p2, if_neg p3]
      rw [hxr, zero_mul]
    have hS00 : S i0 i0 = s := by dsimp only [S, Matrix.of_apply]; rw [if_pos (by tauto)]
    have hS01 : S i0 i1 = s := by dsimp only [S, Matrix.of_apply]; rw [if_pos (by tauto)]
    have hS10 : S i1 i0 = s := by dsimp only [S, Matrix.of_apply]; rw [if_pos (by tauto)]
    have hS11 : S i1 i1 = -s := by
      dsimp only [S, Matrix.of_apply]
      have p1 : ¬((i1 = i0 ∧ i1 = i0) ∨ (i1 = i0 ∧ i1 = i1) ∨ (i1 = i1 ∧ i1 = i0)) := by
        have := hne.symm; tauto
      rw [if_neg p1, if_pos ⟨rfl, rfl⟩]
    by_cases ha0 : a = i0
    · subst ha0
      rw [hrest_zero_01 a (Or.inl rfl), add_zero, hS00, hS01]
      by_cases hb0 : b = a
      · subst hb0
        rw [hS00, hS10, Matrix.one_apply_eq]
        calc s * s + s * s = 2 * (s * s) := by ring
          _ = 2 * (2 : ℂ)⁻¹ := by rw [hss]
          _ = 1 := by norm_num
      · by_cases hb1 : b = i1
        · subst hb1
          rw [hS01, hS11, Matrix.one_apply_ne hne]; ring
        · have h0b : S a b = 0 := by
            have := hS_out_col b a hb0 hb1
            have hct_ab := congr_fun (congr_fun hct b) a
            change star (S a b) = S b a at hct_ab
            rw [this, if_neg hb0] at hct_ab
            exact star_eq_zero.mp hct_ab
          have h1b : S i1 b = 0 := by
            have := hS_out_col b i1 hb0 hb1
            have hct_1b := congr_fun (congr_fun hct b) i1
            change star (S i1 b) = S b i1 at hct_1b
            rw [this, if_neg hb1] at hct_1b
            exact star_eq_zero.mp hct_1b
          rw [h0b, h1b, Matrix.one_apply_ne (Ne.symm hb0)]; ring
    · by_cases ha1 : a = i1
      · subst ha1
        rw [hrest_zero_01 a (Or.inr rfl), add_zero, hS10, hS11]
        by_cases hb0 : b = i0
        · subst hb0
          rw [hS00, hS10, Matrix.one_apply_ne hne.symm]; ring
        · by_cases hb1 : b = a
          · subst hb1
            rw [hS01, hS11, Matrix.one_apply_eq]
            calc s * s + (-s) * (-s) = 2 * (s * s) := by ring
              _ = 2 * (2 : ℂ)⁻¹ := by rw [hss]
              _ = 1 := by norm_num
          · have h0b : S i0 b = 0 := by
              have := hS_out_col b i0 hb0 hb1
              have hct_0b := congr_fun (congr_fun hct b) i0
              change star (S i0 b) = S b i0 at hct_0b
              rw [this, if_neg hb0] at hct_0b
              exact star_eq_zero.mp hct_0b
            have h1b : S a b = 0 := by
              have := hS_out_col b a hb0 hb1
              have hct_1b := congr_fun (congr_fun hct b) a
              change star (S a b) = S b a at hct_1b
              rw [this, if_neg hb1] at hct_1b
              exact star_eq_zero.mp hct_1b
            rw [h0b, h1b, Matrix.one_apply_ne (Ne.symm hb1)]; ring
      · rw [hS_out_row a i0 ha0 ha1, if_neg ha0, zero_mul,
            hS_out_row a i1 ha0 ha1, if_neg ha1, zero_mul, zero_add, zero_add]
        have ha_mem : a ∈ (Finset.univ.erase i0).erase i1 :=
          Finset.mem_erase.mpr ⟨ha1, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩⟩
        rw [← Finset.add_sum_erase _ _ ha_mem]
        have hrest : ∑ r ∈ ((Finset.univ.erase i0).erase i1).erase a, S a r * S r b = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hra : r ≠ a := (Finset.mem_erase.mp hr).1
          rw [hS_out_row a r ha0 ha1, if_neg hra.symm, zero_mul]
        rw [hrest, add_zero, hS_out_row a a ha0 ha1, if_pos rfl, one_mul,
            hS_out_col a b ha0 ha1, Matrix.one_apply]
  exact ⟨hct, by rw [hct]; exact hmul, by rw [hct]; exact hmul⟩

lemma haar_offDiag_lintegral {d : ℕ} (hd : 2 ≤ d)
    {μ : @Measure (Mat d) (borel (Mat d))} (hμ : IsHaarLaw d μ)
    {j k : Fin d} (hjk : j ≠ k) :
    (@lintegral (Mat d) (borel (Mat d)) μ (fun U =>
      ENNReal.ofReal (‖(U.conjTranspose * drift d * U) j k‖ ^ 2))).toReal =
      ((∑ m : Fin d, (((m.val + 1 : ℝ) ^ (3 / 2 : ℝ)) ^ 2)) -
        (∑ m : Fin d, ((m.val + 1 : ℝ) ^ (3 / 2 : ℝ))) ^ 2 / (d : ℝ)) /
        ((d : ℝ) ^ 2 - 1) := by
  let _ : MeasurableSpace (Mat d) := borel (Mat d)
  have _ : BorelSpace (Mat d) := ⟨rfl⟩
  have _ : SecondCountableTopology (Mat d) := secondCountable_mat d
  have _ : IsProbabilityMeasure μ := hμ.1
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hd)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd2_ne : (d : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  let i0 : Fin d := ⟨0, lt_of_lt_of_le zero_lt_two hd⟩
  let i1 : Fin d := ⟨1, lt_of_lt_of_le one_lt_two hd⟩
  have hi01 : i0 ≠ i1 := fun h => zero_ne_one (congr_arg Fin.val h)
  let lam : Fin d → ℝ := fun m => ((m.val + 1 : ℝ) ^ (3 / 2 : ℝ))
  let mean : ℝ := (∑ m : Fin d, lam m) / (d : ℝ)
  let del : Fin d → ℝ := fun m => lam m - mean
  let D0 : Mat d := Matrix.diagonal (fun m => (del m : ℂ))
  let H : Mat d → Mat d := fun U => U.conjTranspose * D0 * U
  have hD0_ct : D0.conjTranspose = D0 := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext m
    exact Complex.conj_ofReal (del m)
  have hH_ct : ∀ U : Mat d, (H U).conjTranspose = H U := fun U => by
    dsimp [H]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD0_ct, mul_assoc]
  have hH_symm : ∀ U : Mat d, ∀ a b : Fin d, H U b a = star (H U a b) := fun U a b => by
    have := congr_fun (congr_fun (hH_ct U) b) a
    exact this.symm
  have hH_diag_im : ∀ U : Mat d, ∀ a : Fin d, Complex.im (H U a a) = 0 := fun U a => by
    have h := congr_arg Complex.im (hH_symm U a a)
    rw [RCLike.star_def, Complex.conj_im] at h
    linarith
  have hH_diag_norm : ∀ U : Mat d, ∀ a : Fin d, ‖H U a a‖ ^ 2 = (Complex.re (H U a a)) ^ 2 := by
    intro U a
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hH_diag_im U a]
    ring
  have hdrift_eq : drift d = Complex.I • D0 + (Complex.I * (mean : ℂ)) • (1 : Mat d) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [drift, D0, del, lam, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, smul_eq_mul, Complex.ofReal_sub, Real.rpow_eq_pow]
      ring
    · simp only [drift, D0, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hab,
        Matrix.one_apply_ne hab, smul_eq_mul, mul_zero, add_zero]
  have hoff_eq : ∀ U : Mat d, IsUnitary U → ∀ a b : Fin d, a ≠ b →
      ‖(U.conjTranspose * drift d * U) a b‖ ^ 2 = ‖H U a b‖ ^ 2 := by
    intro U hU a b hab
    have hmat : U.conjTranspose * drift d * U =
        Complex.I • H U + (Complex.I * (mean : ℂ)) • (1 : Mat d) := by
      rw [hdrift_eq, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hU.1]
    have hent := congr_fun (congr_fun hmat a) b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_eq_mul,
      mul_zero, add_zero] at hent
    rw [hent, norm_mul, Complex.norm_I, one_mul]
  have hH_cont : Continuous H :=
    ((continuous_conjTranspose_mat d).mul continuous_const).mul continuous_id
  -- Uniform bound on H U entries for IsUnitary U
  let Bnd : ℝ := (∑ a : Fin d, ∑ b : Fin d, ‖D0 a b‖) ^ 2 + 1
  have hH_bdd : ∀ U : Mat d, IsUnitary U → ∀ a b : Fin d, ‖H U a b‖ ^ 2 ≤ Bnd := by
    intro U hU a b
    have h1 : ‖H U a b‖ ≤ ∑ r : Fin d, ∑ c : Fin d, ‖D0 r c‖ := by
      dsimp [H]
      rw [Matrix.mul_apply]
      refine le_trans (norm_sum_le _ _) ?_
      have hstep : ∀ c : Fin d, ‖(U.conjTranspose * D0) a c * U c b‖ ≤ ∑ r : Fin d, ‖D0 r c‖ := by
        intro c
        rw [norm_mul, Matrix.mul_apply]
        have hu1 : ‖U c b‖ ≤ 1 := unitary_entry_norm_le_one hU c b
        have hsumc : ‖∑ r : Fin d, U.conjTranspose a r * D0 r c‖ ≤ ∑ r : Fin d, ‖D0 r c‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
          rw [norm_mul, Matrix.conjTranspose_apply, RCLike.star_def, RingHomIsometric.norm_map]
          exact mul_le_of_le_one_left (norm_nonneg _) (unitary_entry_norm_le_one hU r a)
        exact le_trans (mul_le_mul hsumc hu1 (norm_nonneg _)
          (Finset.sum_nonneg fun r _ => norm_nonneg _)) (by ring_nf; linarith)
      refine le_trans (Finset.sum_le_sum fun c _ => hstep c) ?_
      rw [Finset.sum_comm]
    have hsq : ‖H U a b‖ ^ 2 ≤ (∑ r : Fin d, ∑ c : Fin d, ‖D0 r c‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    dsimp [Bnd]; linarith
  -- Define the three nonnegative moment quantities via lintegral
  let fDiag : Fin d → Mat d → ℝ := fun a U => (Complex.re (H U a a)) ^ 2
  let fPair : Fin d → Fin d → Mat d → ℝ := fun a b U =>
    (Complex.re (H U a a) + Complex.re (H U b b)) ^ 2
  let fOff : Fin d → Fin d → Mat d → ℝ := fun a b U => ‖H U a b‖ ^ 2
  have hfDiag_cont : ∀ a, Continuous (fDiag a) := fun a =>
    (Complex.continuous_re.comp ((continuous_apply a).comp ((continuous_apply a).comp hH_cont))).pow 2
  have hfPair_cont : ∀ a b, Continuous (fPair a b) := fun a b =>
    ((Complex.continuous_re.comp ((continuous_apply a).comp ((continuous_apply a).comp hH_cont))).add
      (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply b).comp hH_cont)))).pow 2
  have hfOff_cont : ∀ a b, Continuous (fOff a b) := fun a b =>
    (continuous_norm.comp ((continuous_apply b).comp ((continuous_apply a).comp hH_cont))).pow 2
  have hlt_top_of_bdd : ∀ (g : Mat d → ℝ), Continuous g →
      (∀ U, IsUnitary U → g U ≤ 4 * Bnd) →
      (∫⁻ U, ENNReal.ofReal (g U) ∂μ) < ⊤ := by
    intro g _ hgb
    have hae : (fun U => ENNReal.ofReal (g U)) ≤ᵐ[μ] fun _ => ENNReal.ofReal (4 * Bnd) := by
      filter_upwards [isHaarLaw_ae_unitary hμ] with U hU
      exact ENNReal.ofReal_le_ofReal (hgb U hU)
    refine lt_of_le_of_lt (lintegral_mono_ae hae) ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hBnd_pos : 0 ≤ Bnd := by dsimp [Bnd]; positivity
  have hDiag_lt : ∀ a, (∫⁻ U, ENNReal.ofReal (fDiag a U) ∂μ) < ⊤ := fun a =>
    hlt_top_of_bdd _ (hfDiag_cont a) fun U hU => by
      dsimp [fDiag]; rw [← hH_diag_norm U a]; linarith [hH_bdd U hU a a]
  have hPair_lt : ∀ a b, (∫⁻ U, ENNReal.ofReal (fPair a b U) ∂μ) < ⊤ := fun a b =>
    hlt_top_of_bdd _ (hfPair_cont a b) fun U hU => by
      dsimp [fPair]
      have ha := hH_bdd U hU a a; rw [hH_diag_norm U a] at ha
      have hb := hH_bdd U hU b b; rw [hH_diag_norm U b] at hb
      nlinarith
  have hOff_lt : ∀ a b, (∫⁻ U, ENNReal.ofReal (fOff a b U) ∂μ) < ⊤ := fun a b =>
    hlt_top_of_bdd _ (hfOff_cont a b) fun U hU => by
      dsimp [fOff]; linarith [hH_bdd U hU a b]
  -- Permutation conjugation identity H (U * P_σ) a b = H U (σ a) (σ b)
  have hH_perm : ∀ (σ : Equiv.Perm (Fin d)) (U : Mat d) (a b : Fin d),
      H (U * Matrix.of (fun r c => if r = σ c then (1 : ℂ) else 0)) a b = H U (σ a) (σ b) := by
    intro σ U a b
    let P : Mat d := Matrix.of (fun r c => if r = σ c then (1 : ℂ) else 0)
    change H (U * P) a b = H U (σ a) (σ b)
    have hmulR : ∀ (M : Mat d) (x y : Fin d), (M * P) x y = M x (σ y) := fun M x y => by
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ y)]
      · simp only [P, Matrix.of_apply, ↓reduceIte, mul_one]
      · intro r _ hr; simp only [P, Matrix.of_apply, hr, ↓reduceIte, mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hmulL : ∀ (M : Mat d) (x y : Fin d), (P.conjTranspose * M) x y = M (σ x) y := fun M x y => by
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ x)]
      · simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte, star_one, one_mul]
      · intro r _ hr
        simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply, hr, ↓reduceIte, star_zero,
          zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hassoc : H (U * P) = P.conjTranspose * H U * P := by
      dsimp [H]; rw [Matrix.conjTranspose_mul]; simp only [mul_assoc]
    rw [hassoc, hmulR, hmulL]
  -- Permutation symmetry of E0, Ep, E1
  let E0 : ℝ := (∫⁻ U, ENNReal.ofReal (fDiag i0 U) ∂μ).toReal
  let Ep : ℝ := (∫⁻ U, ENNReal.ofReal (fPair i0 i1 U) ∂μ).toReal
  let E1 : ℝ := (∫⁻ U, ENNReal.ofReal (fOff i0 i1 U) ∂μ).toReal
  have hDiag_eq : ∀ a : Fin d, (∫⁻ U, ENNReal.ofReal (fDiag a U) ∂μ).toReal = E0 := by
    intro a
    let σ : Equiv.Perm (Fin d) := Equiv.swap i0 a
    let P : Mat d := Matrix.of (fun r c => if r = σ c then (1 : ℂ) else 0)
    have hinv := lintegral_mul_right_eq hμ (isUnitary_perm σ)
      (g := fun U => ENNReal.ofReal (fDiag i0 U))
      (ENNReal.measurable_ofReal.comp (hfDiag_cont i0).measurable)
    have hcongr : (fun U : Mat d => ENNReal.ofReal (fDiag i0 (U * P))) =
        fun U => ENNReal.ofReal (fDiag a U) := by
      funext U; dsimp [fDiag, P]; rw [hH_perm σ U i0 i0, Equiv.swap_apply_left]
    change (∫⁻ U, ENNReal.ofReal (fDiag i0 (U * P)) ∂μ) = _ at hinv
    rw [hcongr] at hinv
    exact congr_arg ENNReal.toReal hinv
  have hexists_perm : ∀ a b : Fin d, a ≠ b → ∃ σ : Equiv.Perm (Fin d), σ i0 = a ∧ σ i1 = b := by
    intro a b hab
    let τ₁ : Equiv.Perm (Fin d) := Equiv.swap i0 a
    have hτ₁0 : τ₁ i0 = a := Equiv.swap_apply_left i0 a
    have hτ₁1_ne : τ₁ i1 ≠ a := fun h => hi01 (τ₁.injective (hτ₁0.trans h.symm))
    let τ₂ : Equiv.Perm (Fin d) := Equiv.swap (τ₁ i1) b
    refine ⟨τ₁.trans τ₂, ?_, ?_⟩
    · simp only [Equiv.trans_apply, hτ₁0]
      exact Equiv.swap_apply_of_ne_of_ne hτ₁1_ne.symm hab
    · simp only [Equiv.trans_apply]
      exact Equiv.swap_apply_left (τ₁ i1) b
  have hPair_eq : ∀ a b : Fin d, a ≠ b → (∫⁻ U, ENNReal.ofReal (fPair a b U) ∂μ).toReal = Ep := by
    intro a b hab
    rcases hexists_perm a b hab with ⟨σ, h0, h1⟩
    let P : Mat d := Matrix.of (fun r c => if r = σ c then (1 : ℂ) else 0)
    have hinv := lintegral_mul_right_eq hμ (isUnitary_perm σ)
      (g := fun U => ENNReal.ofReal (fPair i0 i1 U))
      (ENNReal.measurable_ofReal.comp (hfPair_cont i0 i1).measurable)
    have hcongr : (fun U : Mat d => ENNReal.ofReal (fPair i0 i1 (U * P))) =
        fun U => ENNReal.ofReal (fPair a b U) := by
      funext U; dsimp [fPair, P]; rw [hH_perm σ U i0 i0, hH_perm σ U i1 i1, h0, h1]
    change (∫⁻ U, ENNReal.ofReal (fPair i0 i1 (U * P)) ∂μ) = _ at hinv
    rw [hcongr] at hinv
    exact congr_arg ENNReal.toReal hinv
  have hOff_eq : ∀ a b : Fin d, a ≠ b → (∫⁻ U, ENNReal.ofReal (fOff a b U) ∂μ).toReal = E1 := by
    intro a b hab
    rcases hexists_perm a b hab with ⟨σ, h0, h1⟩
    let P : Mat d := Matrix.of (fun r c => if r = σ c then (1 : ℂ) else 0)
    have hinv := lintegral_mul_right_eq hμ (isUnitary_perm σ)
      (g := fun U => ENNReal.ofReal (fOff i0 i1 U))
      (ENNReal.measurable_ofReal.comp (hfOff_cont i0 i1).measurable)
    have hcongr : (fun U : Mat d => ENNReal.ofReal (fOff i0 i1 (U * P))) =
        fun U => ENNReal.ofReal (fOff a b U) := by
      funext U; dsimp [fOff, P]; rw [hH_perm σ U i0 i1, h0, h1]
    change (∫⁻ U, ENNReal.ofReal (fOff i0 i1 (U * P)) ∂μ) = _ at hinv
    rw [hcongr] at hinv
    exact congr_arg ENNReal.toReal hinv
  -- Equation 1: 4 * E0 = Ep + 2 * E1 via 4-phase symmetric Hadamard gate
  have hEq1 : 4 * E0 = Ep + 2 * E1 := by
    let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    let S : Mat d := Matrix.of (fun r c =>
      if (r = i0 ∧ c = i0) ∨ (r = i0 ∧ c = i1) ∨ (r = i1 ∧ c = i0) then s
      else if r = i1 ∧ c = i1 then -s
      else if r = c then 1 else 0)
    have hS := isUnitary_symmHadamard i0 i1 hi01
    have hss : s * s = (2 : ℂ)⁻¹ := by
      dsimp [s]; rw [← mul_inv]; congr 1; norm_cast; exact Real.mul_self_sqrt (by norm_num)
    have hstars : star s = s := by
      change (starRingEnd ℂ) (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = _
      rw [map_inv₀, Complex.conj_ofReal]
    let gate : ℂ → Mat d := fun ω => Matrix.diagonal (fun m => if m = i1 then ω else 1) * S
    have hgate_unit : ∀ ω : ℂ, ‖ω‖ = 1 → IsUnitary (gate ω) := fun ω hω =>
      isUnitary_mul (isUnitary_diagonal _ fun m => by
        by_cases hm : m = i1 <;> simp [hm, hω]) hS.2
    have hgate_col0 : ∀ (ω : ℂ) (r : Fin d),
        gate ω r i0 = if r = i0 then s else if r = i1 then ω * s else 0 := by
      intro ω r
      have hS00 : S i0 i0 = s := by dsimp [S, Matrix.of_apply]
      have hS10 : S i1 i0 = s := by dsimp [S, Matrix.of_apply]
      dsimp [gate]
      rw [Matrix.diagonal_mul]
      by_cases hr0 : r = i0
      · rw [hr0, if_neg hi01, one_mul, hS00, if_pos rfl]
      · by_cases hr1 : r = i1
        · rw [hr1, if_pos rfl, hS10, if_neg hi01.symm, if_pos rfl]
        · have hSr0 : S r i0 = 0 := by
            dsimp [S, Matrix.of_apply]
            have p1 : ¬((r = i0 ∧ i0 = i0) ∨ (r = i0 ∧ i0 = i1) ∨ (r = i1 ∧ i0 = i0)) := by tauto
            have p2 : ¬(r = i1 ∧ i0 = i1) := by tauto
            rw [if_neg p1, if_neg p2, if_neg hr0]
          rw [hSr0, mul_zero, if_neg hr0, if_neg hr1]
    have hgate_entry : ∀ (ω : ℂ), ‖ω‖ = 1 → ∀ U : Mat d,
        Complex.re (H (U * gate ω) i0 i0) =
          (Complex.re (H U i0 i0) + Complex.re (H U i1 i1) + 2 * Complex.re (ω * H U i0 i1)) / 2 := by
      intro ω hω U
      have hω1 : star ω * ω = 1 := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow,
          Complex.ofReal_one]
      have hassoc : H (U * gate ω) = (gate ω).conjTranspose * H U * gate ω := by
        dsimp [H]; rw [Matrix.conjTranspose_mul]; simp only [mul_assoc]
      have hval : H (U * gate ω) i0 i0 =
          (H U i0 i0 + H U i1 i1 + ω * H U i0 i1 + star (ω * H U i0 i1)) * (2 : ℂ)⁻¹ := by
        rw [hassoc, Matrix.mul_apply, fin_sum_pair_erase i0 i1 hi01]
        have hrest1 : ∑ c ∈ (Finset.univ.erase i0).erase i1,
            ((gate ω).conjTranspose * H U) i0 c * gate ω c i0 = 0 := by
          refine Finset.sum_eq_zero fun c hc => ?_
          have hc1 : c ≠ i1 := (Finset.mem_erase.mp hc).1
          have hc0 : c ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          rw [hgate_col0 ω c, if_neg hc0, if_neg hc1, mul_zero]
        rw [hrest1, add_zero, hgate_col0 ω i0, if_pos rfl, hgate_col0 ω i1, if_neg hi01.symm,
            if_pos rfl]
        have hrow : ∀ c : Fin d, ((gate ω).conjTranspose * H U) i0 c =
            s * H U i0 c + star ω * s * H U i1 c := by
          intro c
          rw [Matrix.mul_apply, fin_sum_pair_erase i0 i1 hi01]
          have hrest2 : ∑ r ∈ (Finset.univ.erase i0).erase i1,
              (gate ω).conjTranspose i0 r * H U r c = 0 := by
            refine Finset.sum_eq_zero fun r hr => ?_
            have hr1 : r ≠ i1 := (Finset.mem_erase.mp hr).1
            have hr0 : r ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            change star (gate ω r i0) * H U r c = 0
            rw [hgate_col0 ω r, if_neg hr0, if_neg hr1, star_zero, zero_mul]
          rw [hrest2, add_zero]
          change star (gate ω i0 i0) * H U i0 c + star (gate ω i1 i0) * H U i1 c = _
          rw [hgate_col0 ω i0, if_pos rfl, hgate_col0 ω i1, if_neg hi01.symm, if_pos rfl,
              star_mul', hstars]
        rw [hrow i0, hrow i1, hH_symm U i0 i1, star_mul']
        calc
          (s * H U i0 i0 + star ω * s * star (H U i0 i1)) * s +
              (s * H U i0 i1 + star ω * s * H U i1 i1) * (ω * s)
              = (H U i0 i0 + (star ω * ω) * H U i1 i1 + ω * H U i0 i1 +
                  star ω * star (H U i0 i1)) * (s * s) := by ring
          _ = (H U i0 i0 + H U i1 i1 + ω * H U i0 i1 + star ω * star (H U i0 i1)) * (2 : ℂ)⁻¹ := by
              rw [hω1, one_mul, hss]
      rw [hval, ← div_eq_mul_inv, Complex.div_ofNat_re]
      simp only [Complex.add_re, RCLike.star_def, Complex.conj_re]
      ring
    have hpt : ∀ U : Mat d,
        fDiag i0 (U * gate 1) + fDiag i0 (U * gate (-1)) +
          fDiag i0 (U * gate Complex.I) + fDiag i0 (U * gate (-Complex.I)) =
          fPair i0 i1 U + 2 * fOff i0 i1 U := by
      intro U
      dsimp only [fDiag, fPair, fOff]
      rw [hgate_entry 1 norm_one U,
          hgate_entry (-1) (by rw [norm_neg, norm_one]) U,
          hgate_entry Complex.I Complex.norm_I U,
          hgate_entry (-Complex.I) (by rw [norm_neg, Complex.norm_I]) U]
      have hre1 : Complex.re (1 * H U i0 i1) = (H U i0 i1).re := by simp
      have hre2 : Complex.re (-1 * H U i0 i1) = -(H U i0 i1).re := by simp
      have hre3 : Complex.re (Complex.I * H U i0 i1) = -(H U i0 i1).im := Complex.I_mul_re _
      have hre4 : Complex.re (-Complex.I * H U i0 i1) = (H U i0 i1).im := by
        rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
      rw [hre1, hre2, hre3, hre4, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hm0 : Measurable (fun U => ENNReal.ofReal (fDiag i0 U)) :=
      ENNReal.measurable_ofReal.comp (hfDiag_cont i0).measurable
    have hg_meas : ∀ ω : ℂ, Measurable (fun U => ENNReal.ofReal (fDiag i0 (U * gate ω))) :=
      fun ω => hm0.comp (continuous_id.mul continuous_const).measurable
    have hsum_lint :
        (∫⁻ U, ENNReal.ofReal (fDiag i0 (U * gate 1)) ∂μ) +
        (∫⁻ U, ENNReal.ofReal (fDiag i0 (U * gate (-1))) ∂μ) +
        (∫⁻ U, ENNReal.ofReal (fDiag i0 (U * gate Complex.I)) ∂μ) +
        (∫⁻ U, ENNReal.ofReal (fDiag i0 (U * gate (-Complex.I))) ∂μ) =
        (∫⁻ U, ENNReal.ofReal (fPair i0 i1 U) ∂μ) +
        ENNReal.ofReal 2 * (∫⁻ U, ENNReal.ofReal (fOff i0 i1 U) ∂μ) := by
      have hlhs :
          (∫⁻ U, ENNReal.ofReal (fDiag i0 (U * gate 1)) ∂μ) +
          (∫⁻ U, ENNReal.ofReal (fDiag i0 (U * gate (-1))) ∂μ) +
          (∫⁻ U, ENNReal.ofReal (fDiag i0 (U * gate Complex.I)) ∂μ) +
          (∫⁻ U, ENNReal.ofReal (fDiag i0 (U * gate (-Complex.I))) ∂μ) =
          ∫⁻ U, ENNReal.ofReal (fDiag i0 (U * gate 1) + fDiag i0 (U * gate (-1)) +
            fDiag i0 (U * gate Complex.I) + fDiag i0 (U * gate (-Complex.I))) ∂μ := by
        have hnn : ∀ ω U, 0 ≤ fDiag i0 (U * gate ω) := fun _ _ => sq_nonneg _
        symm
        calc
          _ = ∫⁻ U, ((ENNReal.ofReal (fDiag i0 (U * gate 1)) +
                ENNReal.ofReal (fDiag i0 (U * gate (-1)))) +
                ENNReal.ofReal (fDiag i0 (U * gate Complex.I))) +
                ENNReal.ofReal (fDiag i0 (U * gate (-Complex.I))) ∂μ := by
              refine lintegral_congr fun U => ?_
              rw [ENNReal.ofReal_add (by positivity) (hnn _ U),
                  ENNReal.ofReal_add (by positivity) (hnn _ U),
                  ENNReal.ofReal_add (hnn _ U) (hnn _ U)]
          _ = _ := by
              have hm12 : Measurable (fun U => ENNReal.ofReal (fDiag i0 (U * gate 1)) +
                  ENNReal.ofReal (fDiag i0 (U * gate (-1)))) :=
                (hg_meas 1).add (hg_meas (-1))
              have hm123 : Measurable (fun U => (ENNReal.ofReal (fDiag i0 (U * gate 1)) +
                  ENNReal.ofReal (fDiag i0 (U * gate (-1)))) +
                  ENNReal.ofReal (fDiag i0 (U * gate Complex.I))) :=
                hm12.add (hg_meas Complex.I)
              rw [lintegral_add_left hm123, lintegral_add_left hm12,
                  lintegral_add_left (hg_meas 1)]
      have hrhs :
          ∫⁻ U, ENNReal.ofReal (fPair i0 i1 U + 2 * fOff i0 i1 U) ∂μ =
          (∫⁻ U, ENNReal.ofReal (fPair i0 i1 U) ∂μ) +
          ENNReal.ofReal 2 * (∫⁻ U, ENNReal.ofReal (fOff i0 i1 U) ∂μ) := by
        have h1 : ∀ U, ENNReal.ofReal (fPair i0 i1 U + 2 * fOff i0 i1 U) =
            ENNReal.ofReal (fPair i0 i1 U) + ENNReal.ofReal 2 * ENNReal.ofReal (fOff i0 i1 U) := by
          intro U
          rw [ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)),
              ENNReal.ofReal_mul (by norm_num)]
        simp_rw [h1]
        have hmP : Measurable (fun U => ENNReal.ofReal (fPair i0 i1 U)) :=
          ENNReal.measurable_ofReal.comp (hfPair_cont i0 i1).measurable
        have hmO : Measurable (fun U => ENNReal.ofReal (fOff i0 i1 U)) :=
          ENNReal.measurable_ofReal.comp (hfOff_cont i0 i1).measurable
        rw [lintegral_add_left hmP, lintegral_const_mul _ hmO]
      rw [hlhs]
      simp_rw [hpt]
      exact hrhs
    rw [lintegral_mul_right_eq hμ (hgate_unit 1 norm_one) hm0,
        lintegral_mul_right_eq hμ (hgate_unit (-1) (by rw [norm_neg, norm_one])) hm0,
        lintegral_mul_right_eq hμ (hgate_unit Complex.I Complex.norm_I) hm0,
        lintegral_mul_right_eq hμ (hgate_unit (-Complex.I) (by rw [norm_neg, Complex.norm_I])) hm0]
      at hsum_lint
    have h0ne : (∫⁻ U, ENNReal.ofReal (fDiag i0 U) ∂μ) ≠ ⊤ := ne_of_lt (hDiag_lt i0)
    have hpne : (∫⁻ U, ENNReal.ofReal (fPair i0 i1 U) ∂μ) ≠ ⊤ := ne_of_lt (hPair_lt i0 i1)
    have h1ne : (∫⁻ U, ENNReal.ofReal (fOff i0 i1 U) ∂μ) ≠ ⊤ := ne_of_lt (hOff_lt i0 i1)
    have htr := congr_arg ENNReal.toReal hsum_lint
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h0ne, h0ne⟩, h0ne⟩) h0ne,
        ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h0ne, h0ne⟩) h0ne,
        ENNReal.toReal_add h0ne h0ne,
        ENNReal.toReal_add hpne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1ne),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at htr
    dsimp [E0, Ep, E1]
    linarith
  -- Equation 2: (d - 1) * Ep = (2 * d - 4) * E0 from trace = 0
  have hEq2 : ((d : ℝ) - 1) * Ep = (2 * (d : ℝ) - 4) * E0 := by
    have htr0 : ∀ U : Mat d, IsUnitary U → ∑ a : Fin d, Complex.re (H U a a) = 0 := by
      intro U hU
      have htr : Matrix.trace (H U) = Matrix.trace D0 := by
        dsimp [H]
        rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, hU.2, mul_one]
      have hre := congr_arg Complex.re htr
      simp only [Matrix.trace, Matrix.diag_apply, D0, Matrix.diagonal_apply_eq, Complex.re_sum,
        Complex.ofReal_re] at hre
      rw [hre]
      dsimp [del, mean]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ hd_ne, sub_self]
    have hpt_ae : (fun U => ∑ a : Fin d, ∑ b ∈ Finset.univ.erase a, ENNReal.ofReal (fPair a b U))
        =ᵐ[μ] (fun U => ENNReal.ofReal (2 * (d : ℝ) - 4) *
          ∑ a : Fin d, ENNReal.ofReal (fDiag a U)) := by
      filter_upwards [isHaarLaw_ae_unitary hμ] with U hU
      let x : Fin d → ℝ := fun a => Complex.re (H U a a)
      have hx0 : ∑ a : Fin d, x a = 0 := htr0 U hU
      have hreal : (∑ a : Fin d, ∑ b ∈ Finset.univ.erase a, (x a + x b) ^ 2) =
          (2 * (d : ℝ) - 4) * ∑ a : Fin d, (x a) ^ 2 := by
        have hinner : ∀ a : Fin d, ∑ b ∈ Finset.univ.erase a, (x a + x b) ^ 2 =
            ((d : ℝ) - 4) * (x a) ^ 2 + ∑ b : Fin d, (x b) ^ 2 := by
          intro a
          have hadd := Finset.add_sum_erase Finset.univ (fun b => (x a + x b) ^ 2) (Finset.mem_univ a)
          have hfull : ∑ b : Fin d, (x a + x b) ^ 2 =
              (d : ℝ) * (x a) ^ 2 + ∑ b : Fin d, (x b) ^ 2 := by
            have hexp : ∀ b : Fin d, (x a + x b) ^ 2 = (x a) ^ 2 + 2 * x a * x b + (x b) ^ 2 :=
              fun b => by ring
            simp_rw [hexp]
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hx0, mul_zero, add_zero]
          rw [hfull] at hadd
          linarith
        simp_rw [hinner]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        ring
      have h2d4 : 0 ≤ 2 * (d : ℝ) - 4 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have hsumL : (∑ a : Fin d, ∑ b ∈ Finset.univ.erase a, ENNReal.ofReal (fPair a b U)) =
          ENNReal.ofReal (∑ a : Fin d, ∑ b ∈ Finset.univ.erase a, (x a + x b) ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => sq_nonneg (x a + x b)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun b _ => sq_nonneg (x a + x b)]
      have hsumR : ENNReal.ofReal (2 * (d : ℝ) - 4) * ∑ a : Fin d, ENNReal.ofReal (fDiag a U) =
          ENNReal.ofReal ((2 * (d : ℝ) - 4) * ∑ a : Fin d, (x a) ^ 2) := by
        rw [ENNReal.ofReal_mul h2d4,
            ENNReal.ofReal_sum_of_nonneg fun a _ => sq_nonneg (x a)]
      rw [hsumL, hsumR, hreal]
    have hlint := lintegral_congr_ae hpt_ae
    have hmPairSum : ∀ a : Fin d,
        Measurable (fun U => ∑ b ∈ Finset.univ.erase a, ENNReal.ofReal (fPair a b U)) :=
      fun a => Finset.measurable_sum _ fun b _ =>
        show Measurable (fun U => ENNReal.ofReal (fPair a b U)) from
          ENNReal.measurable_ofReal.comp (hfPair_cont a b).measurable
    have hmDiag : ∀ a : Fin d, Measurable (fun U => ENNReal.ofReal (fDiag a U)) :=
      fun a => ENNReal.measurable_ofReal.comp (hfDiag_cont a).measurable
    have hmDiagSum : Measurable (fun U => ∑ a : Fin d, ENNReal.ofReal (fDiag a U)) :=
      Finset.measurable_sum _ fun a _ => hmDiag a
    rw [lintegral_finsetSum _ fun a _ => hmPairSum a,
        lintegral_const_mul _ hmDiagSum,
        lintegral_finsetSum _ fun a _ => hmDiag a] at hlint
    have hlint_inner : ∀ a : Fin d,
        (∫⁻ U, ∑ b ∈ Finset.univ.erase a, ENNReal.ofReal (fPair a b U) ∂μ) =
        ∑ b ∈ Finset.univ.erase a, ∫⁻ U, ENNReal.ofReal (fPair a b U) ∂μ :=
      fun a => lintegral_finsetSum _ fun b _ =>
        show Measurable (fun U => ENNReal.ofReal (fPair a b U)) from
          ENNReal.measurable_ofReal.comp (hfPair_cont a b).measurable
    simp_rw [hlint_inner] at hlint
    have hlint2 : (∑ a : Fin d, ∑ b ∈ Finset.univ.erase a,
        ∫⁻ U, ENNReal.ofReal (fPair a b U) ∂μ).toReal =
        (ENNReal.ofReal (2 * (d : ℝ) - 4) *
          ∑ a : Fin d, ∫⁻ U, ENNReal.ofReal (fDiag a U) ∂μ).toReal :=
      congr_arg ENNReal.toReal hlint
    have hL_tr : (∑ a : Fin d, ∑ b ∈ Finset.univ.erase a,
        ∫⁻ U, ENNReal.ofReal (fPair a b U) ∂μ).toReal = (d : ℝ) * ((d : ℝ) - 1) * Ep := by
      rw [ENNReal.toReal_sum fun a _ => ne_of_lt (ENNReal.sum_lt_top.mpr fun b _ => hPair_lt a b)]
      have hinner_tr : ∀ a : Fin d,
          (∑ b ∈ Finset.univ.erase a, ∫⁻ U, ENNReal.ofReal (fPair a b U) ∂μ).toReal =
            ((d : ℝ) - 1) * Ep := by
        intro a
        rw [ENNReal.toReal_sum fun b _ => ne_of_lt (hPair_lt a b)]
        have hcongr : ∑ b ∈ Finset.univ.erase a,
            (∫⁻ U, ENNReal.ofReal (fPair a b U) ∂μ).toReal =
            ∑ _b ∈ Finset.univ.erase a, Ep := by
          refine Finset.sum_congr rfl fun b hb => ?_
          exact hPair_eq a b (Finset.ne_of_mem_erase hb).symm
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d),
            Nat.cast_one]
      simp_rw [hinner_tr]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have h2d4 : 0 ≤ 2 * (d : ℝ) - 4 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hR_tr : (ENNReal.ofReal (2 * (d : ℝ) - 4) *
        ∑ a : Fin d, ∫⁻ U, ENNReal.ofReal (fDiag a U) ∂μ).toReal =
        (2 * (d : ℝ) - 4) * ((d : ℝ) * E0) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h2d4,
          ENNReal.toReal_sum fun a _ => ne_of_lt (hDiag_lt a)]
      simp_rw [hDiag_eq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hL_tr, hR_tr] at hlint2
    nlinarith [hd_pos]
  -- Equation 3: d * E0 + d * (d - 1) * E1 = ∑ m, (del m)^2 from Frobenius norm
  let Sdel : ℝ := ∑ m : Fin d, (del m) ^ 2
  have hEq3 : (d : ℝ) * E0 + (d : ℝ) * ((d : ℝ) - 1) * E1 = Sdel := by
    have hpt_ae : (fun U => (∑ a : Fin d, ENNReal.ofReal (fDiag a U)) +
          ∑ a : Fin d, ∑ b ∈ Finset.univ.erase a, ENNReal.ofReal (fOff a b U))
        =ᵐ[μ] (fun _ => ENNReal.ofReal Sdel) := by
      filter_upwards [isHaarLaw_ae_unitary hμ] with U hU
      have hfrob : (∑ a : Fin d, ∑ b : Fin d, ‖H U a b‖ ^ 2) = Sdel := by
        have htr : Matrix.trace ((H U).conjTranspose * H U) = Matrix.trace (D0 * D0) := by
          rw [hH_ct U]
          dsimp [H]
          have hmid : (U.conjTranspose * D0 * U) * (U.conjTranspose * D0 * U) =
              U.conjTranspose * (D0 * D0) * U := by
            calc
              (U.conjTranspose * D0 * U) * (U.conjTranspose * D0 * U)
                  = U.conjTranspose * D0 * (U * U.conjTranspose) * D0 * U := by
                    simp only [mul_assoc]
              _ = U.conjTranspose * (D0 * D0) * U := by
                    rw [hU.2, mul_one]; simp only [mul_assoc]
          rw [hmid, mul_assoc, Matrix.trace_mul_comm, mul_assoc, hU.2, mul_one]
        have hre := congr_arg Complex.re htr
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          RCLike.star_def, Complex.re_sum, Complex.conj_mul', D0, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply_eq] at hre
        have hreR : (∑ i : Fin d, ((del i : ℂ) * (del i : ℂ)).re) = Sdel := by
          dsimp [Sdel]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Complex.ofReal_mul, Complex.ofReal_re]
          ring
        calc
          ∑ a : Fin d, ∑ b : Fin d, ‖H U a b‖ ^ 2
              = ∑ x : Fin d, ∑ i : Fin d, (((‖H U i x‖ : ℂ) ^ 2).re) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
                rw [← Complex.ofReal_pow, Complex.ofReal_re]
          _ = ∑ i : Fin d, ((del i : ℂ) * (del i : ℂ)).re := hre
          _ = Sdel := hreR
      have hsplit : (∑ a : Fin d, fDiag a U) +
          (∑ a : Fin d, ∑ b ∈ Finset.univ.erase a, fOff a b U) = Sdel := by
        rw [← Finset.sum_add_distrib, ← hfrob]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp [fDiag, fOff]
        rw [← hH_diag_norm U a]
        exact Finset.add_sum_erase Finset.univ (fun b => ‖H U a b‖ ^ 2) (Finset.mem_univ a)
      rw [← hsplit, ENNReal.ofReal_add (Finset.sum_nonneg fun a _ => sq_nonneg _)
          (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _),
          ENNReal.ofReal_sum_of_nonneg fun a _ => sq_nonneg _,
          ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun b _ => sq_nonneg _]
    have hlint := lintegral_congr_ae hpt_ae
    have hmDiag : ∀ a : Fin d, Measurable (fun U => ENNReal.ofReal (fDiag a U)) :=
      fun a => ENNReal.measurable_ofReal.comp (hfDiag_cont a).measurable
    have hmDiagSum : Measurable (fun U => ∑ a : Fin d, ENNReal.ofReal (fDiag a U)) :=
      Finset.measurable_sum _ fun a _ => hmDiag a
    have hmOff : ∀ a b : Fin d, Measurable (fun U => ENNReal.ofReal (fOff a b U)) :=
      fun a b => ENNReal.measurable_ofReal.comp (hfOff_cont a b).measurable
    have hmOffInner : ∀ a : Fin d,
        Measurable (fun U => ∑ b ∈ Finset.univ.erase a, ENNReal.ofReal (fOff a b U)) :=
      fun a => Finset.measurable_sum _ fun b _ => hmOff a b
    rw [lintegral_add_left hmDiagSum,
        lintegral_finsetSum _ fun a _ => hmDiag a,
        lintegral_finsetSum _ fun a _ => hmOffInner a,
        lintegral_const, measure_univ, mul_one] at hlint
    have hlint_off : ∀ a : Fin d,
        (∫⁻ U, ∑ b ∈ Finset.univ.erase a, ENNReal.ofReal (fOff a b U) ∂μ) =
        ∑ b ∈ Finset.univ.erase a, ∫⁻ U, ENNReal.ofReal (fOff a b U) ∂μ :=
      fun a => lintegral_finsetSum _ fun b _ => hmOff a b
    simp_rw [hlint_off] at hlint
    have htr := congr_arg ENNReal.toReal hlint
    have hne1 : (∑ a : Fin d, ∫⁻ U, ENNReal.ofReal (fDiag a U) ∂μ) ≠ ⊤ :=
      ne_of_lt (ENNReal.sum_lt_top.mpr fun a _ => hDiag_lt a)
    have hne2 : (∑ a : Fin d, ∑ b ∈ Finset.univ.erase a,
        ∫⁻ U, ENNReal.ofReal (fOff a b U) ∂μ) ≠ ⊤ :=
      ne_of_lt (ENNReal.sum_lt_top.mpr fun a _ => ENNReal.sum_lt_top.mpr fun b _ => hOff_lt a b)
    rw [ENNReal.toReal_add hne1 hne2,
        ENNReal.toReal_sum fun a _ => ne_of_lt (hDiag_lt a),
        ENNReal.toReal_sum fun a _ => ne_of_lt (ENNReal.sum_lt_top.mpr fun b _ => hOff_lt a b),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun m _ => sq_nonneg _)] at htr
    simp_rw [hDiag_eq] at htr
    have hOff_sum : ∀ a : Fin d,
        (∑ b ∈ Finset.univ.erase a, ∫⁻ U, ENNReal.ofReal (fOff a b U) ∂μ).toReal =
          ((d : ℝ) - 1) * E1 := by
      intro a
      rw [ENNReal.toReal_sum fun b _ => ne_of_lt (hOff_lt a b)]
      have hc : ∑ b ∈ Finset.univ.erase a,
          (∫⁻ U, ENNReal.ofReal (fOff a b U) ∂μ).toReal = ∑ _b ∈ Finset.univ.erase a, E1 := by
        refine Finset.sum_congr rfl fun b hb => hOff_eq a b (Finset.ne_of_mem_erase hb).symm
      rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d),
          Nat.cast_one]
    simp_rw [hOff_sum] at htr
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        nsmul_eq_mul, ← mul_assoc] at htr
    exact htr
  -- Algebraic variance identity Sdel = ∑ lam^2 - (∑ lam)^2 / d
  have hSdel_eq : Sdel = (∑ m : Fin d, (lam m) ^ 2) - (∑ m : Fin d, lam m) ^ 2 / (d : ℝ) := by
    dsimp [Sdel, del, mean]
    have hexp : ∀ m : Fin d, (lam m - (∑ x : Fin d, lam x) / (d : ℝ)) ^ 2 =
        (lam m) ^ 2 - 2 * ((∑ x : Fin d, lam x) / (d : ℝ)) * lam m +
          ((∑ x : Fin d, lam x) / (d : ℝ)) ^ 2 := fun m => by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  -- Solve linear system for E1
  have hdE0 : (d : ℝ) * E0 = ((d : ℝ) - 1) * E1 := by nlinarith [hEq1, hEq2]
  have hE1_val : E1 = Sdel / ((d : ℝ) ^ 2 - 1) := by
    have hsys : ((d : ℝ) ^ 2 - 1) * E1 = Sdel := by nlinarith [hEq3, hdE0]
    rw [← hsys, mul_div_cancel_left₀ E1 hd2_ne]
  -- Relate (drift d) j k to fOff j k a.e.
  have hae_jk : (fun U : Mat d => ENNReal.ofReal (‖(U.conjTranspose * drift d * U) j k‖ ^ 2))
      =ᵐ[μ] (fun U => ENNReal.ofReal (fOff j k U)) := by
    filter_upwards [isHaarLaw_ae_unitary hμ] with U hU
    dsimp [fOff]
    rw [hoff_eq U hU j k hjk]
  rw [lintegral_congr_ae hae_jk, hOff_eq j k hjk, hE1_val, hSdel_eq]

/-! ### Part 3: Critical Spectral Growth Limit (`p = 3/2`) -/

lemma sum_cubes_eq (d : ℕ) :
    (∑ k ∈ Finset.range d, ((k : ℝ) + 1) ^ (3 : ℕ)) = ((d : ℝ) * (d + 1) / 2) ^ (2 : ℕ) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_rpow_three_halves_bounds (d : ℕ) :
    (2 / 5 : ℝ) * (d : ℝ) ^ (5 / 2 : ℝ) ≤ ∑ k ∈ Finset.range d, ((k : ℝ) + 1) ^ (3 / 2 : ℝ) ∧
    (∑ k ∈ Finset.range d, ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) ≤
      (2 / 5 : ℝ) * (d : ℝ) ^ (5 / 2 : ℝ) + (d : ℝ) ^ (3 / 2 : ℝ) := by
  have step : ∀ k : ℕ,
      (k : ℝ) ^ (3 / 2 : ℝ) ≤
        (2 / 5 : ℝ) * ((k : ℝ) + 1) ^ (5 / 2 : ℝ) - (2 / 5 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ) ∧
      (2 / 5 : ℝ) * ((k : ℝ) + 1) ^ (5 / 2 : ℝ) - (2 / 5 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ) ≤
        ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := by
    intro k
    let g : ℝ → ℝ := fun x => (2 / 5 : ℝ) * x ^ (5 / 2 : ℝ)
    let g' : ℝ → ℝ := fun x => x ^ (3 / 2 : ℝ)
    have hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
      intro x
      have hd := (Real.hasDerivAt_rpow_const (x := x) (p := (5 / 2 : ℝ))
        (Or.inr (by norm_num))).const_mul (2 / 5 : ℝ)
      refine hd.congr_deriv ?_
      dsimp [g']
      have hexp : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
      rw [hexp]
      ring
    have hcont : ContinuousOn g (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
      (continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt).continuousOn
    rcases exists_hasDerivAt_eq_slope g g' (by linarith : (k : ℝ) < (k : ℝ) + 1) hcont
        (fun x _ => hderiv x) with ⟨c, hc, hslope⟩
    have hsub : (2 / 5 : ℝ) * ((k : ℝ) + 1) ^ (5 / 2 : ℝ) -
        (2 / 5 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ) = c ^ (3 / 2 : ℝ) := by
      have h1 : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
      rw [h1, div_one] at hslope
      exact hslope.symm
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hc0 : (0 : ℝ) ≤ c := le_trans hk0 (le_of_lt hc.1)
    have hle1 : (k : ℝ) ^ (3 / 2 : ℝ) ≤ c ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hk0 (le_of_lt hc.1) (by norm_num)
    have hle2 : c ^ (3 / 2 : ℝ) ≤ ((k : ℝ) + 1) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hc0 (le_of_lt hc.2) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · induction d with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h2 := (step n).2
      push_cast
      linarith
  · have hlow : ∀ n : ℕ, (∑ k ∈ Finset.range n, (k : ℝ) ^ (3 / 2 : ℝ)) ≤
        (2 / 5 : ℝ) * (n : ℝ) ^ (5 / 2 : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have h1 := (step m).1
        push_cast
        linarith
    have hshift : (∑ k ∈ Finset.range d, ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) + (0 : ℝ) ^ (3 / 2 : ℝ) =
        (∑ k ∈ Finset.range d, (k : ℝ) ^ (3 / 2 : ℝ)) + (d : ℝ) ^ (3 / 2 : ℝ) := by
      induction d with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ (fun k : ℕ => (k : ℝ) ^ (3 / 2 : ℝ)) n]
        push_cast
        linarith
    have h0 : (0 : ℝ) ^ (3 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    linarith [hlow d]

lemma tendsto_haar_rms_scale
    (μ : (d : ℕ) → @Measure (Mat d) (borel (Mat d)))
    (hμ : ∀ d, 0 < d → IsHaarLaw d (μ d)) :
    Tendsto (fun d : ℕ =>
      if h : 2 ≤ d then
        Real.sqrt ((@lintegral (Mat d) (borel (Mat d)) (μ d) (fun U =>
          ENNReal.ofReal (‖(U.conjTranspose * drift d * U)
            ⟨0, lt_of_lt_of_le zero_lt_two h⟩
            ⟨1, lt_of_lt_of_le one_lt_two h⟩‖ ^ 2))).toReal) / (d : ℝ)
      else 0) atTop (𝓝 (3 / 10 : ℝ)) := by
  have hinv : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun d : ℕ =>
      (∑ k ∈ Finset.range d, ((k : ℝ) + 1) ^ (3 : ℕ)) / (d : ℝ) ^ (4 : ℕ))
      atTop (𝓝 (1 / 4 : ℝ)) := by
    have hfun : Tendsto (fun d : ℕ => ((1 + (d : ℝ)⁻¹) / 2) ^ (2 : ℕ)) atTop
        (𝓝 (((1 + 0) / 2 : ℝ) ^ (2 : ℕ))) :=
      (((tendsto_const_nhds.add hinv).div_const 2).pow 2)
    have hval : (((1 + 0) / 2 : ℝ) ^ (2 : ℕ)) = (1 / 4 : ℝ) := by norm_num
    rw [hval] at hfun
    refine hfun.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hd)
    rw [sum_cubes_eq d]
    field_simp
  have hB : Tendsto (fun d : ℕ =>
      (∑ k ∈ Finset.range d, ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) / (d : ℝ) ^ (5 / 2 : ℝ))
      atTop (𝓝 (2 / 5 : ℝ)) := by
    have hupper : Tendsto (fun d : ℕ => (2 / 5 : ℝ) + (d : ℝ)⁻¹) atTop (𝓝 (2 / 5 : ℝ)) := by
      simpa using tendsto_const_nhds.add hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
      have hrp_pos : 0 < (d : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hd_pos _
      exact (le_div_iff₀ hrp_pos).mpr (sum_rpow_three_halves_bounds d).1
    · filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
      have hrp_pos : 0 < (d : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hd_pos _
      rw [div_le_iff₀ hrp_pos]
      have hsplit : (d : ℝ)⁻¹ * (d : ℝ) ^ (5 / 2 : ℝ) = (d : ℝ) ^ (3 / 2 : ℝ) := by
        have hexp : (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 := by norm_num
        rw [hexp, Real.rpow_add hd_pos, Real.rpow_one]
        field_simp [ne_of_gt hd_pos]
      linarith [(sum_rpow_three_halves_bounds d).2]
  have hQ : Tendsto (fun d : ℕ =>
      (((∑ k ∈ Finset.range d, ((k : ℝ) + 1) ^ (3 : ℕ)) / (d : ℝ) ^ (4 : ℕ)) -
        ((∑ k ∈ Finset.range d, ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) / (d : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℕ)) /
        (1 - ((d : ℝ)⁻¹) ^ (2 : ℕ)))
      atTop (𝓝 (9 / 100 : ℝ)) := by
    have hnum := hA.sub (hB.pow 2)
    have hden : Tendsto (fun d : ℕ => 1 - ((d : ℝ)⁻¹) ^ (2 : ℕ)) atTop (𝓝 (1 - 0 ^ (2 : ℕ))) :=
      tendsto_const_nhds.sub (hinv.pow 2)
    have hq := hnum.div hden (by norm_num)
    have hval : ((1 / 4 - (2 / 5) ^ (2 : ℕ)) / (1 - 0 ^ (2 : ℕ)) : ℝ) = 9 / 100 := by norm_num
    rwa [hval] at hq
  have hsqrtQ : Tendsto (fun d : ℕ => Real.sqrt (
      (((∑ k ∈ Finset.range d, ((k : ℝ) + 1) ^ (3 : ℕ)) / (d : ℝ) ^ (4 : ℕ)) -
        ((∑ k ∈ Finset.range d, ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) / (d : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℕ)) /
        (1 - ((d : ℝ)⁻¹) ^ (2 : ℕ))))
      atTop (𝓝 (3 / 10 : ℝ)) := by
    have hs := (Real.continuous_sqrt.tendsto (9 / 100 : ℝ)).comp hQ
    have hval : Real.sqrt (9 / 100 : ℝ) = 3 / 10 := by
      rw [show (9 / 100 : ℝ) = (3 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [hval] at hs
  refine hsqrtQ.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  simp only [dif_pos hd]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hd)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hj_ne_k : (⟨0, lt_of_lt_of_le zero_lt_two hd⟩ : Fin d) ≠
      ⟨1, lt_of_lt_of_le one_lt_two hd⟩ := fun h => zero_ne_one (congr_arg Fin.val h)
  have hint := haar_offDiag_lintegral hd (hμ d (lt_of_lt_of_le zero_lt_two hd)) hj_ne_k
  rw [hint]
  have hsum1 : (∑ m : Fin d, (((m.val + 1 : ℝ) ^ (3 / 2 : ℝ)) ^ 2)) =
      ∑ k ∈ Finset.range d, ((k : ℝ) + 1) ^ (3 : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (((k + 1 : ℝ) ^ (3 / 2 : ℝ)) ^ 2))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    rw [← Real.rpow_natCast (((k : ℝ) + 1) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hk]
    norm_num
  have hsum2 : (∑ m : Fin d, ((m.val + 1 : ℝ) ^ (3 / 2 : ℝ))) =
      ∑ k ∈ Finset.range d, ((k : ℝ) + 1) ^ (3 / 2 : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) d
  have hsqrt_div : ∀ X : ℝ, Real.sqrt X / (d : ℝ) = Real.sqrt (X / (d : ℝ) ^ (2 : ℕ)) := fun X => by
    rw [Real.sqrt_div' X (sq_nonneg (d : ℝ)), Real.sqrt_sq (le_of_lt hd_pos)]
  rw [hsum1, hsum2, hsqrt_div]
  congr 1
  have hrp5 : ((d : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℕ) = (d : ℝ) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((d : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hd_pos)]
    norm_num
  have hdiv_sq : ((∑ k ∈ Finset.range d, ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) /
      (d : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℕ) =
      (∑ k ∈ Finset.range d, ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) / (d : ℝ) ^ (5 : ℕ) := by
    rw [div_pow, hrp5]
  rw [hdiv_sq]
  have hd2_ne : (d : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have h1d_ne : 1 - ((d : ℝ)⁻¹) ^ (2 : ℕ) ≠ 0 := by
    have hlt : ((d : ℝ)⁻¹) ^ (2 : ℕ) < 1 := by
      have h1 : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < d))
      nlinarith [inv_nonneg.mpr (le_of_lt hd_pos)]
    linarith
  field_simp [hd_ne, hd2_ne, h1d_ne]

/-! ### Part 4: Measurability and Deterministic MST Speed-Limit Lower Bounds -/

open Classical in
lemma measurable_minimumWeight (d : ℕ) :
    @Measurable (Mat d) ℝ≥0∞ (borel (Mat d)) _ (minimumWeight (d := d)) := by
  let _ : MeasurableSpace (Mat d) := borel (Mat d)
  have _ : BorelSpace (Mat d) := ⟨rfl⟩
  unfold minimumWeight
  refine Measurable.iInf fun G => ?_
  have hcont : Continuous (fun U : Mat d => treeWeight (U.conjTranspose * drift d * U) G.val) := by
    unfold treeWeight
    refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => ?_
    have hcA : Continuous (fun U : Mat d => U.conjTranspose * drift d * U) :=
      ((continuous_conjTranspose_mat d).mul continuous_const).mul continuous_id
    have hjk : Continuous (fun U : Mat d => ‖(U.conjTranspose * drift d * U) j k‖) :=
      continuous_norm.comp ((continuous_apply k).comp ((continuous_apply j).comp hcA))
    exact continuous_inv.comp (ENNReal.continuous_ofReal.comp hjk)
  exact hcont.measurable

open Classical in
lemma treeWeight_ge_of_bound {d : ℕ} (A : Mat d) (G : SimpleGraph (Fin d))
    (hTree : G.IsTree) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ j k : Fin d, j < k → G.Adj j k → ‖A j k‖ ≤ B) :
    ENNReal.ofReal ((d - 1 : ℕ) / B) ≤ treeWeight A G := by
  let S : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  have hcard : S.card = d - 1 := by
    have hbij : S.card = G.edgeFinset.card := by
      refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
      · intro p hp
        rw [SimpleGraph.mem_edgeFinset]
        exact (Finset.mem_filter.mp hp).2.2
      · rintro ⟨j₁, k₁⟩ hp₁ ⟨j₂, k₂⟩ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2.1
        have h2 := (Finset.mem_filter.mp hp₂).2.1
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact False.elim (lt_asymm h1 h2)
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          change G.Adj u v at he
          rcases lt_trichotomy u v with huv | rfl | hvu
          · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, he⟩, rfl⟩
          · exact False.elim (G.ne_of_adj he rfl)
          · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, he.symm⟩, Sym2.eq_swap⟩
    have htree_card := hTree.card_edgeFinset
    rw [Fintype.card_fin] at htree_card
    omega
  let w : Fin d → Fin d → ℝ≥0∞ := fun j k => (ENNReal.ofReal ‖A j k‖)⁻¹
  have hsum_eq : treeWeight A G = ∑ p ∈ S, w p.1 p.2 := by
    change (∑ j : Fin d, ∑ k ∈ Finset.univ.filter (fun k => j < k ∧ G.Adj j k), w j k) = _
    simp only [S, Finset.sum_filter]
    rw [← Finset.sum_product']
    simp [Finset.univ_product_univ]
  rw [hsum_eq]
  have hterm : ∀ p ∈ S, ENNReal.ofReal B⁻¹ ≤ w p.1 p.2 := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    dsimp [w]
    rw [ENNReal.ofReal_inv_of_pos hB]
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (hbound p.1 p.2 hp'.1 hp'.2))
  calc
    ENNReal.ofReal ((d - 1 : ℕ) / B)
        = (d - 1 : ℕ) • ENNReal.ofReal B⁻¹ := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
              nsmul_eq_mul]
    _ = ∑ _p ∈ S, ENNReal.ofReal B⁻¹ := by rw [Finset.sum_const, hcard]
    _ ≤ ∑ p ∈ S, w p.1 p.2 := Finset.sum_le_sum hterm

lemma minimumWeight_unitary_lower_bound {d : ℕ} (hd : 2 ≤ d) {U : Mat d} (hU : IsUnitary U) :
    ENNReal.ofReal ((d - 1 : ℕ) / (d : ℝ) ^ (5 / 2 : ℝ)) ≤ minimumWeight U := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hd)
  have hB : 0 < (d : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hd_pos _
  refine le_iInf fun G => treeWeight_ge_of_bound _ G.val G.property hB ?_
  intro j k _ _
  rw [Matrix.mul_apply]
  have hstep : ‖∑ c : Fin d, (U.conjTranspose * drift d) j c * U c k‖ ≤
      ∑ _c : Fin d, (d : ℝ) ^ (3 / 2 : ℝ) := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun c _ => ?_)
    have hdrift_jc : (U.conjTranspose * drift d) j c =
        U.conjTranspose j c * (Complex.I * (((c.val + 1 : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) := by
      simp only [drift, Matrix.mul_smul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
        Real.rpow_eq_pow]
      ring
    rw [norm_mul, hdrift_jc]
    have hc1 : ‖U c k‖ ≤ 1 := unitary_entry_norm_le_one hU c k
    have hc2 : ‖U.conjTranspose j c‖ ≤ 1 := by
      rw [Matrix.conjTranspose_apply, RCLike.star_def, RingHomIsometric.norm_map]
      exact unitary_entry_norm_le_one hU c j
    have hc3 : ‖Complex.I * (((c.val + 1 : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)‖ ≤ (d : ℝ) ^ (3 / 2 : ℝ) := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast c.isLt) (by norm_num)
    have hprod1 : ‖U.conjTranspose j c * (Complex.I * (((c.val + 1 : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ))‖ ≤
        (d : ℝ) ^ (3 / 2 : ℝ) := by
      rw [norm_mul]
      nlinarith [norm_nonneg (U.conjTranspose j c), Real.rpow_nonneg (le_of_lt hd_pos) (3 / 2 : ℝ)]
    have h := mul_le_mul hprod1 hc1 (norm_nonneg _) (Real.rpow_nonneg (le_of_lt hd_pos) _)
    linarith
  have hsum_d : (∑ _c : Fin d, (d : ℝ) ^ (3 / 2 : ℝ)) = (d : ℝ) ^ (5 / 2 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hexp : (5 / 2 : ℝ) = 1 + (3 / 2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_add hd_pos, Real.rpow_one]
  exact hsum_d ▸ hstep

/-! ### Part 5: Main Reduction Theorem (`H1 → H2 → H3 → main`) -/

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2611_14091.main := by
  rintro ⟨μ₁, B, hμ₁, hB, hEv₁⟩ ⟨μ₂, b, hμ₂, hb, hEv₂⟩ ⟨μ₃, hμ₃, hCauchy⟩ μ hμ
  -- Step 1: Unify μ with μ₁, μ₂, μ₃ for all d ≥ 1 via uniqueness of IsHaarLaw
  have heq₁ : ∀ d, 0 < d → μ d = μ₁ d := fun d hd => isHaarLaw_unique (hμ d hd) (hμ₁ d hd)
  have heq₂ : ∀ d, 0 < d → μ d = μ₂ d := fun d hd => isHaarLaw_unique (hμ d hd) (hμ₂ d hd)
  have heq₃ : ∀ d, 0 < d → μ d = μ₃ d := fun d hd => isHaarLaw_unique (hμ d hd) (hμ₃ d hd)
  -- Step 2: Deduce eventual finiteness of expectedMinimumWeight d (μ d) from H1
  have hFin : ∀ᶠ d in atTop, expectedMinimumWeight d (μ d) < ⊤ := by
    filter_upwards [hEv₁, eventually_ge_atTop 2] with d hd₁ hd2
    rw [heq₁ d (lt_of_lt_of_le zero_lt_two hd2)]
    exact lt_of_le_of_lt hd₁ ENNReal.ofReal_lt_top
  -- Step 3: Extract real limit β of the unit-variance rescaled MST ratio from H3
  rcases cauchySeq_tendsto_of_complete hCauchy with ⟨β, hβ⟩
  let scale : ℕ → ℝ := fun d =>
    if h : 2 ≤ d then
      Real.sqrt ((@lintegral (Mat d) (borel (Mat d)) (μ d) (fun U =>
        ENNReal.ofReal (‖(U.conjTranspose * drift d * U)
          ⟨0, lt_of_lt_of_le zero_lt_two h⟩
          ⟨1, lt_of_lt_of_le one_lt_two h⟩‖ ^ 2))).toReal) / (d : ℝ)
    else 0
  have hscale : Tendsto scale atTop (𝓝 (3 / 10 : ℝ)) := tendsto_haar_rms_scale μ hμ
  have hscale_pos : ∀ᶠ d in atTop, 0 < scale d :=
    (tendsto_order.mp hscale).1 (1 / 5 : ℝ) (by norm_num) |>
      Eventually.mono <| fun d hd => by linarith
  have hinv_scale : Tendsto (fun d => (scale d)⁻¹) atTop (𝓝 ((3 / 10 : ℝ)⁻¹)) :=
    hscale.inv₀ (by norm_num)
  let ratio : ℕ → ℝ := fun d =>
    if h : 2 ≤ d then
      Real.sqrt ((@lintegral (Mat d) (borel (Mat d)) (μ d) (fun U =>
        ENNReal.ofReal (‖(U.conjTranspose * drift d * U)
          ⟨0, lt_of_lt_of_le zero_lt_two h⟩
          ⟨1, lt_of_lt_of_le one_lt_two h⟩‖ ^ 2))).toReal) *
        Real.sqrt (Real.log (d : ℝ)) / (d : ℝ) *
        (expectedMinimumWeight d (μ d)).toReal
    else 0
  have hratio : Tendsto ratio atTop (𝓝 β) := by
    refine hβ.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with d hd2
    dsimp [ratio]
    rw [dif_pos hd2, dif_pos hd2, heq₃ d (lt_of_lt_of_le zero_lt_two hd2)]
  -- Step 4: Combine (scale d)⁻¹ → 10 / 3 with ratio d → β
  let α : ℝ := (3 / 10 : ℝ)⁻¹ * β
  have hTendsto : Tendsto (fun d : ℕ =>
      Real.sqrt (Real.log (d : ℝ)) * (expectedMinimumWeight d (μ d)).toReal) atTop (𝓝 α) := by
    refine (hinv_scale.mul hratio).congr' ?_
    filter_upwards [eventually_ge_atTop 2, hscale_pos] with d hd2 hspos
    have hsne : scale d ≠ 0 := ne_of_gt hspos
    have hrel : (scale d)⁻¹ * ratio d =
        (scale d)⁻¹ * (scale d * (Real.sqrt (Real.log (d : ℝ)) *
          (expectedMinimumWeight d (μ d)).toReal)) := by
      congr 1
      dsimp [scale, ratio]
      rw [dif_pos hd2, dif_pos hd2]
      ring
    rw [hrel, inv_mul_cancel_left₀ hsne]
  -- Step 5: Prove 0 < α using H2 + eventual finiteness hFin
  have hα_pos : 0 < α := by
    have hlow_ev : ∀ᶠ d : ℕ in atTop,
        b ≤ Real.sqrt (Real.log (d : ℝ)) * (expectedMinimumWeight d (μ d)).toReal := by
      filter_upwards [hEv₂, hFin, eventually_ge_atTop 2] with d hd₂ hfin hd2
      rw [← heq₂ d (lt_of_lt_of_le zero_lt_two hd2)] at hd₂
      have hlog_pos : 0 < Real.log (d : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      have hsqrt_pos : 0 < Real.sqrt (Real.log (d : ℝ)) := Real.sqrt_pos.mpr hlog_pos
      have htr := ENNReal.toReal_mono (ne_of_lt hfin) hd₂
      rw [ENNReal.toReal_ofReal (div_nonneg (le_of_lt hb) (le_of_lt hsqrt_pos))] at htr
      have := (div_le_iff₀ hsqrt_pos).mp htr
      linarith [mul_comm (expectedMinimumWeight d (μ d)).toReal (Real.sqrt (Real.log (d : ℝ)))]
    exact lt_of_lt_of_le hb (ge_of_tendsto hTendsto hlow_ev)
  exact ⟨α, hα_pos, hFin, hTendsto⟩

end

end OMA.R_arxiv_2611_14091_R1
