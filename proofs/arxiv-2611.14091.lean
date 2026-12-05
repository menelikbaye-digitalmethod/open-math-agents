import OMAStatements.S_arxiv_2611_14091

-- Problem: Minimal Control Time of Large Generic Quantum Systems at Critical Spectral Growth
-- Upstream: formal-conjectures statements/arxiv-2611.14091.lean:0 (declaration OMA.S_arxiv_2611_14091.main)
-- Credit: @tmarkovich
-- Proof with limit alpha = 10/3. Off-diagonal rows of the drift matrix are unitarily invariant vectors,
-- so they are compared with complex Gaussian vectors through homogeneous functions. Lower bound: each
-- non-root vertex pays at least its cheapest edge. Upper bound: join each j to its best k < j.

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace MST
open OMA.S_arxiv_2611_14091

noncomputable instance instMS (d : ℕ) : MeasurableSpace (Mat d) := borel (Mat d)
instance instBS (d : ℕ) : BorelSpace (Mat d) := ⟨rfl⟩
instance instSC (d : ℕ) : SecondCountableTopology (Mat d) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℂ))

lemma unitary_mul {d : ℕ} {U V : Mat d} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (U * V) := by
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U, hU.1, Matrix.one_mul, hV.1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV.2, Matrix.one_mul, hU.2]

lemma unitary_star {d : ℕ} {U : Mat d} (hU : IsUnitary U) : IsUnitary U.conjTranspose := by
  refine ⟨?_, ?_⟩ <;> rw [Matrix.conjTranspose_conjTranspose]
  exacts [hU.2, hU.1]

lemma ae_unitary {d : ℕ} {μ : Measure (Mat d)} (h : IsHaarLaw d μ) : ∀ᵐ U ∂μ, IsUnitary U := by
  have := h.1
  have hc : MeasurableSet {U : Mat d | IsUnitary U} := by
    apply IsClosed.measurableSet
    have : {U : Mat d | IsUnitary U} =
      {U : Mat d | U.conjTranspose * U = 1} ∩ {U : Mat d | U * U.conjTranspose = 1} := rfl
    rw [this]
    apply IsClosed.inter <;> refine isClosed_eq ?_ continuous_const <;> fun_prop
  exact (mem_ae_iff_prob_eq_one hc).2 h.2.1

lemma left_inv {d : ℕ} {μ : Measure (Mat d)} (h : IsHaarLaw d μ) {V : Mat d} (hV : IsUnitary V)
    {f : Mat d → ℝ≥0∞} (hf : Measurable f) : ∫⁻ U, f (V * U) ∂μ = ∫⁻ U, f U ∂μ := by
  have hm : Measurable (fun U : Mat d => V * U) := (by fun_prop : Continuous _).measurable
  conv_rhs => rw [← h.2.2 V hV, lintegral_map hf hm]

lemma star_inv {d : ℕ} {μ : Measure (Mat d)} (h : IsHaarLaw d μ)
    {f : Mat d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ U, f U.conjTranspose ∂μ = ∫⁻ U, f U ∂μ := by
  have := h.1
  have hst : Measurable (fun U : Mat d => U.conjTranspose) :=
    (by fun_prop : Continuous _).measurable
  have h1 : ∫⁻ W, ∫⁻ U, f (W.conjTranspose * U) ∂μ ∂μ = ∫⁻ U, f U ∂μ := by
    rw [lintegral_congr_ae (g := fun _ => ∫⁻ U, f U ∂μ)]
    · simp
    · filter_upwards [ae_unitary h] with W hW
      exact left_inv h (unitary_star hW) hf
  rw [← h1, lintegral_lintegral_swap]
  · symm
    rw [lintegral_congr_ae (g := fun _ => ∫⁻ U, f U.conjTranspose ∂μ)]
    · simp
    · filter_upwards [ae_unitary h] with U hU
      have := left_inv h (unitary_star hU) (hf.comp hst)
      simpa [Function.comp_def, Matrix.conjTranspose_mul] using this
  · exact (hf.comp (by fun_prop : Continuous (fun p : Mat d × Mat d => p.1.conjTranspose * p.2)).measurable).aemeasurable

lemma right_inv {d : ℕ} {μ : Measure (Mat d)} (h : IsHaarLaw d μ) {V : Mat d} (hV : IsUnitary V)
    {f : Mat d → ℝ≥0∞} (hf : Measurable f) : ∫⁻ U, f (U * V) ∂μ = ∫⁻ U, f U ∂μ := by
  have hst : Measurable (fun U : Mat d => U.conjTranspose) :=
    (by fun_prop : Continuous _).measurable
  have hm : Measurable (fun U : Mat d => U * V) := (by fun_prop : Continuous _).measurable
  have h0 := star_inv h (hf.comp hm)
  simp only [Function.comp_def] at h0
  rw [← h0, ← star_inv h hf]
  have := left_inv h (unitary_star hV) (hf.comp hst)
  simpa [Function.comp_def, Matrix.conjTranspose_mul] using this

/-- Euclidean norm on `Fin n → ℂ`. -/
noncomputable def nrm {n : ℕ} (z : Fin n → ℂ) : ℝ := Real.sqrt (∑ i, ‖z i‖ ^ 2)

lemma exists_unitary {n : ℕ} (i0 : Fin n) (z : Fin n → ℂ) :
    ∃ V : Mat n, IsUnitary V ∧ z = ((nrm z : ℝ) : ℂ) • (V.mulVec (Pi.single i0 1)) := by
  classical
  by_cases hz : z = 0
  · refine ⟨1, by simp [IsUnitary], ?_⟩
    subst hz
    simp [nrm]
  · let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 z
    have hv0 : v ≠ 0 := by
      intro h; apply hz
      have := congrArg (WithLp.ofLp) h
      simpa [v] using this
    have hnv : ‖v‖ = nrm z := by rw [EuclideanSpace.norm_eq]; rfl
    let w : EuclideanSpace ℂ (Fin n) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hw : ‖w‖ = 1 := by
      simp only [w, norm_smul, Complex.norm_real, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)
    have ho : Orthonormal ℂ (({i0} : Set (Fin n)).domRestrict (fun _ : Fin n => w)) := by
      constructor
      · intro i; exact hw
      · intro i j hij
        exact absurd (Subsingleton.elim i j) hij
    obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
    let V : Mat n := Matrix.of (fun a i => b i a)
    have hV1 : V.conjTranspose * V = 1 := by
      ext i j
      have := orthonormal_iff_ite.1 b.orthonormal i j
      rw [Matrix.mul_apply, Matrix.one_apply, ← this]
      simp [V, PiLp.inner_apply, Matrix.conjTranspose_apply, mul_comm]
    refine ⟨V, ⟨hV1, mul_eq_one_comm.1 hV1⟩, ?_⟩
    funext a
    have h2 : V.mulVec (Pi.single i0 1) a = w a := by
      simp [V, Matrix.mulVec_single, hb i0 rfl]
    have h3 : (nrm z : ℂ) ≠ 0 := by
      rw [← hnv]; exact_mod_cast norm_ne_zero_iff.2 hv0
    rw [Pi.smul_apply, h2]
    simp only [w, v, hnv, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_inv]
    field_simp

/-- unitarily invariant law -/
def Inv {n : ℕ} (ρ : Measure (Fin n → ℂ)) : Prop :=
  ∀ W : Mat n, IsUnitary W → ∀ f : (Fin n → ℂ) → ℝ≥0∞, Measurable f →
    ∫⁻ z, f (W.mulVec z) ∂ρ = ∫⁻ z, f z ∂ρ

lemma transfer {n : ℕ} {μ : Measure (Mat n)} (hμ : IsHaarLaw n μ) (i0 : Fin n)
    {ρ : Measure (Fin n → ℂ)} [IsProbabilityMeasure ρ] (hρ : Inv ρ)
    {f : (Fin n → ℂ) → ℝ≥0∞} (hf : Measurable f) {h : ℝ → ℝ≥0∞} (hh : Measurable h)
    (hom : ∀ c : ℝ, 0 ≤ c → ∀ z, f ((c : ℂ) • z) = h c * f z) :
    ∫⁻ z, f z ∂ρ = (∫⁻ z, h (nrm z) ∂ρ) *
      ∫⁻ W, f (W.conjTranspose.mulVec (Pi.single i0 1)) ∂μ := by
  have := hμ.1
  have hcont : Continuous (fun p : Mat n × (Fin n → ℂ) => p.1.conjTranspose.mulVec p.2) := by
    fun_prop
  have h1 : ∫⁻ W, ∫⁻ z, f (W.conjTranspose.mulVec z) ∂ρ ∂μ = ∫⁻ z, f z ∂ρ := by
    rw [lintegral_congr_ae (g := fun _ => ∫⁻ z, f z ∂ρ)]
    · simp
    · filter_upwards [ae_unitary hμ] with W hW
      exact hρ _ (unitary_star hW) f hf
  have hnm : Measurable (fun z : Fin n → ℂ => nrm z) := by unfold nrm; fun_prop
  have hhn : Measurable (fun z : Fin n → ℂ => h (nrm z)) := hh.comp hnm
  rw [← h1, lintegral_lintegral_swap (f := fun (W : Mat n) (z : Fin n → ℂ) => f (W.conjTranspose.mulVec z))
      (hf.comp hcont.measurable).aemeasurable,
    ← lintegral_mul_const _ hhn]
  congr 1
  funext z
  obtain ⟨V, hV, hz⟩ := exists_unitary i0 z
  have hm : Measurable (fun W : Mat n => f (W.conjTranspose.mulVec (Pi.single i0 1))) :=
    hf.comp (hcont.comp (Continuous.prodMk continuous_id continuous_const)).measurable
  have hm3 : Measurable (fun W : Mat n =>
      f ((V.conjTranspose * W).conjTranspose.mulVec (Pi.single i0 1))) :=
    hm.comp (by fun_prop : Continuous (fun U : Mat n => V.conjTranspose * U)).measurable
  rw [← left_inv hμ (unitary_star hV) hm, ← lintegral_const_mul _ hm3]
  congr 1
  funext W
  conv_lhs => rw [hz]
  rw [Matrix.mulVec_smul, hom (nrm z) (Real.sqrt_nonneg _), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]

lemma transfer2 {n : ℕ} {μ : Measure (Mat n)} (hμ : IsHaarLaw n μ) (i0 : Fin n)
    {ρ γ : Measure (Fin n → ℂ)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure γ]
    (hρ : Inv ρ) (hγ : Inv γ)
    {f : (Fin n → ℂ) → ℝ≥0∞} (hf : Measurable f) {h : ℝ → ℝ≥0∞} (hh : Measurable h)
    (hom : ∀ c : ℝ, 0 ≤ c → ∀ z, f ((c : ℂ) • z) = h c * f z) :
    (∫⁻ z, f z ∂ρ) * ∫⁻ z, h (nrm z) ∂γ = (∫⁻ z, h (nrm z) ∂ρ) * ∫⁻ z, f z ∂γ := by
  rw [transfer hμ i0 hρ hf hh hom, transfer hμ i0 hγ hf hh hom]
  ring

def colOf {n : ℕ} (j : Fin n) (U : Mat n) : Fin n → ℂ := fun i => U i j

lemma cont_col {n : ℕ} (j : Fin n) : Continuous (colOf j) := by
  unfold colOf
  fun_prop

/-- law of a column -/
lemma inv_col {n : ℕ} {μ : Measure (Mat n)} (hμ : IsHaarLaw n μ) (j : Fin n) :
    Inv (μ.map (colOf j)) := by
  intro W hW f hf
  have hm : Measurable (colOf j) := (cont_col j).measurable
  have hm2 : Measurable (fun z : Fin n → ℂ => W.mulVec z) := (by fun_prop : Continuous _).measurable
  have hfm : Measurable (fun U : Mat n => f (colOf j U)) := hf.comp hm
  have hfw : Measurable (fun z => f (W.mulVec z)) := hf.comp hm2
  rw [lintegral_map hfw hm, lintegral_map hf hm, ← left_inv hμ hW hfm]
  rfl


noncomputable def X (l : ℕ) : ℝ := Real.rpow (l + 1 : ℝ) (3 / 2 : ℝ)

noncomputable def Am {d : ℕ} (U : Mat d) : Mat d := U.conjTranspose * drift d * U

lemma drift_apply {d : ℕ} (a b : Fin d) :
    drift d a b = if a = b then Complex.I * (X a : ℂ) else 0 := by
  unfold drift X
  simp [Matrix.diagonal_apply]

lemma drift_star (d : ℕ) : (drift d).conjTranspose = - drift d := by
  ext a b
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply, drift_apply, drift_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

lemma Am_star {d : ℕ} (U : Mat d) : (Am U).conjTranspose = - Am U := by
  unfold Am
  simp [Matrix.conjTranspose_mul, drift_star, Matrix.mul_assoc]

lemma Am_symm {d : ℕ} (U : Mat d) (j k : Fin d) : ‖Am U j k‖ = ‖Am U k j‖ := by
  have := congrFun (congrFun (Am_star U) j) k
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply] at this
  rw [← norm_neg, ← this, norm_star]

/-- block embedding fixing the `j`-th basis vector -/
def emb {m : ℕ} (j : Fin (m + 1)) (W : Mat m) : Mat (m + 1) :=
  Matrix.of (Fin.insertNth (α := fun _ => Fin (m + 1) → ℂ) j
    (Fin.insertNth (α := fun _ => ℂ) j 1 (fun _ => 0))
    (fun a => Fin.insertNth (α := fun _ => ℂ) j 0 (fun b => W a b)))

@[simp] lemma emb_ss {m : ℕ} (j : Fin (m + 1)) (W : Mat m) : emb j W j j = 1 := by
  simp [emb]
@[simp] lemma emb_so {m : ℕ} (j : Fin (m + 1)) (W : Mat m) (b) :
    emb j W j (j.succAbove b) = 0 := by
  simp [emb]
@[simp] lemma emb_os {m : ℕ} (j : Fin (m + 1)) (W : Mat m) (a) :
    emb j W (j.succAbove a) j = 0 := by
  simp [emb]
@[simp] lemma emb_oo {m : ℕ} (j : Fin (m + 1)) (W : Mat m) (a b) :
    emb j W (j.succAbove a) (j.succAbove b) = W a b := by
  simp [emb]

lemma mat_ext {m : ℕ} (j : Fin (m + 1)) {A B : Mat (m + 1)} (h1 : A j j = B j j)
    (h2 : ∀ b, A j (j.succAbove b) = B j (j.succAbove b))
    (h3 : ∀ a, A (j.succAbove a) j = B (j.succAbove a) j)
    (h4 : ∀ a b, A (j.succAbove a) (j.succAbove b) = B (j.succAbove a) (j.succAbove b)) :
    A = B := by
  ext a b
  revert a b
  rw [Fin.forall_iff_succAbove j]
  refine ⟨?_, fun a => ?_⟩
  · rw [Fin.forall_iff_succAbove j]; exact ⟨h1, h2⟩
  · rw [Fin.forall_iff_succAbove j]; exact ⟨h3 a, h4 a⟩

lemma emb_mul {m : ℕ} (j : Fin (m + 1)) (W Y : Mat m) : emb j W * emb j Y = emb j (W * Y) := by
  apply mat_ext j <;> intros <;> simp [Matrix.mul_apply, Fin.sum_univ_succAbove _ j]

lemma emb_one {m : ℕ} (j : Fin (m + 1)) : emb j (1 : Mat m) = 1 := by
  apply mat_ext j <;> intros <;> simp [Matrix.one_apply]

lemma emb_star {m : ℕ} (j : Fin (m + 1)) (W : Mat m) :
    (emb j W).conjTranspose = emb j W.conjTranspose := by
  apply mat_ext j <;> intros <;> simp

lemma emb_unitary {m : ℕ} (j : Fin (m + 1)) {W : Mat m} (h : IsUnitary W) :
    IsUnitary (emb j W) := by
  constructor <;> rw [emb_star, emb_mul]
  · rw [h.1, emb_one]
  · rw [h.2, emb_one]

lemma unitary_transpose {d : ℕ} {W : Mat d} (h : IsUnitary W) : IsUnitary W.transpose := by
  have e : (W.transpose).conjTranspose = (W.conjTranspose).transpose := by ext; simp
  constructor <;> rw [e, ← Matrix.transpose_mul]
  · rw [h.2]; simp
  · rw [h.1]; simp

noncomputable def rowOff {m : ℕ} (j : Fin (m + 1)) (U : Mat (m + 1)) : Fin m → ℂ :=
  fun i => Am U j (j.succAbove i)

lemma cont_Am {d : ℕ} : Continuous (fun U : Mat d => Am U) := by
  unfold Am; fun_prop

lemma cont_row {m : ℕ} (j : Fin (m + 1)) : Continuous (rowOff j) := by
  unfold rowOff Am
  fun_prop

lemma rowOff_mul {m : ℕ} (j : Fin (m + 1)) (U : Mat (m + 1)) (W : Mat m) :
    rowOff j (U * emb j W.transpose) = W.mulVec (rowOff j U) := by
  funext i
  have e : Am (U * emb j W.transpose) = emb j (W.transpose.conjTranspose) *
      (Am U * emb j W.transpose) := by
    unfold Am
    rw [Matrix.conjTranspose_mul, emb_star]
    simp only [Matrix.mul_assoc]
  unfold rowOff
  rw [e, Matrix.mul_apply, Fin.sum_univ_succAbove _ j, Matrix.mul_apply,
    Fin.sum_univ_succAbove _ j]
  simp [Matrix.mulVec, dotProduct, mul_comm]

lemma inv_row {m : ℕ} {μ : Measure (Mat (m + 1))} (hμ : IsHaarLaw (m + 1) μ) (j : Fin (m + 1)) :
    Inv (μ.map (rowOff j)) := by
  intro W hW f hf
  have hm : Measurable (rowOff j) := (cont_row j).measurable
  have hm2 : Measurable (fun z : Fin m → ℂ => W.mulVec z) := (by fun_prop : Continuous _).measurable
  have hfm : Measurable (fun U : Mat (m + 1) => f (rowOff j U)) := hf.comp hm
  have hfw : Measurable (fun z => f (W.mulVec z)) := hf.comp hm2
  rw [lintegral_map hfw hm, lintegral_map hf hm,
    ← right_inv hμ (emb_unitary j (unitary_transpose hW)) hfm]
  simp only [rowOff_mul]

/-- weights of a column -/
noncomputable def pr {d : ℕ} (j : Fin d) (U : Mat d) (l : Fin d) : ℝ := ‖U l j‖ ^ 2

lemma pr_sum {d : ℕ} (j : Fin d) {U : Mat d} (hU : IsUnitary U) : ∑ l, pr j U l = 1 := by
  have h := congrFun (congrFun hU.1 j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ l, pr j U l : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.conjTranspose_apply, mul_comm, pr]
    push_cast
    rw [← Complex.mul_conj']
    simp
  exact_mod_cast h2

lemma Am_diag {d : ℕ} (j : Fin d) (U : Mat d) :
    Am U j j = Complex.I * ((∑ l, pr j U l * X l : ℝ) : ℂ) := by
  unfold Am
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single l]
  · rw [drift_apply, if_pos rfl, Matrix.conjTranspose_apply, pr]
    push_cast
    rw [← Complex.mul_conj']
    simp only [Complex.star_def]
    ring
  · intro b _ hb; rw [drift_apply, if_neg (Ne.symm hb), zero_mul]
  · simp

lemma Am_row_sq {d : ℕ} (j : Fin d) {U : Mat d} (hU : IsUnitary U) :
    ∑ k, ‖Am U j k‖ ^ 2 = ∑ l, pr j U l * X l ^ 2 := by
  have e : Am U * (Am U).conjTranspose = U.conjTranspose * (drift d * (drift d).conjTranspose) * U := by
    unfold Am
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U, hU.2, Matrix.one_mul]
  have h := congrFun (congrFun e j) j
  have h2 : ((∑ k, ‖Am U j k‖ ^ 2 : ℝ) : ℂ) = ((∑ l, pr j U l * X l ^ 2 : ℝ) : ℂ) := by
    have e1 : ((∑ k, ‖Am U j k‖ ^ 2 : ℝ) : ℂ) = (Am U * (Am U).conjTranspose) j j := by
      rw [Matrix.mul_apply]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_apply, ← Complex.mul_conj']
      simp
    have e2 : drift d * (drift d).conjTranspose = Matrix.diagonal (fun l : Fin d => ((X l ^ 2 : ℝ) : ℂ)) := by
      ext a b
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · rw [Matrix.conjTranspose_apply, drift_apply, drift_apply, Matrix.diagonal_apply, if_pos rfl]
        by_cases hab : a = b
        · subst hab
          simp
          ring_nf
          simp
        · rw [if_neg (Ne.symm hab), if_neg hab]; simp
      · intro b _ hb; rw [drift_apply, if_neg (Ne.symm hb), zero_mul]
      · simp
    rw [e1, h, e2, Matrix.mul_assoc, Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply, pr]
    push_cast
    rw [← Complex.mul_conj']
    simp only [Complex.star_def]
    ring
  exact_mod_cast h2

noncomputable def Vv {d : ℕ} (p : Fin d → ℝ) : ℝ :=
  ∑ l, p l * X l ^ 2 - (∑ l, p l * X l) ^ 2

lemma rowOff_sq {m : ℕ} (j : Fin (m + 1)) {U : Mat (m + 1)} (hU : IsUnitary U) :
    ∑ i, ‖rowOff j U i‖ ^ 2 = Vv (pr j U) := by
  have h := Am_row_sq j hU
  rw [Fin.sum_univ_succAbove _ j, Am_diag, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at h
  unfold Vv rowOff
  linarith


noncomputable def den (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)

lemma den_meas : Measurable den := by unfold den; fun_prop

lemma den_pos (z : ℂ) : den z ≠ 0 := by
  unfold den
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  positivity

lemma den_top (z : ℂ) : den z ≠ ⊤ := ENNReal.ofReal_ne_top

noncomputable def nu : Measure ℂ := (volume : Measure ℂ).withDensity den

/-- radial integrals against `nu` -/
lemma nu_radial (f : ℝ → ℝ) (hf : Measurable f) (h0 : ∀ y, 0 < y → 0 ≤ f y)
    {I : ℝ} (hi : IntegrableOn (fun y => y * (f y * Real.exp (-y ^ 2))) (Set.Ioi 0))
    (hI : ∫ y in Set.Ioi (0:ℝ), y * (f y * Real.exp (-y ^ 2)) = I / 2) :
    ∫⁻ z, ENNReal.ofReal (f ‖z‖) ∂nu = ENNReal.ofReal I := by
  unfold nu
  rw [lintegral_withDensity_eq_lintegral_mul _ den_meas (by fun_prop)]
  have e : ∀ᵐ z : ℂ, ((den * fun z : ℂ => ENNReal.ofReal (f ‖z‖) : ℂ → ℝ≥0∞)) z =
      ENNReal.ofReal ((f ‖z‖ * Real.exp (-‖z‖ ^ 2)) / Real.pi) := by
    filter_upwards [(by simp [ae_iff] : ∀ᵐ z : ℂ, z ≠ 0)] with z hz
    simp only [Pi.mul_apply, den]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [lintegral_congr_ae e, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_fun_norm_addHaar (volume : Measure ℂ) (fun y => (f y * Real.exp (-y ^ 2)) / Real.pi)]
    simp only [Complex.finrank_real_complex, smul_eq_mul, Nat.add_one_sub_one, pow_one]
    have : ∀ y : ℝ, y * (f y * Real.exp (-y ^ 2) / Real.pi) =
      (y * (f y * Real.exp (-y ^ 2))) * Real.pi⁻¹ := fun y => by ring
    simp only [this]
    rw [integral_mul_const, hI]
    simp [Measure.real, Complex.volume_ball]
    field_simp
  · rw [integrable_fun_norm_addHaar (volume : Measure ℂ) (f := fun y => (f y * Real.exp (-y ^ 2)) / Real.pi)]
    simp only [Complex.finrank_real_complex, smul_eq_mul, Nat.add_one_sub_one, pow_one]
    have : ∀ y : ℝ, y * (f y * Real.exp (-y ^ 2) / Real.pi) =
      (y * (f y * Real.exp (-y ^ 2))) * Real.pi⁻¹ := fun y => by ring
    simp only [this]
    exact hi.mul_const _
  · filter_upwards [(by simp [ae_iff] : ∀ᵐ z : ℂ, z ≠ 0)] with z hz
    have := h0 ‖z‖ (norm_pos_iff.2 hz)
    simp only [Pi.zero_apply]
    positivity

/-- power moments -/
lemma nu_rpow (q : ℝ) (hq : -2 < q) :
    ∫⁻ z, ENNReal.ofReal (‖z‖ ^ q) ∂nu = ENNReal.ofReal (Real.Gamma ((q + 2) / 2)) := by
  have e : Set.EqOn (fun y : ℝ => y * (y ^ q * Real.exp (-y ^ 2)))
      (fun y => y ^ (q + 1) * Real.exp (- y ^ (2:ℝ))) (Set.Ioi 0) := by
    intro y hy
    have hy : (0:ℝ) < y := hy
    simp only [Real.rpow_add_one hy.ne', Real.rpow_two]
    ring
  refine nu_radial (fun y => y ^ q) (by fun_prop) (fun y hy => by positivity) ?_ ?_
  · rw [integrableOn_congr_fun e measurableSet_Ioi]
    exact integrableOn_rpow_mul_exp_neg_rpow (by linarith) (by norm_num)
  · rw [setIntegral_congr_fun measurableSet_Ioi e,
      integral_rpow_mul_exp_neg_rpow (by norm_num) (by linarith)]
    rw [show q + 1 + 1 = q + 2 by ring]; ring

instance : IsProbabilityMeasure nu := by
  constructor
  have := nu_rpow 0 (by norm_num)
  simpa using this

lemma nu_two : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂nu = 1 := by
  have := nu_rpow 2 (by norm_num)
  rw [show ((2:ℝ) + 2) / 2 = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num)] at this
  simpa using this

lemma nu_four : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂nu = 2 := by
  have := nu_rpow 4 (by norm_num)
  rw [show ((4:ℝ) + 2) / 2 = 1 + 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_add_one (by norm_num), Real.Gamma_one] at this
  norm_num at this
  simpa using this

lemma nu_neg : ∫⁻ z, ‖z‖ₑ⁻¹ ∂nu = ENNReal.ofReal (Real.sqrt Real.pi) := by
  have := nu_rpow (-1) (by norm_num)
  rw [show ((-1:ℝ) + 2) / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at this
  rw [← this]
  apply lintegral_congr_ae
  have h0 : ∀ᵐ z ∂nu, z ≠ 0 :=
    (withDensity_absolutelyContinuous _ _) (by simp [ae_iff] : ∀ᵐ z : ℂ, z ≠ 0)
  filter_upwards [h0] with z hz
  rw [Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos (norm_pos_iff.2 hz), ofReal_norm]

lemma tendsto_exp_sq (c : ℝ) : Tendsto (fun y : ℝ => -((y ^ 2 + c) * Real.exp (-y ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ 1 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h0 : Tendsto (fun x : ℝ => x ^ 0 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h2 : Tendsto (fun y : ℝ => y ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have := ((h1.add (h0.const_mul c)).neg).comp h2
  simp only [mul_zero, add_zero, neg_zero] at this
  refine this.congr fun y => ?_
  simp only [Function.comp_apply]
  ring

lemma nu_excess (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2 - t) ∂nu = ENNReal.ofReal (Real.exp (-t)) := by
  have key := nu_radial (fun y => max (y ^ 2 - t) 0) (by fun_prop) (fun y _ => le_max_right _ _)
    (I := Real.exp (-t))
  have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  have e : Set.EqOn (fun y : ℝ => y * (max (y ^ 2 - t) 0 * Real.exp (-y ^ 2)))
      ((Set.Ioi (Real.sqrt t)).indicator (fun y => y * ((y ^ 2 - t) * Real.exp (-y ^ 2)))) (Set.Ioi 0) := by
    intro y hy
    have hy : (0:ℝ) < y := hy
    by_cases h : Real.sqrt t < y
    · rw [Set.indicator_of_mem (by exact h)]
      have : t < y ^ 2 := (Real.sqrt_lt' hy).1 h
      simp only [max_eq_left (sub_nonneg.2 this.le)]
    · rw [Set.indicator_of_notMem (by exact h)]
      have : y ^ 2 ≤ t := (Real.le_sqrt' hy).1 (not_lt.1 h)
      simp only [max_eq_right (sub_nonpos.2 this), zero_mul, mul_zero]
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => -((y ^ 2 + (1 - t)) * Real.exp (-y ^ 2)))
      (2 * (y * ((y ^ 2 - t) * Real.exp (-y ^ 2)))) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    have h2 := ((h1.add_const (1 - t)).mul (h1.neg.exp)).neg
    refine h2.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hpos : ∀ y ∈ Set.Ioi (Real.sqrt t), 0 ≤ 2 * (y * ((y ^ 2 - t) * Real.exp (-y ^ 2))) := by
    intro y hy
    have h0 : 0 < y := (Real.sqrt_nonneg t).trans_lt hy
    have : t < y ^ 2 := (Real.sqrt_lt' h0).1 hy
    have : 0 ≤ y ^ 2 - t := by linarith
    positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg' (a := Real.sqrt t) (fun y _ => hd y) hpos (tendsto_exp_sq _)
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' (a := Real.sqrt t) (fun y _ => hd y) hpos (tendsto_exp_sq _)
  rw [integral_const_mul, hs] at hval
  have hint2 : IntegrableOn (fun y : ℝ => y * ((y ^ 2 - t) * Real.exp (-y ^ 2))) (Set.Ioi (Real.sqrt t)) := by
    have := hint.const_mul (1/2)
    refine this.congr (ae_of_all _ fun y => ?_)
    ring
  have hsub : Set.Ioi (Real.sqrt t) ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi (Real.sqrt_nonneg t)
  have hk := key ?_ ?_
  · rw [← hk]
    refine lintegral_congr fun z => ?_
    simp [ENNReal.ofReal_max]
  · rw [integrableOn_congr_fun e measurableSet_Ioi]
    exact ((integrable_indicator_iff measurableSet_Ioi).2 hint2).integrableOn
  · rw [setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_self_of_subset_right hsub]
    have : -(-((t + (1 - t)) * Real.exp (-t))) = Real.exp (-t) := by ring
    linarith

lemma nu_small (s : ℝ) (hs0 : 0 ≤ s) :
    nu {z | ‖z‖ ^ 2 ≤ s} = ENNReal.ofReal (1 - Real.exp (-s)) := by
  have hms : MeasurableSet {z : ℂ | ‖z‖ ^ 2 ≤ s} := measurableSet_le (by fun_prop) (by fun_prop)
  have key := nu_radial (fun y => (Set.Iic s).indicator (fun _ => 1) (y ^ 2))
    ((measurable_const.indicator measurableSet_Iic).comp (by fun_prop))
    (fun y _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (I := 1 - Real.exp (-s))
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
  have e : Set.EqOn (fun y : ℝ => y * ((Set.Iic s).indicator (fun _ => 1) (y ^ 2) * Real.exp (-y ^ 2)))
      ((Set.Iic (Real.sqrt s)).indicator (fun y => y * Real.exp (-y ^ 2))) (Set.Ioi 0) := by
    intro y hy
    have hy : (0:ℝ) < y := hy
    by_cases h : y ≤ Real.sqrt s
    · rw [Set.indicator_of_mem (by exact h)]
      have : y ^ 2 ≤ s := (Real.le_sqrt' hy).1 h
      simp [this]
    · rw [Set.indicator_of_notMem (by exact h)]
      have : ¬ y ^ 2 ≤ s := fun h' => h ((Real.le_sqrt' hy).2 h')
      simp [this]
  have hc : Continuous (fun y : ℝ => y * Real.exp (-y ^ 2)) := by fun_prop
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => -(Real.exp (-y ^ 2) / 2)) (y * Real.exp (-y ^ 2)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    refine ((h1.neg.exp).div_const 2).neg.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hset : Set.Ioi 0 ∩ Set.Iic (Real.sqrt s) = Set.Ioc 0 (Real.sqrt s) := Set.Ioi_inter_Iic
  have hk := key ?_ ?_
  · rw [← hk, ← lintegral_indicator_one hms]
    refine lintegral_congr fun z => ?_
    by_cases h : ‖z‖ ^ 2 ≤ s <;> simp [h]
  · rw [integrableOn_congr_fun e measurableSet_Ioi, IntegrableOn, integrable_indicator_iff measurableSet_Iic,
      IntegrableOn, Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, hset]
    exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · rw [setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Iic, hset,
      ← intervalIntegral.integral_of_le (Real.sqrt_nonneg s),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hc.intervalIntegrable _ _), hsq]
    simp
    ring


noncomputable def gam (n : ℕ) : Measure (Fin n → ℂ) := Measure.pi (fun _ => nu)

instance (n : ℕ) : IsProbabilityMeasure (gam n) := by unfold gam; infer_instance

lemma gam_prod {n : ℕ} (S : Finset (Fin n)) (φ : Fin n → ℂ → ℝ≥0∞) (hφ : ∀ i, Measurable (φ i)) :
    ∫⁻ z, ∏ i ∈ S, φ i (z i) ∂(gam n) = ∏ i ∈ S, ∫⁻ z, φ i z ∂nu := by
  have hind : ProbabilityTheory.iIndepFun (fun i (z : Fin n → ℂ) => φ i (z i)) (gam n) :=
    ProbabilityTheory.iIndepFun_pi (fun i => (hφ i).aemeasurable)
  rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun S _ hind
    (fun i => (hφ i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (measurePreserving_eval (fun _ : Fin n => nu) i).lintegral_comp (hφ i)

lemma gam_eval {n : ℕ} (i : Fin n) {φ : ℂ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, φ (z i) ∂(gam n) = ∫⁻ z, φ z ∂nu :=
  (measurePreserving_eval (fun _ : Fin n => nu) i).lintegral_comp hφ

lemma vol_eq (n : ℕ) : (volume : Measure (Fin n → ℂ)) =
    (gam n).withDensity (fun z => ∏ i, (den (z i))⁻¹) := by
  rw [volume_pi]
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have : ∀ z : Fin n → ℂ, (Set.univ.pi s).indicator (fun z => ∏ i, (den (z i))⁻¹) z =
      ∏ i, (s i).indicator (fun w => (den w)⁻¹) (z i) := by
    intro z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_univ_pi, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      rw [Set.indicator_of_notMem hi]
  simp only [this]
  rw [gam_prod Finset.univ (fun i => (s i).indicator (fun w => (den w)⁻¹)) (fun i => den_meas.inv.indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i), nu,
    withDensity_inv_same den_meas (ae_of_all _ den_pos) (ae_of_all _ den_top)]

noncomputable def Den {n : ℕ} (z : Fin n → ℂ) : ℝ≥0∞ := ∏ i, den (z i)

lemma Den_meas {n : ℕ} : Measurable (Den : (Fin n → ℂ) → ℝ≥0∞) := by
  unfold Den
  exact Finset.measurable_fun_prod _ (fun i _ => den_meas.comp (measurable_pi_apply i))

lemma gam_eq (n : ℕ) : gam n = (volume : Measure (Fin n → ℂ)).withDensity Den := by
  have hm : Measurable (fun z : Fin n → ℂ => ∏ i, (den (z i))⁻¹) :=
    Finset.measurable_fun_prod _ (fun i _ => den_meas.inv.comp (measurable_pi_apply i))
  rw [vol_eq, ← withDensity_mul _ hm Den_meas]
  have : ((fun z : Fin n → ℂ => ∏ i, (den (z i))⁻¹) * Den) = 1 := by
    funext z
    simp only [Pi.mul_apply, Den, ← Finset.prod_mul_distrib, Pi.one_apply]
    refine Finset.prod_eq_one fun i _ => ENNReal.inv_mul_cancel (den_pos _) (den_top _)
  rw [this, withDensity_one]

lemma norm_mulVec {n : ℕ} {W : Mat n} (hW : IsUnitary W) (z : Fin n → ℂ) :
    ∑ i, ‖W.mulVec z i‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := by
  have key : ∀ v : Fin n → ℂ, ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = dotProduct (star v) v := by
    intro v
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.conj_mul']
    simp
  have : ((∑ i, ‖W.mulVec z i‖ ^ 2 : ℝ) : ℂ) = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    rw [key, key, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hW.1,
      Matrix.one_mulVec]
  exact_mod_cast this

lemma Den_inv {n : ℕ} {W : Mat n} (hW : IsUnitary W) (z : Fin n → ℂ) : Den (W.mulVec z) = Den z := by
  have key : ∀ v : Fin n → ℂ, Den v = ENNReal.ofReal (Real.exp (-∑ i, ‖v i‖ ^ 2) / Real.pi ^ n) := by
    intro v
    unfold Den den
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity), Finset.prod_div_distrib,
      ← Real.exp_sum, Finset.sum_neg_distrib]
    simp
  rw [key, key, norm_mulVec hW]

lemma gam_inv (n : ℕ) : Inv (gam n) := by
  intro W hW f hf
  let e : (Fin n → ℂ) ≃+ (Fin n → ℂ) :=
    { toFun := fun z => W.mulVec z
      invFun := fun z => W.conjTranspose.mulVec z
      left_inv := fun z => by simp [Matrix.mulVec_mulVec, hW.1]
      right_inv := fun z => by simp [Matrix.mulVec_mulVec, hW.2]
      map_add' := fun x y => Matrix.mulVec_add _ _ _ }
  have hc : Continuous e := (by fun_prop : Continuous (fun z : Fin n → ℂ => W.mulVec z))
  have hc' : Continuous e.symm :=
    (by fun_prop : Continuous (fun z : Fin n → ℂ => W.conjTranspose.mulVec z))
  have hH := e.isAddHaarMeasure_map (volume : Measure (Fin n → ℂ)) hc hc'
  have hs := Measure.isAddLeftInvariant_eq_smul (Measure.map e (volume : Measure (Fin n → ℂ))) volume
  set c := Measure.addHaarScalarFactor (Measure.map e (volume : Measure (Fin n → ℂ))) volume
  have main : ∀ g : (Fin n → ℂ) → ℝ≥0∞, Measurable g →
      ∫⁻ z, g (W.mulVec z) ∂(gam n) = c * ∫⁻ z, g z ∂(gam n) := by
    intro g hg
    have hgD : Measurable (fun z => Den z * g z) := Den_meas.mul hg
    have hgW : Measurable (fun z => g (W.mulVec z)) := hg.comp hc.measurable
    rw [gam_eq, lintegral_withDensity_eq_lintegral_mul _ Den_meas hgW,
      lintegral_withDensity_eq_lintegral_mul _ Den_meas hg]
    have h1 : ∫⁻ z, (Den * fun z => g (W.mulVec z) : (Fin n → ℂ) → ℝ≥0∞) z ∂volume =
        ∫⁻ z, Den z * g z ∂(Measure.map e (volume : Measure (Fin n → ℂ))) := by
      rw [lintegral_map hgD hc.measurable]
      refine lintegral_congr fun z => ?_
      rw [Pi.mul_apply, ← Den_inv hW]
      rfl
    rw [h1, hs, lintegral_smul_measure]
    rfl
  have h1 := main (fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at h1
  rw [main f hf, ← h1, one_mul]

/-- maximal modulus over `S` -/
noncomputable def Mx {n : ℕ} (S : Finset (Fin n)) (z : Fin n → ℂ) : ℝ≥0∞ := ⨆ i : S, ‖z i‖ₑ

lemma Mx_meas {n : ℕ} (S : Finset (Fin n)) : Measurable (Mx S) := by
  unfold Mx
  exact Measurable.iSup fun i => by fun_prop

lemma Mx_le {n : ℕ} {S : Finset (Fin n)} {z : Fin n → ℂ} {i : Fin n} (hi : i ∈ S) :
    ‖z i‖ₑ ≤ Mx S z := le_iSup (fun i : S => ‖z i‖ₑ) ⟨i, hi⟩

lemma Mx_top {n : ℕ} (S : Finset (Fin n)) (z : Fin n → ℂ) : Mx S z ≠ ⊤ := by
  unfold Mx
  refine ((iSup_le fun i : S => Finset.single_le_sum (f := fun i => ‖z i‖ₑ)
    (fun _ _ => zero_le) (Finset.mem_univ i.1)).trans_lt ?_).ne
  exact ENNReal.sum_lt_top.2 fun i _ => enorm_lt_top

lemma Mx_smul {n : ℕ} (S : Finset (Fin n)) (c : ℝ) (hc : 0 ≤ c) (z : Fin n → ℂ) :
    Mx S ((c : ℂ) • z) = ENNReal.ofReal c * Mx S z := by
  unfold Mx
  rw [ENNReal.mul_iSup]
  congr 1
  funext i
  rw [Pi.smul_apply, enorm_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc]

lemma gam_max {n : ℕ} (hn : 0 < n) :
    ∫⁻ z, (Mx Finset.univ z) ^ 2 ∂(gam n) ≤ ENNReal.ofReal (Real.log n + 1) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hb : ∀ z : Fin n → ℂ, (Mx Finset.univ z) ^ 2 ≤ ENNReal.ofReal (Real.log n) +
      ∑ i, ENNReal.ofReal (‖z i‖ ^ 2 - Real.log n) := by
    intro z
    have hne : Nonempty ((Finset.univ : Finset (Fin n)) : Type) := ⟨⟨⟨0, hn⟩, Finset.mem_univ _⟩⟩
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : (Finset.univ : Finset (Fin n)) => ‖z i‖ₑ)
    have : Mx Finset.univ z = ‖z i‖ₑ := hi.symm
    rw [this]
    refine le_trans ?_ (add_le_add_right (Finset.single_le_sum
      (f := fun i => ENNReal.ofReal (‖z i‖ ^ 2 - Real.log n)) (fun _ _ => zero_le) (Finset.mem_univ i.1)) _)
    refine le_trans ?_ ENNReal.ofReal_add_le
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    linarith
  refine (lintegral_mono hb).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_finsetSum _ (fun i _ => by fun_prop)]
  have : ∀ i : Fin n, ∫⁻ z, ENNReal.ofReal (‖z i‖ ^ 2 - Real.log n) ∂(gam n) =
      ENNReal.ofReal (Real.exp (-Real.log n)) := fun i => by
    rw [← nu_excess _ hL]
    exact gam_eval i (φ := fun w => ENNReal.ofReal (‖w‖ ^ 2 - Real.log n)) (by fun_prop)
  simp only [this, lintegral_const, measure_univ, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Real.exp_neg, Real.exp_log (by linarith), ENNReal.ofReal_add hL zero_le_one,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by linarith), mul_inv_cancel₀ (by linarith)]

lemma gam_inv_max {n : ℕ} (S : Finset (Fin n)) (i0 : Fin n) (hi0 : i0 ∈ S) {s : ℝ} (hs : 0 < s) :
    ∫⁻ z, (Mx S z)⁻¹ ∂(gam n) ≤ ENNReal.ofReal (1 / Real.sqrt s) +
      ENNReal.ofReal (Real.sqrt Real.pi) * ENNReal.ofReal (1 - Real.exp (-s)) ^ (S.card - 1) := by
  classical
  have hms : MeasurableSet {z : ℂ | ‖z‖ ^ 2 ≤ s} := measurableSet_le (by fun_prop) (by fun_prop)
  let φ : Fin n → ℂ → ℝ≥0∞ := fun i => if i = i0 then (fun w => ‖w‖ₑ⁻¹) else
    {z : ℂ | ‖z‖ ^ 2 ≤ s}.indicator 1
  have hφ : ∀ i, Measurable (φ i) := by
    intro i
    by_cases h : i = i0
    · simp only [φ, h, if_true]; fun_prop
    · simp only [φ, h, if_false]; exact measurable_one.indicator hms
  have hb : ∀ z : Fin n → ℂ, (Mx S z)⁻¹ ≤ ENNReal.ofReal (1 / Real.sqrt s) + ∏ i ∈ S, φ i (z i) := by
    intro z
    by_cases h : ∀ i ∈ S, ‖z i‖ ^ 2 ≤ s
    · refine le_trans ?_ le_add_self
      rw [← Finset.mul_prod_erase S _ hi0, Finset.prod_eq_one, mul_one]
      · simp only [φ, if_true]
        exact ENNReal.inv_le_inv.2 (Mx_le hi0)
      · intro i hi
        have := h i (Finset.mem_of_mem_erase hi)
        simp [φ, Finset.ne_of_mem_erase hi, this]
    · push Not at h
      obtain ⟨i, hi, hlt⟩ := h
      refine le_trans ?_ le_self_add
      rw [one_div, ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 hs)]
      refine ENNReal.inv_le_inv.2 (le_trans ?_ (Mx_le hi))
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, hlt.le⟩
  refine (lintegral_mono hb).trans ?_
  rw [lintegral_add_left measurable_const, gam_prod S φ hφ, lintegral_const, measure_univ, mul_one,
    ← Finset.mul_prod_erase S _ hi0]
  gcongr
  · simp only [φ, if_true]; exact nu_neg.le
  · rw [← Finset.card_erase_of_mem hi0]
    refine (Finset.prod_le_pow_card _ _ (ENNReal.ofReal (1 - Real.exp (-s))) fun i hi => ?_)
    simp only [φ, Finset.ne_of_mem_erase hi, if_false]
    rw [lintegral_indicator_one hms, nu_small s hs.le]

lemma gam_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ∫⁻ z, ‖z a‖ₑ⁻¹ * ‖z b‖ₑ⁻¹ ∂(gam n) = ENNReal.ofReal Real.pi := by
  classical
  have := gam_prod {a, b} (fun _ w => ‖w‖ₑ⁻¹) (fun _ => by fun_prop)
  simp only [Finset.prod_pair hab, nu_neg] at this
  rw [this, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt Real.pi_pos.le]

lemma gam_sq (n : ℕ) : ∫⁻ z, ENNReal.ofReal (nrm z ^ 2) ∂(gam n) = n := by
  have : ∀ z : Fin n → ℂ, ENNReal.ofReal (nrm z ^ 2) = ∑ i, ENNReal.ofReal (‖z i‖ ^ 2) := by
    intro z
    rw [nrm, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  simp only [this]
  rw [lintegral_finsetSum _ (fun i _ => by fun_prop)]
  have : ∀ i : Fin n, ∫⁻ z, ENNReal.ofReal (‖z i‖ ^ 2) ∂(gam n) = 1 := fun i => by
    rw [← nu_two]
    exact gam_eval i (φ := fun w => ENNReal.ofReal (‖w‖ ^ 2)) (by fun_prop)
  rw [Finset.sum_congr rfl fun i _ => this i]
  simp


lemma nu_memLp (w : ℝ) : MemLp (fun y : ℂ => ‖y‖ ^ 2 * w) 2 nu := by
  have hm : AEStronglyMeasurable (fun y : ℂ => ‖y‖ ^ 2 * w) nu := by fun_prop
  rw [memLp_two_iff_integrable_sq hm]
  have : Integrable (fun y : ℂ => ‖y‖ ^ 4) nu := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity), nu_four]
    exact ENNReal.ofNat_lt_top
  refine (this.mul_const (w ^ 2)).congr (ae_of_all _ fun y => ?_)
  ring

lemma nu_int2 : ∫ y, ‖y‖ ^ 2 ∂nu = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => by positivity) (by fun_prop), nu_two]
  simp

lemma nu_int4 : ∫ y, ‖y‖ ^ 4 ∂nu = 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => by positivity) (by fun_prop), nu_four]
  simp

lemma nu_var (w : ℝ) : ProbabilityTheory.variance (fun y : ℂ => ‖y‖ ^ 2 * w) nu = w ^ 2 := by
  rw [ProbabilityTheory.variance_eq_sub (nu_memLp w)]
  have : ((fun y : ℂ => ‖y‖ ^ 2 * w) ^ 2) = fun y => ‖y‖ ^ 4 * w ^ 2 := by
    funext y; simp only [Pi.pow_apply]; ring
  rw [this, integral_mul_const, integral_mul_const, nu_int2, nu_int4]
  ring

lemma gam_four {n : ℕ} (w : Fin n → ℝ) (hw : ∑ i, w i = 0) :
    ∫⁻ z, ENNReal.ofReal ((∑ i, ‖z i‖ ^ 2 * w i) ^ 2) ∂(gam n) = ENNReal.ofReal (∑ i, w i ^ 2) := by
  have hmp := fun i => measurePreserving_eval (fun _ : Fin n => nu) i
  have hL : ∀ i, MemLp (fun z : Fin n → ℂ => ‖z i‖ ^ 2 * w i) 2 (gam n) := fun i =>
    (nu_memLp (w i)).comp_measurePreserving (hmp i)
  have hv := ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin n => nu)
    (X := fun i y => ‖y‖ ^ 2 * w i) (fun i => nu_memLp (w i))
  simp only [nu_var] at hv
  have hsum : MemLp (∑ i, fun z : Fin n → ℂ => ‖z i‖ ^ 2 * w i) 2 (gam n) :=
    memLp_finsetSum' _ fun i _ => hL i
  have hfun : (∑ i, fun z : Fin n → ℂ => ‖z i‖ ^ 2 * w i) = fun z => ∑ i, ‖z i‖ ^ 2 * w i := by
    funext z; simp
  have hmean : ∫ z, (∑ i, fun z : Fin n → ℂ => ‖z i‖ ^ 2 * w i) z ∂(gam n) = 0 := by
    rw [hfun, integral_finsetSum _ (fun i _ => (hL i).integrable (by norm_num))]
    have : ∀ i : Fin n, ∫ z, ‖z i‖ ^ 2 * w i ∂(gam n) = w i := by
      intro i
      rw [integral_mul_const]
      have h2 := integral_map (μ := gam n) (hmp i).measurable.aemeasurable
        (f := fun y : ℂ => ‖y‖ ^ 2) (by fun_prop)
      have h3 : Measure.map (Function.eval i) (gam n) = nu := (hmp i).map_eq
      rw [h3, nu_int2] at h2
      have h4 : ∫ z, ‖z i‖ ^ 2 ∂(gam n) = 1 := h2.symm
      rw [h4, one_mul]
    simp only [this, hw]
  have hv2 := ProbabilityTheory.variance_eq_sub hsum
  rw [show ProbabilityTheory.variance (∑ i, fun z : Fin n → ℂ => ‖z i‖ ^ 2 * w i) (gam n) = ∑ i, w i ^ 2 from hv, hmean, hfun] at hv2
  rw [hv2]
  simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  rw [ofReal_integral_eq_lintegral_ofReal]
  · rw [hfun] at hsum; exact hsum.integrable_sq
  · exact ae_of_all _ fun z => sq_nonneg _

/-- Jensen for `1/sqrt` -/
lemma jensen_sqrt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : Ω → ℝ} (hN : Measurable N) (hN0 : ∀ ω, 0 ≤ N ω) {c : ℝ} (hc : 0 < c)
    (h : ∫⁻ ω, ENNReal.ofReal (N ω) ∂P ≤ ENNReal.ofReal c) :
    ENNReal.ofReal (1 / Real.sqrt c) ≤ ∫⁻ ω, (ENNReal.ofReal (Real.sqrt (N ω)))⁻¹ ∂P := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hss : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  set a := Real.sqrt c with ha
  have hk : 0 ≤ 1 / (2 * a ^ 3) := by positivity
  have hb : ∀ ω, ENNReal.ofReal (3 / (2 * a)) ≤ (ENNReal.ofReal (Real.sqrt (N ω)))⁻¹ +
      ENNReal.ofReal (1 / (2 * a ^ 3)) * ENNReal.ofReal (N ω) := by
    intro ω
    rcases (hN0 ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · have hb : 0 < Real.sqrt (N ω) := Real.sqrt_pos.2 h0
      have hbb : Real.sqrt (N ω) ^ 2 = N ω := Real.sq_sqrt h0.le
      set b := Real.sqrt (N ω)
      rw [← ENNReal.ofReal_inv_of_pos hb, ← ENNReal.ofReal_mul hk,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [← hbb]
      have : b⁻¹ + 1 / (2 * a ^ 3) * b ^ 2 - 3 / (2 * a) = (b - a) ^ 2 * (b + 2 * a) / (2 * a ^ 3 * b) := by
        field_simp; ring
      have h2 : 0 ≤ (b - a) ^ 2 * (b + 2 * a) / (2 * a ^ 3 * b) := by positivity
      linarith
  have h1 := lintegral_mono (μ := P) hb
  rw [lintegral_const, measure_univ, mul_one, lintegral_add_right _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop)] at h1
  have h2 : ENNReal.ofReal (1 / (2 * a ^ 3)) * ∫⁻ ω, ENNReal.ofReal (N ω) ∂P ≤
      ENNReal.ofReal (1 / (2 * a)) := by
    refine (mul_le_mul_right h _).trans ?_
    rw [← ENNReal.ofReal_mul hk, ← hss]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    field_simp
  have h3 := h1.trans (add_le_add_right h2 _)
  rw [show 3 / (2 * a) = 1 / a + 1 / (2 * a) by field_simp; norm_num,
    ENNReal.ofReal_add (by positivity) (by positivity)] at h3
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3

/-- Jensen for `1/x` -/
lemma jensen_inv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : Ω → ℝ} (hN : Measurable N) (hN0 : ∀ ω, 0 ≤ N ω) {c : ℝ} (hc : 0 < c)
    (h : ∫⁻ ω, ENNReal.ofReal (N ω) ∂P ≤ ENNReal.ofReal c) :
    ENNReal.ofReal (1 / c) ≤ ∫⁻ ω, (ENNReal.ofReal (N ω))⁻¹ ∂P := by
  have hk : 0 ≤ 1 / (c ^ 2) := by positivity
  have hb : ∀ ω, ENNReal.ofReal (2 / c) ≤ (ENNReal.ofReal (N ω))⁻¹ +
      ENNReal.ofReal (1 / c ^ 2) * ENNReal.ofReal (N ω) := by
    intro ω
    rcases (hN0 ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · set b := N ω
      rw [← ENNReal.ofReal_inv_of_pos h0, ← ENNReal.ofReal_mul hk,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have : b⁻¹ + 1 / c ^ 2 * b - 2 / c = (b - c) ^ 2 / (c ^ 2 * b) := by
        field_simp; ring
      have h2 : 0 ≤ (b - c) ^ 2 / (c ^ 2 * b) := by positivity
      linarith
  have h1 := lintegral_mono (μ := P) hb
  rw [lintegral_const, measure_univ, mul_one, lintegral_add_right _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop)] at h1
  have h2 : ENNReal.ofReal (1 / c ^ 2) * ∫⁻ ω, ENNReal.ofReal (N ω) ∂P ≤
      ENNReal.ofReal (1 / c) := by
    refine (mul_le_mul_right h _).trans ?_
    rw [← ENNReal.ofReal_mul hk]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    field_simp
  have h3 := h1.trans (add_le_add_right h2 _)
  rw [show 2 / c = 1 / c + 1 / c by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)] at h3
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3

/-- second moment lower bound -/
lemma jensen_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : Ω → ℝ} (hN : Measurable N) (hN0 : ∀ ω, 0 ≤ N ω) {c : ℝ} (hc : 0 < c)
    (h : ∫⁻ ω, ENNReal.ofReal (N ω) ∂P = ENNReal.ofReal c) :
    ENNReal.ofReal (c ^ 2) ≤ ∫⁻ ω, ENNReal.ofReal (N ω ^ 2) ∂P := by
  have hb : ∀ ω, ENNReal.ofReal (2 * c) * ENNReal.ofReal (N ω) ≤
      ENNReal.ofReal (N ω ^ 2) + ENNReal.ofReal (c ^ 2) := by
    intro ω
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (N ω - c)]
  have h1 := lintegral_mono (μ := P) hb
  rw [lintegral_const_mul _ (by fun_prop), h, lintegral_add_right _ measurable_const, lintegral_const,
    measure_univ, mul_one, ← ENNReal.ofReal_mul (by positivity),
    show 2 * c * c = c ^ 2 + c ^ 2 by ring, ENNReal.ofReal_add (by positivity) (by positivity)] at h1
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1


lemma nrm_meas {n : ℕ} : Measurable (fun z : Fin n → ℂ => nrm z) := by unfold nrm; fun_prop

lemma nrm_sq {n : ℕ} (z : Fin n → ℂ) : nrm z ^ 2 = ∑ i, ‖z i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)

lemma nrm_col {d : ℕ} (j : Fin d) {U : Mat d} (hU : IsUnitary U) : nrm (colOf j U) = 1 := by
  have : ∑ i, ‖colOf j U i‖ ^ 2 = 1 := pr_sum j hU
  rw [nrm, this, Real.sqrt_one]

lemma nrm_row {m : ℕ} (j : Fin (m + 1)) {U : Mat (m + 1)} (hU : IsUnitary U) :
    nrm (rowOff j U) = Real.sqrt (Vv (pr j U)) := by
  rw [nrm, rowOff_sq j hU]

lemma col_transfer {d : ℕ} {μ : Measure (Mat d)} (hμ : IsHaarLaw d μ) (j : Fin d)
    {f : (Fin d → ℂ) → ℝ≥0∞} (hf : Measurable f) {h : ℝ → ℝ≥0∞} (hh : Measurable h)
    (hom : ∀ c : ℝ, 0 ≤ c → ∀ z, f ((c : ℂ) • z) = h c * f z) :
    (∫⁻ U, f (colOf j U) ∂μ) * ∫⁻ z, h (nrm z) ∂(gam d) = h 1 * ∫⁻ z, f z ∂(gam d) := by
  have := hμ.1
  have hm : Measurable (colOf j) := (cont_col j).measurable
  have hP : IsProbabilityMeasure (μ.map (colOf j)) := Measure.isProbabilityMeasure_map hm.aemeasurable
  have key := transfer2 hμ j (inv_col hμ j) (gam_inv d) hf hh hom
  have hhn : Measurable (fun z : Fin d → ℂ => h (nrm z)) := hh.comp nrm_meas
  rw [lintegral_map hf hm, lintegral_map hhn hm] at key
  rw [key]
  congr 1
  rw [lintegral_congr_ae (g := fun _ => h 1)]
  · simp
  · filter_upwards [ae_unitary hμ] with U hU
    rw [nrm_col j hU]

lemma row_transfer {m : ℕ} (hm0 : 0 < m) {μ : Measure (Mat (m + 1))} (hμ : IsHaarLaw (m + 1) μ)
    {μ' : Measure (Mat m)} (hμ' : IsHaarLaw m μ') (j : Fin (m + 1))
    {f : (Fin m → ℂ) → ℝ≥0∞} (hf : Measurable f) {h : ℝ → ℝ≥0∞} (hh : Measurable h)
    (hom : ∀ c : ℝ, 0 ≤ c → ∀ z, f ((c : ℂ) • z) = h c * f z) :
    (∫⁻ U, f (rowOff j U) ∂μ) * ∫⁻ z, h (nrm z) ∂(gam m) =
      (∫⁻ U, h (Real.sqrt (Vv (pr j U))) ∂μ) * ∫⁻ z, f z ∂(gam m) := by
  have := hμ.1
  have hm : Measurable (rowOff j) := (cont_row j).measurable
  have hP : IsProbabilityMeasure (μ.map (rowOff j)) := Measure.isProbabilityMeasure_map hm.aemeasurable
  have key := transfer2 hμ' ⟨0, hm0⟩ (inv_row hμ j) (gam_inv m) hf hh hom
  have hhn : Measurable (fun z : Fin m → ℂ => h (nrm z)) := hh.comp nrm_meas
  rw [lintegral_map hf hm, lintegral_map hhn hm] at key
  rw [key]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_unitary hμ] with U hU
  rw [nrm_row j hU]

lemma pr_meas {d : ℕ} (j l : Fin d) : Measurable (fun U : Mat d => pr j U l) := by
  have : Continuous (fun U : Mat d => pr j U l) := by unfold pr; fun_prop
  exact this.measurable

lemma smul_norm_sq {d : ℕ} (c : ℝ) (z : Fin d → ℂ) (i : Fin d) :
    ‖((c : ℂ) • z) i‖ ^ 2 = c ^ 2 * ‖z i‖ ^ 2 := by
  rw [Pi.smul_apply, norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

lemma col_mean {d : ℕ} {μ : Measure (Mat d)} (hμ : IsHaarLaw d μ) (j l : Fin d) :
    ∫⁻ U, ENNReal.ofReal (pr j U l) ∂μ = ENNReal.ofReal (1 / d) := by
  have hd : 0 < d := j.pos
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have key := col_transfer hμ j (f := fun z => ENNReal.ofReal (‖z l‖ ^ 2)) (by fun_prop)
    (h := fun c => ENNReal.ofReal (c ^ 2)) (by fun_prop) (fun c hc z => by
      rw [smul_norm_sq, ENNReal.ofReal_mul (by positivity)])
  rw [gam_sq] at key
  have h1 : ∫⁻ z : Fin d → ℂ, ENNReal.ofReal (‖z l‖ ^ 2) ∂(gam d) = 1 := by
    rw [← nu_two]
    exact gam_eval l (φ := fun w => ENNReal.ofReal (‖w‖ ^ 2)) (by fun_prop)
  rw [h1, one_pow, ENNReal.ofReal_one, mul_one] at key
  rw [one_div, ENNReal.ofReal_inv_of_pos hd', ENNReal.ofReal_natCast]
  exact ENNReal.eq_inv_of_mul_eq_one_left key

lemma col_var {d : ℕ} {μ : Measure (Mat d)} (hμ : IsHaarLaw d μ) (j : Fin d) (w : Fin d → ℝ)
    (hw : ∑ i, w i = 0) :
    ∫⁻ U, ENNReal.ofReal ((∑ l, pr j U l * w l) ^ 2) ∂μ ≤ ENNReal.ofReal ((∑ l, w l ^ 2) / d ^ 2) := by
  have hd : 0 < d := j.pos
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have key := col_transfer hμ j (f := fun z => ENNReal.ofReal ((∑ i, ‖z i‖ ^ 2 * w i) ^ 2)) (by fun_prop)
    (h := fun c => ENNReal.ofReal ((c ^ 2) ^ 2)) (by fun_prop) (fun c hc z => by
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, Finset.mul_sum]
      simp only [smul_norm_sq, mul_assoc])
  rw [gam_four w hw] at key
  have h2 := jensen_sq (gam d) (N := fun z => nrm z ^ 2) (nrm_meas.pow_const 2) (fun z => sq_nonneg _)
    hd' (by rw [gam_sq, ENNReal.ofReal_natCast])
  rw [one_pow, one_pow, ENNReal.ofReal_one, one_mul] at key
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le
    (Or.inl (by simpa using hd.ne')) (Or.inl ENNReal.ofReal_ne_top), ← key]
  exact mul_le_mul_right h2 _

lemma enorm_smul_inv {d : ℕ} (c : ℝ) (hc : 0 ≤ c) (z : Fin d → ℂ) (i : Fin d) :
    ‖((c : ℂ) • z) i‖ₑ⁻¹ = (ENNReal.ofReal c)⁻¹ * ‖z i‖ₑ⁻¹ := by
  rw [Pi.smul_apply, enorm_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc,
    ENNReal.mul_inv (Or.inr enorm_ne_top) (Or.inl ENNReal.ofReal_ne_top)]

lemma col_pair {d : ℕ} {μ : Measure (Mat d)} (hμ : IsHaarLaw d μ) (j : Fin d) {a b : Fin d}
    (hab : a ≠ b) :
    ∫⁻ U : Mat d, ‖U a j‖ₑ⁻¹ * ‖U b j‖ₑ⁻¹ ∂μ ≤ ENNReal.ofReal (d * Real.pi) := by
  have hd : 0 < d := j.pos
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have key := col_transfer hμ j (f := fun z => ‖z a‖ₑ⁻¹ * ‖z b‖ₑ⁻¹) (by fun_prop)
    (h := fun c => (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c)⁻¹) (by fun_prop) (fun c hc z => by
      rw [enorm_smul_inv c hc, enorm_smul_inv c hc]; ring)
  have h2 := jensen_inv (gam d) (N := fun z => nrm z ^ 2) (nrm_meas.pow_const 2) (fun z => sq_nonneg _)
    hd' (by rw [gam_sq, ENNReal.ofReal_natCast])
  have h3 : ∀ z : Fin d → ℂ, (ENNReal.ofReal (nrm z))⁻¹ * (ENNReal.ofReal (nrm z))⁻¹ =
      (ENNReal.ofReal (nrm z ^ 2))⁻¹ := by
    intro z
    have hn : 0 ≤ nrm z := Real.sqrt_nonneg _
    rw [sq, ENNReal.ofReal_mul hn,
      ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top)]
  simp only [h3] at key
  rw [gam_pair hab, ENNReal.ofReal_one, inv_one, one_mul, one_mul] at key
  have h4 := (mul_le_mul_right h2 (∫⁻ U : Mat d, ‖U a j‖ₑ⁻¹ * ‖U b j‖ₑ⁻¹ ∂μ)).trans key.le
  rw [one_div, ENNReal.ofReal_inv_of_pos hd', ← div_eq_mul_inv, ENNReal.div_le_iff
    (by simpa using hd.ne') ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul Real.pi_pos.le, mul_comm] at h4
  exact h4

noncomputable def xm (d : ℕ) : ℝ := (∑ l : Fin d, X l) / d
noncomputable def xv (d : ℕ) : ℝ := (∑ l : Fin d, (X l - xm d) ^ 2) / d

lemma Vv_shift {d : ℕ} (p : Fin d → ℝ) (hp : ∑ l, p l = 1) (a : ℝ) :
    ∑ l, p l * (X l - a) ^ 2 = Vv p + (∑ l, p l * X l - a) ^ 2 := by
  have : ∀ l, p l * (X l - a) ^ 2 = p l * X l ^ 2 - 2 * a * (p l * X l) + a ^ 2 * p l :=
    fun l => by ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp]
  unfold Vv
  ring

lemma mean_V {d : ℕ} {μ : Measure (Mat d)} (hμ : IsHaarLaw d μ) (j : Fin d) :
    ∫⁻ U, ENNReal.ofReal (Vv (pr j U)) ∂μ ≤ ENNReal.ofReal (xv d) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast j.pos
  have h1 : ∫⁻ U, ENNReal.ofReal (Vv (pr j U)) ∂μ ≤
      ∫⁻ U, ∑ l, ENNReal.ofReal (pr j U l) * ENNReal.ofReal ((X l - xm d) ^ 2) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_unitary hμ] with U hU
    have hn : ∀ l, 0 ≤ pr j U l := fun l => by unfold pr; positivity
    simp only [← ENNReal.ofReal_mul (hn _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (hn l) (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [Vv_shift _ (pr_sum j hU)]
    nlinarith [sq_nonneg (∑ l, pr j U l * X l - xm d)]
  refine h1.trans ?_
  rw [lintegral_finsetSum _ fun l _ => ((pr_meas j l).ennreal_ofReal.mul_const _)]
  have : ∀ l : Fin d, ∫⁻ U, ENNReal.ofReal (pr j U l) * ENNReal.ofReal ((X l - xm d) ^ 2) ∂μ =
      ENNReal.ofReal (1 / d * (X l - xm d) ^ 2) := by
    intro l
    rw [lintegral_mul_const _ (pr_meas j l).ennreal_ofReal, col_mean hμ,
      ← ENNReal.ofReal_mul (by positivity)]
  simp only [this]
  rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => by positivity]
  apply ENNReal.ofReal_le_ofReal
  rw [← Finset.mul_sum, xv]
  apply le_of_eq
  ring

lemma row_lower {m : ℕ} (hm0 : 0 < m) {μ : Measure (Mat (m + 1))} (hμ : IsHaarLaw (m + 1) μ)
    {μ' : Measure (Mat m)} (hμ' : IsHaarLaw m μ') (j : Fin (m + 1)) (hv : 0 < xv (m + 1)) :
    ENNReal.ofReal (1 / Real.sqrt (xv (m + 1) * (Real.log m + 1) / m)) ≤
      ∫⁻ U, (Mx Finset.univ (rowOff j U))⁻¹ ∂μ := by
  have := hμ.1
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  have hL : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm0)
  have hom : ∀ c : ℝ, 0 ≤ c → ∀ z : Fin m → ℂ, (Mx Finset.univ ((c : ℂ) • z)) ^ 2 =
      ENNReal.ofReal (c ^ 2) * (Mx Finset.univ z) ^ 2 := by
    intro c hc z
    rw [Mx_smul _ c hc, mul_pow, ENNReal.ofReal_pow hc]
  have key := row_transfer hm0 hμ hμ' j (f := fun z => (Mx Finset.univ z) ^ 2)
    ((Mx_meas _).pow_const 2) (h := fun c => ENNReal.ofReal (c ^ 2)) (by fun_prop) hom
  rw [gam_sq] at key
  have h2 : ∫⁻ U, ENNReal.ofReal (Real.sqrt (Vv (pr j U)) ^ 2) ∂μ ≤ ENNReal.ofReal (xv (m + 1)) := by
    refine le_trans (lintegral_mono_ae ?_) (mean_V hμ j)
    filter_upwards [ae_unitary hμ] with U hU
    rw [Real.sq_sqrt]
    rw [← rowOff_sq j hU]
    exact Finset.sum_nonneg fun i _ => by positivity
  have h3 := key.le.trans (mul_le_mul' h2 (gam_max hm0))
  rw [← ENNReal.ofReal_mul hv.le, ← ENNReal.ofReal_natCast, ← ENNReal.le_div_iff_mul_le
    (Or.inl (by simpa using hm0.ne')) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_div_of_pos hm'] at h3
  have hM : Measurable (fun U : Mat (m + 1) => Mx Finset.univ (rowOff j U)) :=
    (Mx_meas _).comp (cont_row j).measurable
  have e : ∀ U : Mat (m + 1), ENNReal.ofReal ((Mx Finset.univ (rowOff j U)).toReal ^ 2) =
      (Mx Finset.univ (rowOff j U)) ^ 2 := fun U => by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Mx_top _ _)]
  have h4 := jensen_sqrt μ (N := fun U => (Mx Finset.univ (rowOff j U)).toReal ^ 2)
    (hM.ennreal_toReal.pow_const 2) (fun _ => sq_nonneg _)
    (c := xv (m + 1) * (Real.log m + 1) / m) (by positivity) (by simp only [e]; exact h3)
  refine h4.trans (le_of_eq ?_)
  refine lintegral_congr fun U => ?_
  rw [Real.sqrt_sq ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Mx_top _ _)]

lemma row_upper {m : ℕ} (hm0 : 0 < m) {μ : Measure (Mat (m + 1))} (hμ : IsHaarLaw (m + 1) μ)
    {μ' : Measure (Mat m)} (hμ' : IsHaarLaw m μ') (j : Fin (m + 1)) (S : Finset (Fin m))
    (i0 : Fin m) (hi0 : i0 ∈ S) {s : ℝ} (hs : 0 < s) :
    ∫⁻ U, (Mx S (rowOff j U))⁻¹ ∂μ ≤ ENNReal.ofReal (Real.sqrt m) *
      ((∫⁻ U, (ENNReal.ofReal (Real.sqrt (Vv (pr j U))))⁻¹ ∂μ) *
      (ENNReal.ofReal (1 / Real.sqrt s) +
      ENNReal.ofReal (Real.sqrt Real.pi) * ENNReal.ofReal (1 - Real.exp (-s)) ^ (S.card - 1))) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  have hom : ∀ c : ℝ, 0 ≤ c → ∀ z : Fin m → ℂ, (Mx S ((c : ℂ) • z))⁻¹ =
      (ENNReal.ofReal c)⁻¹ * (Mx S z)⁻¹ := by
    intro c hc z
    rw [Mx_smul _ c hc, ENNReal.mul_inv (Or.inr (Mx_top _ _)) (Or.inl ENNReal.ofReal_ne_top)]
  have key := row_transfer hm0 hμ hμ' j (f := fun z => (Mx S z)⁻¹)
    (Mx_meas _).inv (h := fun c => (ENNReal.ofReal c)⁻¹) (by fun_prop) hom
  have h2 := jensen_sqrt (gam m) (N := fun z => nrm z ^ 2) (nrm_meas.pow_const 2) (fun z => sq_nonneg _)
    hm' (by rw [gam_sq, ENNReal.ofReal_natCast])
  have hsq : ∀ z : Fin m → ℂ, Real.sqrt (nrm z ^ 2) = nrm z := fun z =>
    Real.sqrt_sq (Real.sqrt_nonneg _)
  simp only [hsq] at h2
  have h3 := (mul_le_mul_right h2 (∫⁻ U, (Mx S (rowOff j U))⁻¹ ∂μ)).trans
    (key.le.trans (mul_le_mul_right (gam_inv_max S i0 hi0 hs) _))
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm'
  rw [one_div, ENNReal.ofReal_inv_of_pos hsm, ← div_eq_mul_inv, ENNReal.div_le_iff
    (by simpa using hm0) ENNReal.ofReal_ne_top, mul_comm] at h3
  exact h3


lemma pair_bound {d n : ℕ} (hn : 0 < n) {μ : Measure (Mat d)} (hμ : IsHaarLaw d μ) (j : Fin d)
    (a b : Fin n → Fin d) (hab : ∀ i, a i ≠ b i) :
    ∫⁻ U, (ENNReal.ofReal (∑ i, (pr j U (a i) + pr j U (b i))))⁻¹ ∂μ ≤
      ENNReal.ofReal (d * Real.pi / (2 * n)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk : 0 ≤ 1 / (2 * (n:ℝ) ^ 2) := by positivity
  have hb : ∀ U : Mat d, (ENNReal.ofReal (∑ i, (pr j U (a i) + pr j U (b i))))⁻¹ ≤
      ENNReal.ofReal (1 / (2 * n ^ 2)) * ∑ i, ‖U (a i) j‖ₑ⁻¹ * ‖U (b i) j‖ₑ⁻¹ := by
    intro U
    by_cases h : ∃ i, ‖U (a i) j‖ = 0 ∨ ‖U (b i) j‖ = 0
    · obtain ⟨i, hi⟩ := h
      have ht : ∑ i, ‖U (a i) j‖ₑ⁻¹ * ‖U (b i) j‖ₑ⁻¹ = ⊤ := by
        refine ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ _, ?_⟩
        rcases hi with hi | hi
        · have : ‖U (a i) j‖ₑ = 0 := by rw [← ofReal_norm, hi, ENNReal.ofReal_zero]
          rw [this, ENNReal.inv_zero, ENNReal.top_mul (ENNReal.inv_ne_zero.2 enorm_ne_top)]
        · have : ‖U (b i) j‖ₑ = 0 := by rw [← ofReal_norm, hi, ENNReal.ofReal_zero]
          rw [this, ENNReal.inv_zero, ENNReal.mul_top (ENNReal.inv_ne_zero.2 enorm_ne_top)]
      rw [ht, ENNReal.mul_top]
      · exact le_top
      · rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    · push Not at h
      have hα : ∀ i, 0 < ‖U (a i) j‖ := fun i => lt_of_le_of_ne (norm_nonneg _) (h i).1.symm
      have hβ : ∀ i, 0 < ‖U (b i) j‖ := fun i => lt_of_le_of_ne (norm_nonneg _) (h i).2.symm
      have e : ∀ i, ‖U (a i) j‖ₑ⁻¹ * ‖U (b i) j‖ₑ⁻¹ =
          ENNReal.ofReal ((‖U (a i) j‖ * ‖U (b i) j‖)⁻¹) := fun i => by
        rw [mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (hα i),
          ENNReal.ofReal_inv_of_pos (hβ i), ofReal_norm, ofReal_norm]
      simp only [e]
      have ht : ∀ i, 0 < ‖U (a i) j‖ * ‖U (b i) j‖ := fun i => mul_pos (hα i) (hβ i)
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hT : 0 < ∑ i, ‖U (a i) j‖ * ‖U (b i) j‖ := Finset.sum_pos (fun i _ => ht i) hne
      have hP : 2 * ∑ i, ‖U (a i) j‖ * ‖U (b i) j‖ ≤ ∑ i, (pr j U (a i) + pr j U (b i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        unfold pr
        nlinarith [sq_nonneg (‖U (a i) j‖ - ‖U (b i) j‖)]
      have hcs : (n:ℝ) ^ 2 ≤ (∑ i, ‖U (a i) j‖ * ‖U (b i) j‖) *
          ∑ i, (‖U (a i) j‖ * ‖U (b i) j‖)⁻¹ := by
        have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun _ : Fin n => (1:ℝ))
          (f := fun i => ‖U (a i) j‖ * ‖U (b i) j‖)
          (g := fun i => (‖U (a i) j‖ * ‖U (b i) j‖)⁻¹)
          (fun i _ => (ht i).le) (fun i _ => (inv_pos.2 (ht i)).le)
          (fun i _ => by rw [mul_inv_cancel₀ (ht i).ne', one_pow])
        simpa using this
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (inv_pos.2 (ht i)).le, ← ENNReal.ofReal_mul hk,
        ← ENNReal.ofReal_inv_of_pos (by linarith)]
      apply ENNReal.ofReal_le_ofReal
      refine (inv_anti₀ (by linarith) hP).trans ?_
      rw [mul_inv, one_div, mul_inv, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), inv_mul_le_iff₀ hT]
      exact hcs
  refine (lintegral_mono hb).trans ?_
  have hmeas : ∀ i, Measurable (fun U : Mat d => ‖U (a i) j‖ₑ⁻¹ * ‖U (b i) j‖ₑ⁻¹) := by
    intro i
    have h1 : ∀ l, Measurable (fun U : Mat d => U l j) := fun l =>
      (by fun_prop : Continuous (fun U : Mat d => U l j)).measurable
    exact (h1 _).enorm.inv.mul (h1 _).enorm.inv
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => hmeas i),
    lintegral_finsetSum _ fun i _ => hmeas i]
  refine (mul_le_mul_right (Finset.sum_le_sum fun i _ => col_pair hμ j (hab i)) _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hn'.le, ← ENNReal.ofReal_mul hk]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  field_simp

lemma X_pos (l : ℕ) : 0 < X l := Real.rpow_pos_of_pos (by positivity) _

noncomputable def DD (d : ℕ) : ℝ := (d:ℝ) ^ (3/2 : ℝ)

lemma DD_sq (d : ℕ) : DD d ^ 2 = (d:ℝ) ^ 3 := by
  unfold DD
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
  norm_num

lemma DD_pos {d : ℕ} (hd : 0 < d) : 0 < DD d := by
  unfold DD; positivity

lemma X_le {d : ℕ} (l : Fin d) : X l ≤ DD d := by
  unfold X DD
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  exact_mod_cast l.isLt

lemma X_sq (l : ℕ) : X l ^ 2 = ((l:ℝ) + 1) ^ 3 := by
  have := DD_sq (l + 1)
  push_cast at this
  rw [← this]
  unfold X DD
  push_cast
  rfl

lemma X_low {d l : ℕ} (hl : 4 * (l + 1) ≤ d) : X l ≤ DD d / 8 := by
  have hl' : 4 * ((l:ℝ) + 1) ≤ d := by exact_mod_cast hl
  apply abs_le_of_sq_le_sq' _ (by unfold DD; positivity) |>.2
  rw [X_sq, div_pow, DD_sq]
  have : (4 * ((l:ℝ) + 1)) ^ 3 ≤ (d:ℝ) ^ 3 := by gcongr
  nlinarith

lemma X_high {d l : ℕ} (hl : 3 * d ≤ 4 * (l + 1)) : DD d / 2 ≤ X l := by
  have hl' : 3 * (d:ℝ) ≤ 4 * ((l:ℝ) + 1) := by exact_mod_cast hl
  apply abs_le_of_sq_le_sq' _ (X_pos l).le |>.2
  rw [X_sq, div_pow, DD_sq]
  have : (3 * (d:ℝ)) ^ 3 ≤ (4 * ((l:ℝ) + 1)) ^ 3 := by gcongr
  have : (0:ℝ) ≤ (d:ℝ) ^ 3 := by positivity
  nlinarith

lemma V_ge {d n : ℕ} (p : Fin d → ℝ) (hp0 : ∀ l, 0 ≤ p l) (hp : ∑ l, p l = 1)
    (a b a' b' : Fin n ↪ Fin d) (ha : ∀ i, X (a i) ≤ DD d / 8) (hb : ∀ i, X (b i) ≤ DD d / 8)
    (ha' : ∀ i, DD d / 2 ≤ X (a' i)) (hb' : ∀ i, DD d / 2 ≤ X (b' i)) :
    (3 / 16 * DD d) ^ 2 / 2 * ∑ i, (p (a i) + p (b i)) ≤ Vv p ∨
    (3 / 16 * DD d) ^ 2 / 2 * ∑ i, (p (a' i) + p (b' i)) ≤ Vv p := by
  have hD : 0 ≤ DD d := by unfold DD; positivity
  set M := ∑ l, p l * X l with hM
  have hV : ∑ l, p l * (X l - M) ^ 2 = Vv p := by rw [Vv_shift p hp, ← hM]; ring
  have key : ∀ c : Fin n ↪ Fin d, (∀ i, (3 / 16 * DD d) ^ 2 ≤ (X (c i) - M) ^ 2) →
      (3 / 16 * DD d) ^ 2 * ∑ i, p (c i) ≤ Vv p := by
    intro c hc
    rw [← hV, Finset.mul_sum]
    have h1 : ∑ i, p (c i) * (X (c i) - M) ^ 2 ≤ ∑ l, p l * (X l - M) ^ 2 := by
      rw [← Finset.sum_map Finset.univ c (fun l => p l * (X l - M) ^ 2)]
      exact Finset.sum_le_univ_sum_of_nonneg fun l => mul_nonneg (hp0 l) (sq_nonneg _)
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h1
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hc i) (hp0 _)
  by_cases h : 5 / 16 * DD d ≤ M
  · left
    have h1 := key a fun i => by have := ha i; nlinarith
    have h2 := key b fun i => by have := hb i; nlinarith
    rw [Finset.sum_add_distrib]
    linarith
  · right
    push Not at h
    have h1 := key a' fun i => by have := ha' i; nlinarith
    have h2 := key b' fun i => by have := hb' i; nlinarith
    rw [Finset.sum_add_distrib]
    linarith

lemma inv_V {d : ℕ} (hd : 8 ≤ d) {μ : Measure (Mat d)} (hμ : IsHaarLaw d μ) (j : Fin d) :
    ∫⁻ U, (ENNReal.ofReal (Vv (pr j U)))⁻¹ ∂μ ≤ ENNReal.ofReal (4096 / DD d ^ 2) := by
  obtain ⟨n, hn⟩ : ∃ n, n = d / 8 := ⟨_, rfl⟩
  have hn0 : 0 < n := by omega
  have h8 : 8 * n ≤ d := by omega
  have h16 : d ≤ 16 * n := by omega
  let emb' : (k : ℕ) → k + n ≤ d → (Fin n ↪ Fin d) := fun k hk =>
    ⟨fun i => ⟨k + i, by omega⟩, fun x y h => by
      simp only [Fin.mk.injEq] at h
      exact Fin.ext (by omega)⟩
  let a := emb' 0 (by omega)
  let b := emb' n (by omega)
  let a' := emb' (d - 2 * n) (by omega)
  let b' := emb' (d - n) (by omega)
  have va : ∀ i, ((a i : Fin d) : ℕ) = 0 + i := fun i => rfl
  have vb : ∀ i, ((b i : Fin d) : ℕ) = n + i := fun i => rfl
  have va' : ∀ i, ((a' i : Fin d) : ℕ) = d - 2 * n + i := fun i => rfl
  have vb' : ∀ i, ((b' i : Fin d) : ℕ) = d - n + i := fun i => rfl
  clear_value a b a' b'
  have hD : 0 < DD d := DD_pos (by omega)
  have hVge : ∀ U : Mat d, IsUnitary U → _ := fun U hU =>
    V_ge (pr j U) (fun l => by unfold pr; positivity) (pr_sum j hU) a b a' b'
      (fun i => X_low (by have := va i; have := i.isLt; omega))
      (fun i => X_low (by have := vb i; have := i.isLt; omega))
      (fun i => X_high (by have := va' i; have := i.isLt; omega))
      (fun i => X_high (by have := vb' i; have := i.isLt; omega))
  set G := (3 / 16 * DD d) ^ 2 / 2 with hG
  have hG0 : 0 < G := by positivity
  have hmeas : ∀ a b : Fin n ↪ Fin d, Measurable
      (fun U : Mat d => (ENNReal.ofReal (∑ i, (pr j U (a i) + pr j U (b i))))⁻¹) := fun a b =>
    ((Finset.measurable_fun_sum _ fun i _ =>
      (pr_meas j (a i)).add (pr_meas j (b i))).ennreal_ofReal).inv
  have h1 : ∫⁻ U, (ENNReal.ofReal (Vv (pr j U)))⁻¹ ∂μ ≤
      ∫⁻ U, (ENNReal.ofReal G)⁻¹ * ((ENNReal.ofReal (∑ i, (pr j U (a i) + pr j U (b i))))⁻¹ +
        (ENNReal.ofReal (∑ i, (pr j U (a' i) + pr j U (b' i))))⁻¹) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_unitary hμ] with U hU
    have hstep : ∀ Q : ℝ, G * Q ≤ Vv (pr j U) → (ENNReal.ofReal (Vv (pr j U)))⁻¹ ≤
        (ENNReal.ofReal G)⁻¹ * (ENNReal.ofReal Q)⁻¹ := by
      intro Q hQ
      rw [← ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_mul hG0.le]
      exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hQ)
    rcases hVge U hU with h | h
    · exact (hstep _ h).trans (mul_le_mul_right le_self_add _)
    · exact (hstep _ h).trans (mul_le_mul_right le_add_self _)
  refine h1.trans ?_
  have hadd : Measurable (fun U : Mat d => (ENNReal.ofReal (∑ i, (pr j U (a i) + pr j U (b i))))⁻¹ +
        (ENNReal.ofReal (∑ i, (pr j U (a' i) + pr j U (b' i))))⁻¹) := (hmeas a b).add (hmeas a' b')
  rw [lintegral_const_mul _ hadd, lintegral_add_left (hmeas a b)]
  have e1 := pair_bound hn0 hμ j a b (fun i => by
    have := va i; have := vb i; have := i.isLt
    intro h
    have := congrArg Fin.val h
    omega)
  have e2 := pair_bound hn0 hμ j a' b' (fun i => by
    have := va' i; have := vb' i; have := i.isLt
    intro h
    have := congrArg Fin.val h
    omega)
  refine (mul_le_mul_right (add_le_add e1 e2) _).trans ?_
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have h16' : (d:ℝ) ≤ 16 * n := by exact_mod_cast h16
  rw [← ENNReal.ofReal_inv_of_pos hG0, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h3 : (d:ℝ) * Real.pi / (2 * n) ≤ 32 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  calc G⁻¹ * (d * Real.pi / (2 * n) + d * Real.pi / (2 * n)) ≤ G⁻¹ * 64 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ ≤ 4096 / DD d ^ 2 := by
        rw [hG, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (DD d)]


noncomputable def xq (d : ℕ) : ℝ := (∑ l : Fin d, X l ^ 2) / d

lemma xv_eq {d : ℕ} (hd : 0 < d) : xv d = xq d - xm d ^ 2 := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h : ∑ l : Fin d, X l = d * xm d := by unfold xm; field_simp
  have : ∀ l : Fin d, (X l - xm d) ^ 2 = X l ^ 2 - 2 * xm d * X l + xm d ^ 2 := fun l => by ring
  unfold xv xq
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma avg_mem {d : ℕ} (hd : 0 < d) (y : Fin d → ℝ) (h0 : ∀ l, 0 ≤ y l) {B : ℝ} (h1 : ∀ l, y l ≤ B) :
    0 ≤ (∑ l, y l) / d ∧ (∑ l, y l) / d ≤ B := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨div_nonneg (Finset.sum_nonneg fun l _ => h0 l) hd'.le, ?_⟩
  rw [div_le_iff₀ hd']
  refine (Finset.sum_le_sum fun l _ => h1 l).trans ?_
  simp [mul_comm]

/-- concentration of a bounded linear statistic -/
lemma conc {d : ℕ} {μ : Measure (Mat d)} (hμ : IsHaarLaw d μ) (j : Fin d) (y : Fin d → ℝ)
    (h0 : ∀ l, 0 ≤ y l) {B : ℝ} (hB : 0 < B) (h1 : ∀ l, y l ≤ B) :
    ∫⁻ U, ENNReal.ofReal (((∑ l, pr j U l * y l - (∑ l, y l) / d) / B) ^ 2) ∂μ ≤
      ENNReal.ofReal (1 / d) := by
  have hd : 0 < d := j.pos
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨ha0, ha1⟩ := avg_mem hd y h0 h1
  set a := (∑ l, y l) / d with ha
  have hsum : ∑ l, y l = d * a := by rw [ha]; field_simp
  have hw : ∑ l, (y l - a) / B = 0 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum]
    simp
  have key := col_var hμ j (fun l => (y l - a) / B) hw
  have e : ∫⁻ U, ENNReal.ofReal (((∑ l, pr j U l * y l - a) / B) ^ 2) ∂μ =
      ∫⁻ U, ENNReal.ofReal ((∑ l, pr j U l * ((y l - a) / B)) ^ 2) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_unitary hμ] with U hU
    congr 2
    have hp := pr_sum j hU
    simp only [mul_div_assoc']
    rw [← Finset.sum_div]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
  rw [e]
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have : ∑ l, ((y l - a) / B) ^ 2 ≤ ∑ l : Fin d, (1:ℝ) := by
    refine Finset.sum_le_sum fun l _ => ?_
    rw [div_pow, div_le_one (by positivity)]
    have := h0 l; have := h1 l
    nlinarith
  rw [div_le_div_iff₀ (by positivity) hd']
  simp at this
  nlinarith

lemma point_bound {D τ η v v0 w δ1 δ2 x : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hw : 0 < w) (hwv : w = v0 - 4 * η) (hv0 : 0 ≤ v)
    (hv : v = D ^ 2 * (v0 + δ2 - 2 * x * δ1 - δ1 ^ 2)) :
    (ENNReal.ofReal (Real.sqrt v))⁻¹ ≤ ENNReal.ofReal (1 / (D * Real.sqrt w)) +
      ENNReal.ofReal (τ * D) * (ENNReal.ofReal v)⁻¹ +
      ENNReal.ofReal (1 / (τ * η ^ 2 * D)) * (ENNReal.ofReal (δ1 ^ 2) + ENNReal.ofReal (δ2 ^ 2)) := by
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
  rcases hv0.eq_or_lt with h0 | h0
  · rw [← h0]
    have : ENNReal.ofReal (τ * D) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    simp [ENNReal.mul_top this]
  · have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 h0
    by_cases hgood : D ^ 2 * w ≤ v
    · refine le_trans ?_ (le_trans le_self_add le_self_add)
      rw [← ENNReal.ofReal_inv_of_pos hsv]
      apply ENNReal.ofReal_le_ofReal
      rw [one_div]
      apply inv_anti₀ (by positivity)
      rw [Real.le_sqrt (by positivity) hv0, mul_pow, Real.sq_sqrt hw.le]
      exact hgood
    · have hbad : η ^ 2 ≤ δ1 ^ 2 + δ2 ^ 2 := by
        by_contra hc
        push Not at hc
        apply hgood
        have h1 : |δ1| ≤ η := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg δ2]) hη.le
        have h2 : |δ2| ≤ η := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg δ1]) hη.le
        rw [abs_le] at h1 h2
        rw [hv, hwv]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h3 : x * δ1 ≤ η := by nlinarith
        have h4 : δ1 ^ 2 ≤ η := by nlinarith
        linarith
      refine le_trans ?_ (add_le_add_left le_add_self _)
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_inv_of_pos hsv, ← ENNReal.ofReal_inv_of_pos h0,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h5 : 1 / (τ * D) ≤ 1 / (τ * η ^ 2 * D) * (δ1 ^ 2 + δ2 ^ 2) := by
        have : 1 / (τ * D) = 1 / (τ * η ^ 2 * D) * η ^ 2 := by field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left hbad (by positivity)
      refine le_trans ?_ (add_le_add_right h5 _)
      have hq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0
      set q := Real.sqrt v
      rw [← hq]
      have : τ * D * (q ^ 2)⁻¹ + 1 / (τ * D) - q⁻¹ =
        ((τ * D - q) ^ 2 + τ * D * q) / (q ^ 2 * (τ * D)) := by
        field_simp; ring
      have h6 : 0 ≤ ((τ * D - q) ^ 2 + τ * D * q) / (q ^ 2 * (τ * D)) := by positivity
      linarith

lemma Vv_nonneg {d : ℕ} (j : Fin d) {U : Mat d} (hU : IsUnitary U) : 0 ≤ Vv (pr j U) := by
  have := Vv_shift (pr j U) (pr_sum j hU) (∑ l, pr j U l * X l)
  rw [sub_self] at this
  have h2 : 0 ≤ ∑ l, pr j U l * (X l - ∑ l, pr j U l * X l) ^ 2 :=
    Finset.sum_nonneg fun l _ => mul_nonneg (by unfold pr; positivity) (sq_nonneg _)
  linarith

lemma inv_sqrt_V {d : ℕ} (hd : 8 ≤ d) {μ : Measure (Mat d)} (hμ : IsHaarLaw d μ) (j : Fin d)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hw : 0 < xv d / DD d ^ 2 - 4 * η) :
    ∫⁻ U, (ENNReal.ofReal (Real.sqrt (Vv (pr j U))))⁻¹ ∂μ ≤
      ENNReal.ofReal (1 / DD d * (1 / Real.sqrt (xv d / DD d ^ 2 - 4 * η) + 4096 * η +
        2 / (d * η ^ 3))) := by
  have := hμ.1
  have hd0 : 0 < d := by omega
  have hd' : (0:ℝ) < d := by exact_mod_cast hd0
  have hD : 0 < DD d := DD_pos hd0
  set w := xv d / DD d ^ 2 - 4 * η with hwdef
  let δ1 : Mat d → ℝ := fun U => (∑ l, pr j U l * X l - (∑ l : Fin d, X l) / d) / DD d
  let δ2 : Mat d → ℝ := fun U => (∑ l, pr j U l * X l ^ 2 - (∑ l : Fin d, X l ^ 2) / d) / DD d ^ 2
  have hm1 : Measurable δ1 := by
    have := Finset.measurable_fun_sum Finset.univ (f := fun l (U : Mat d) => pr j U l * X l)
      fun l _ => (pr_meas j l).mul_const _
    exact (this.sub_const _).div_const _
  have hm2 : Measurable δ2 := by
    have := Finset.measurable_fun_sum Finset.univ (f := fun l (U : Mat d) => pr j U l * X l ^ 2)
      fun l _ => (pr_meas j l).mul_const _
    exact (this.sub_const _).div_const _
  have hVm : Measurable (fun U : Mat d => Vv (pr j U)) := by
    have h1 := Finset.measurable_fun_sum Finset.univ (f := fun l (U : Mat d) => pr j U l * X l)
      fun l _ => (pr_meas j l).mul_const _
    have h2 := Finset.measurable_fun_sum Finset.univ (f := fun l (U : Mat d) => pr j U l * X l ^ 2)
      fun l _ => (pr_meas j l).mul_const _
    exact h2.sub (h1.pow_const 2)
  have c1 : ∫⁻ U, ENNReal.ofReal (δ1 U ^ 2) ∂μ ≤ ENNReal.ofReal (1 / d) :=
    conc hμ j (fun l => X l) (fun l => (X_pos l).le) hD X_le
  have c2 : ∫⁻ U, ENNReal.ofReal (δ2 U ^ 2) ∂μ ≤ ENNReal.ofReal (1 / d) :=
    conc hμ j (fun l => X l ^ 2) (fun l => sq_nonneg _) (by positivity)
      (fun l => pow_le_pow_left₀ (X_pos l).le (X_le l) 2)
  have hxm := avg_mem hd0 (fun l => X l) (fun l => (X_pos l).le) X_le
  have hpt : ∀ᵐ U ∂μ, (ENNReal.ofReal (Real.sqrt (Vv (pr j U))))⁻¹ ≤
      ENNReal.ofReal (1 / (DD d * Real.sqrt w)) +
      ENNReal.ofReal (η * DD d) * (ENNReal.ofReal (Vv (pr j U)))⁻¹ +
      ENNReal.ofReal (1 / (η * η ^ 2 * DD d)) *
        (ENNReal.ofReal (δ1 U ^ 2) + ENNReal.ofReal (δ2 U ^ 2)) := by
    filter_upwards [ae_unitary hμ] with U hU
    refine point_bound hD hη hη hη1 (x := xm d / DD d) (div_nonneg hxm.1 hD.le)
      ((div_le_one hD).2 hxm.2) hw hwdef ?_ ?_
    · exact Vv_nonneg j hU
    · rw [xv_eq hd0]
      simp only [δ1, δ2, Vv]
      unfold xm xq
      field_simp
      ring
  refine (lintegral_mono_ae hpt).trans ?_
  have hm3 : Measurable (fun U => ENNReal.ofReal (δ1 U ^ 2)) := (hm1.pow_const 2).ennreal_ofReal
  have hm4 : Measurable (fun U => ENNReal.ofReal (δ2 U ^ 2)) := (hm2.pow_const 2).ennreal_ofReal
  have hm5 : Measurable (fun U : Mat d => (ENNReal.ofReal (Vv (pr j U)))⁻¹) := hVm.ennreal_ofReal.inv
  have hm6 : Measurable (fun U => ENNReal.ofReal (δ1 U ^ 2) + ENNReal.ofReal (δ2 U ^ 2)) := hm3.add hm4
  rw [lintegral_add_right _ (hm6.const_mul _), lintegral_add_left measurable_const,
    lintegral_const_mul _ hm5, lintegral_const_mul _ hm6, lintegral_add_left hm3, lintegral_const,
    measure_univ, mul_one]
  refine (add_le_add (add_le_add_right (mul_le_mul_right (inv_V hd hμ j) _) _)
    (mul_le_mul_right (add_le_add c1 c2) _)).trans ?_
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  field_simp
  ring


open Classical in
lemma treeWeight_eq {d : ℕ} (A : Mat d) (G : SimpleGraph (Fin d)) :
    treeWeight A G = ∑ x : Fin d × Fin d, if x.1 < x.2 ∧ G.Adj x.1 x.2 then
      (ENNReal.ofReal ‖A x.1 x.2‖)⁻¹ else 0 := by
  unfold treeWeight
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_filter]

lemma upper_tree {m : ℕ} (A : Mat (m + 1)) (par : Fin m → Fin (m + 1))
    (hpar : ∀ i, par i < i.succ) :
    ∃ T : SimpleGraph (Fin (m + 1)), T.IsTree ∧
      treeWeight A T ≤ ∑ i, (ENNReal.ofReal ‖A (par i) i.succ‖)⁻¹ := by
  classical
  let G : SimpleGraph (Fin (m + 1)) := SimpleGraph.fromRel (fun a b => ∃ i : Fin m, a = i.succ ∧ b = par i)
  have hreach : ∀ n : ℕ, ∀ h : n < m + 1, G.Reachable ⟨n, h⟩ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; exact SimpleGraph.Reachable.refl _
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        let i : Fin m := ⟨k, by omega⟩
        have hlt : par i < i.succ := hpar i
        have hadj : G.Adj i.succ (par i) := by
          rw [SimpleGraph.fromRel_adj]
          exact ⟨hlt.ne', Or.inl ⟨i, rfl, rfl⟩⟩
        have := ih (par i).val (by simpa [Fin.lt_def, i] using hlt) (par i).isLt
        exact hadj.reachable.trans this
  have hconn : G.Connected := by
    rw [SimpleGraph.connected_iff]
    exact ⟨fun u v => (hreach u.1 u.2).trans (hreach v.1 v.2).symm, ⟨0⟩⟩
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  refine ⟨T, hT, ?_⟩
  rw [treeWeight_eq, Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_succ]
  have h0 : ∑ x : Fin (m + 1), (if x < (0 : Fin (m + 1)) ∧ T.Adj x 0 then
      (ENNReal.ofReal ‖A x 0‖)⁻¹ else 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg]
    exact fun h => absurd h.1 (Fin.not_lt_zero x)
  simp only [] at h0 ⊢
  rw [h0, zero_add]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_eq_single (par i)]
  · split_ifs
    · exact le_rfl
    · exact zero_le
  · intro b _ hb
    rw [if_neg]
    rintro ⟨hlt, hadj⟩
    have hG := hTG hadj
    rw [SimpleGraph.fromRel_adj] at hG
    rcases hG.2 with ⟨i', h1, h2⟩ | ⟨i', h1, h2⟩
    · have := hpar i'
      rw [← h1, ← h2] at this
      exact absurd hlt this.asymm
    · rw [← Fin.succ_injective _ h1] at h2
      exact hb h2
  · simp

lemma lower_tree {m : ℕ} (A : Mat (m + 1)) (hA : ∀ j k, ‖A j k‖ = ‖A k j‖)
    (T : SimpleGraph (Fin (m + 1))) (hT : T.IsTree) (c : Fin m → ℝ≥0∞)
    (hc : ∀ i, ∀ k, k ≠ i.succ → c i ≤ (ENNReal.ofReal ‖A i.succ k‖)⁻¹) :
    ∑ i, c i ≤ treeWeight A T := by
  classical
  have hw : ∀ i : Fin m, ∃ w, T.Adj i.succ w ∧ T.dist w 0 < T.dist i.succ 0 := by
    intro i
    obtain ⟨p, hp⟩ := (hT.connected.preconnected i.succ 0).exists_walk_length_eq_dist
    rw [← hp]
    cases p with
    | cons h q =>
      exact ⟨_, h, by rw [SimpleGraph.Walk.length_cons]; exact Nat.lt_succ_of_le (SimpleGraph.dist_le q)⟩
  choose w hadj hdist using hw
  let e : Fin m → Fin (m + 1) × Fin (m + 1) := fun i => (min i.succ (w i), max i.succ (w i))
  have he : Function.Injective e := by
    intro a b hab
    simp only [e, Prod.mk.injEq] at hab
    by_contra hne
    have hne' : a.succ ≠ b.succ := fun h => hne (Fin.succ_injective _ h)
    obtain ⟨h1, h2⟩ := hab
    have hcross : a.succ = w b ∧ w a = b.succ := by
      rcases le_total a.succ (w a) with ha | ha <;> rcases le_total b.succ (w b) with hb | hb
      · rw [min_eq_left ha, min_eq_left hb] at h1; exact absurd h1 hne'
      · rw [min_eq_left ha, min_eq_right hb] at h1
        rw [max_eq_right ha, max_eq_left hb] at h2; exact ⟨h1, h2⟩
      · rw [min_eq_right ha, min_eq_left hb] at h1
        rw [max_eq_left ha, max_eq_right hb] at h2; exact ⟨h2, h1⟩
      · rw [max_eq_left ha, max_eq_left hb] at h2; exact absurd h2 hne'
    have d1 := hdist a
    have d2 := hdist b
    rw [hcross.2] at d1
    rw [← hcross.1] at d2
    omega
  rw [treeWeight_eq]
  set F : Fin (m + 1) × Fin (m + 1) → ℝ≥0∞ := fun x => if x.1 < x.2 ∧ T.Adj x.1 x.2 then
      (ENNReal.ofReal ‖A x.1 x.2‖)⁻¹ else 0 with hF
  have h1 : ∑ i, c i ≤ ∑ i, F (e i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hne := (hadj i).ne
    have hk := hc i (w i) hne.symm
    simp only [hF, e]
    rcases le_total i.succ (w i) with h | h
    · rw [min_eq_left h, max_eq_right h, if_pos ⟨lt_of_le_of_ne h hne, hadj i⟩]
      exact hk
    · rw [min_eq_right h, max_eq_left h, if_pos ⟨lt_of_le_of_ne h hne.symm, (hadj i).symm⟩, hA]
      exact hk
  refine h1.trans ?_
  have h2 := Finset.sum_map Finset.univ ⟨e, he⟩ F
  simp only [Function.Embedding.coeFn_mk] at h2
  rw [← h2]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma min_upper {m : ℕ} (U : Mat (m + 1)) :
    minimumWeight U ≤ ∑ i : Fin m, (Mx (Finset.Iic i) (rowOff i.succ U))⁻¹ := by
  have hk : ∀ i : Fin m, ∃ k : Fin m, k ≤ i ∧ Mx (Finset.Iic i) (rowOff i.succ U) = ‖rowOff i.succ U k‖ₑ := by
    intro i
    have hne : Nonempty ((Finset.Iic i : Finset (Fin m)) : Type) := ⟨⟨i, by simp⟩⟩
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite
      (f := fun k : (Finset.Iic i : Finset (Fin m)) => ‖rowOff i.succ U k‖ₑ)
    exact ⟨k.1, Finset.mem_Iic.1 k.2, hk.symm⟩
  choose k hk1 hk2 using hk
  have hlt : ∀ i, (k i).castSucc < i.succ := fun i => Fin.castSucc_lt_succ_iff.2 (hk1 i)
  obtain ⟨T, hT, hW⟩ := upper_tree (Am U) (fun i => (k i).castSucc) hlt
  refine (iInf_le _ (⟨T, hT⟩ : {G : SimpleGraph (Fin (m + 1)) // G.IsTree})).trans (hW.trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hk2, Am_symm, ofReal_norm]
  unfold rowOff
  rw [Fin.succAbove_of_castSucc_lt _ _ (hlt i)]

lemma min_lower {m : ℕ} (U : Mat (m + 1)) :
    ∑ i : Fin m, (Mx Finset.univ (rowOff i.succ U))⁻¹ ≤ minimumWeight U := by
  refine le_iInf fun T => ?_
  refine lower_tree (Am U) (Am_symm U) T.1 T.2 _ fun i k hk => ?_
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
  rw [ofReal_norm]
  exact ENNReal.inv_le_inv.2 (Mx_le (z := rowOff i.succ U) (Finset.mem_univ l))

lemma exp_lower {m : ℕ} (hm0 : 0 < m) {μ : Measure (Mat (m + 1))} (hμ : IsHaarLaw (m + 1) μ)
    {μ' : Measure (Mat m)} (hμ' : IsHaarLaw m μ') (hv : 0 < xv (m + 1)) :
    ENNReal.ofReal (m * (1 / Real.sqrt (xv (m + 1) * (Real.log m + 1) / m))) ≤
      expectedMinimumWeight (m + 1) μ := by
  refine le_trans ?_ (lintegral_mono min_lower)
  have hmeas : ∀ i : Fin m, Measurable (fun U : Mat (m + 1) => (Mx Finset.univ (rowOff i.succ U))⁻¹) :=
    fun i => ((Mx_meas _).comp (cont_row i.succ).measurable).inv
  rw [lintegral_finsetSum _ fun i _ => hmeas i]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => row_lower hm0 hμ hμ' i.succ hv)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

lemma exp_upper {m : ℕ} (hm : 8 ≤ m + 1) {μ : Measure (Mat (m + 1))} (hμ : IsHaarLaw (m + 1) μ)
    {μ' : Measure (Mat m)} (hμ' : IsHaarLaw m μ') {s : ℝ} (hs : 0 < s)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hw : 0 < xv (m + 1) / DD (m + 1) ^ 2 - 4 * η) :
    expectedMinimumWeight (m + 1) μ ≤
      ENNReal.ofReal (Real.sqrt m * (1 / DD (m + 1) * (1 / Real.sqrt (xv (m + 1) / DD (m + 1) ^ 2 - 4 * η) +
        4096 * η + 2 / ((m + 1 : ℕ) * η ^ 3))) *
        (m * (1 / Real.sqrt s) + Real.sqrt Real.pi * Real.exp s)) := by
  have hm0 : 0 < m := by omega
  refine (lintegral_mono min_upper).trans ?_
  have hmeas : ∀ i : Fin m, Measurable (fun U : Mat (m + 1) => (Mx (Finset.Iic i) (rowOff i.succ U))⁻¹) :=
    fun i => ((Mx_meas _).comp (cont_row i.succ).measurable).inv
  rw [lintegral_finsetSum _ fun i _ => hmeas i]
  set B := 1 / DD (m + 1) * (1 / Real.sqrt (xv (m + 1) / DD (m + 1) ^ 2 - 4 * η) +
        4096 * η + 2 / ((m + 1 : ℕ) * η ^ 3)) with hB
  have hD : 0 < DD (m + 1) := DD_pos (by omega)
  have hsw : 0 < Real.sqrt (xv (m + 1) / DD (m + 1) ^ 2 - 4 * η) := Real.sqrt_pos.2 hw
  have hB0 : 0 ≤ B := by positivity
  have hBd : ∀ j, ∫⁻ U, (ENNReal.ofReal (Real.sqrt (Vv (pr j U))))⁻¹ ∂μ ≤ ENNReal.ofReal B :=
    fun j => inv_sqrt_V hm hμ j hη hη1 hw
  clear_value B
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - Real.exp (-s) := ⟨_, rfl⟩
  have hes : 0 < Real.exp (-s) := Real.exp_pos _
  have hes1 : Real.exp (-s) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hq0 : 0 ≤ q := by linarith
  have hterm : ∀ i : Fin m, ∫⁻ U, (Mx (Finset.Iic i) (rowOff i.succ U))⁻¹ ∂μ ≤
      ENNReal.ofReal (Real.sqrt m * B * (1 / Real.sqrt s + Real.sqrt Real.pi * q ^ (i : ℕ))) := by
    intro i
    refine (row_upper hm0 hμ hμ' i.succ (Finset.Iic i) i (by simp) hs).trans ?_
    rw [Fin.card_Iic, Nat.add_sub_cancel, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq0, mul_assoc, ← hq]
    exact mul_le_mul_right (mul_le_mul_left (hBd i.succ) _) _
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  apply ENNReal.ofReal_le_ofReal
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [Fin.sum_univ_eq_sum_range (fun i => q ^ i) m]
  have hg := geom_sum_mul_neg q m
  have h1q : 1 - q = Real.exp (-s) := by rw [hq]; ring
  rw [h1q] at hg
  have hqm : 0 ≤ q ^ m := by positivity
  have h2 : (∑ i ∈ Finset.range m, q ^ i) * Real.exp (-s) ≤ 1 := by linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos s)] at h2
  exact h2


lemma sum_X_lower (d : ℕ) : 2 / 5 * (d:ℝ) ^ (5/2 : ℝ) ≤ ∑ l : Fin d, X l := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ (3/2 : ℝ)) (Set.Icc (0:ℝ) (0 + d)) :=
    fun x hx y _ hxy => Real.rpow_le_rpow hx.1 hxy (by norm_num)
  have h := hmono.integral_le_sum
  rw [integral_rpow (Or.inl (by norm_num))] at h
  rw [Fin.sum_univ_eq_sum_range (fun l => X l) d]
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · rw [zero_add, Real.zero_rpow (by norm_num)]
    norm_num
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold X
    push_cast
    rw [zero_add]
    rfl

lemma sum_X_upper (d : ℕ) : ∑ l : Fin d, X l ≤ 2 / 5 * (d:ℝ) ^ (5/2 : ℝ) + (d:ℝ) ^ (3/2:ℝ) := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ (3/2 : ℝ)) (Set.Icc (0:ℝ) (0 + d)) :=
    fun x hx y _ hxy => Real.rpow_le_rpow hx.1 hxy (by norm_num)
  have h := hmono.sum_le_integral
  rw [integral_rpow (Or.inl (by norm_num))] at h
  rw [Fin.sum_univ_eq_sum_range (fun l => X l) d]
  have e : ∑ l ∈ Finset.range d, X l = ∑ i ∈ Finset.range d, (0 + (i:ℝ)) ^ (3/2:ℝ) + (d:ℝ) ^ (3/2:ℝ) := by
    have h1 := Finset.sum_range_succ (fun i : ℕ => (i:ℝ) ^ (3/2:ℝ)) d
    have h2 := Finset.sum_range_succ' (fun i : ℕ => (i:ℝ) ^ (3/2:ℝ)) d
    simp only [Nat.cast_zero] at h2
    rw [Real.zero_rpow (by norm_num), add_zero] at h2
    simp only [zero_add]
    rw [← h1, h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold X
    push_cast
    rfl
  rw [e]
  have e2 : (((0:ℝ) + d) ^ ((3/2:ℝ) + 1) - 0 ^ ((3/2:ℝ) + 1)) / ((3/2:ℝ) + 1) = 2 / 5 * (d:ℝ) ^ (5/2 : ℝ) := by
    rw [zero_add, Real.zero_rpow (by norm_num)]
    norm_num
    ring
  rw [e2] at h
  linarith

lemma xm_lim : Tendsto (fun d : ℕ => xm d / DD d) atTop (𝓝 (2/5)) := by
  have h1 : Tendsto (fun d : ℕ => (2/5 : ℝ) + 1 / d) atTop (𝓝 (2/5 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at h1
  have e : ∀ d : ℕ, 0 < d → (d:ℝ) ^ (5/2 : ℝ) = d * DD d := by
    intro d hd
    have : (0:ℝ) < d := by exact_mod_cast hd
    unfold DD
    rw [show (5/2:ℝ) = 1 + 3/2 by norm_num, Real.rpow_add this, Real.rpow_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hD := DD_pos hd
    have := sum_X_lower d
    rw [e d hd] at this
    unfold xm
    rw [div_div, le_div_iff₀ (by positivity)]
    exact this
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hD := DD_pos hd
    have := sum_X_upper d
    rw [e d hd] at this
    unfold xm
    rw [div_div, div_le_iff₀ (by positivity)]
    refine this.trans (le_of_eq ?_)
    rw [show (d:ℝ) ^ (3/2:ℝ) = DD d from rfl]
    field_simp

lemma sum_cubes (d : ℕ) : ∑ l : Fin d, X l ^ 2 = ((d:ℝ) * (d + 1) / 2) ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun l => X l ^ 2) d]
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, X_sq]
    push_cast
    ring

lemma xq_lim : Tendsto (fun d : ℕ => xq d / DD d ^ 2) atTop (𝓝 (1/4)) := by
  have h1 : Tendsto (fun d : ℕ => ((1 : ℝ) + 1 / d) ^ 2 / 4) atTop (𝓝 ((1 + 0) ^ 2 / 4)) :=
    ((tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).pow 2).div_const 4
  norm_num at h1
  norm_num
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  unfold xq
  rw [sum_cubes, DD_sq]
  field_simp
  try ring

lemma xv_lim : Tendsto (fun d : ℕ => xv d / DD d ^ 2) atTop (𝓝 (9/100)) := by
  have h := xq_lim.sub (xm_lim.pow 2)
  norm_num at h
  norm_num
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [xv_eq hd, div_pow, sub_div]

lemma log_ratio : Tendsto (fun m : ℕ => Real.log ((m + 1 : ℕ):ℝ) / (Real.log m + 1)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun m : ℕ => Real.log (m:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 := ((Real.tendsto_log_nat_add_one_sub_log.sub_const 1).div_atTop hlog).const_add 1
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  push_cast
  field_simp
  ring

lemma ratio_lim : Tendsto (fun m : ℕ => (m:ℝ) / ((m + 1 : ℕ):ℝ)) atTop (𝓝 1) := by
  simpa using tendsto_natCast_div_add_atTop (1:ℝ)

lemma low_lim : Tendsto (fun m : ℕ => Real.sqrt (Real.log ((m + 1 : ℕ):ℝ)) *
    (m * (1 / Real.sqrt (xv (m + 1) * (Real.log m + 1) / m)))) atTop (𝓝 (10/3)) := by
  have h1 := (log_ratio.mul (ratio_lim.pow 3)).div (xv_lim.comp (tendsto_add_atTop_nat 1)) (by norm_num)
  have h2 := (Real.continuous_sqrt.tendsto _).comp h1
  have e : Real.sqrt (1 * 1 ^ 3 / (9/100)) = 10/3 := by
    rw [show (1 * 1 ^ 3 / (9/100) : ℝ) = (10/3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e] at h2
  refine h2.congr' ?_
  have hx : ∀ᶠ m : ℕ in atTop, 0 < xv (m + 1) / DD (m + 1) ^ 2 :=
    (xv_lim.comp (tendsto_add_atTop_nat 1)).eventually (lt_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop 1, hx] with m hm hx
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hL0 : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hD : 0 < DD (m + 1) := DD_pos (by omega)
  have hxv : 0 < xv (m + 1) := by
    rwa [lt_div_iff₀ (by positivity), zero_mul] at hx
  have hL : 0 ≤ Real.log ((m + 1 : ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + 1))
  have e1 : (m:ℝ) * (1 / Real.sqrt (xv (m + 1) * (Real.log m + 1) / m)) =
      Real.sqrt ((m:ℝ) ^ 2 / (xv (m + 1) * (Real.log m + 1) / m)) := by
    rw [Real.sqrt_div (sq_nonneg (m:ℝ)), Real.sqrt_sq hm'.le]; ring
  rw [e1, ← Real.sqrt_mul hL]
  simp only [Function.comp_apply, Pi.div_apply]
  congr 1
  have hd3 := DD_sq (m + 1)
  rw [hd3]
  have : (0:ℝ) < ((m + 1 : ℕ):ℝ) := by positivity
  field_simp

noncomputable def et (d : ℕ) : ℝ := (d:ℝ) ^ (-(1/4) : ℝ)

lemma et_lim : Tendsto et atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop

lemma R_lim : Tendsto (fun d : ℕ => 1 / Real.sqrt (xv d / DD d ^ 2 - 4 * et d) + 4096 * et d +
    2 / ((d : ℕ) * et d ^ 3)) atTop (𝓝 (10/3)) := by
  have h1 := (xv_lim.sub (et_lim.const_mul 4)).sqrt
  have e : Real.sqrt (9/100 - 4 * 0) = 3/10 := by
    rw [show (9/100 - 4 * 0 : ℝ) = (3/10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e] at h1
  have h2 := ((h1.inv₀ (by norm_num)).add (et_lim.const_mul 4096)).add (et_lim.const_mul 2)
  norm_num at h2
  refine Tendsto.congr' ?_ h2
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he : 0 < et d := Real.rpow_pos_of_pos hd' _
  have h4 : (d:ℝ) * et d ^ 4 = 1 := by
    unfold et
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd'.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ hd'.ne']
  have : 2 / ((d:ℝ) * et d ^ 3) = 2 * et d := by
    rw [div_eq_iff (by positivity)]
    linear_combination (-2) * h4
  rw [this, one_div]

noncomputable def ss (d : ℕ) : ℝ := Real.log d - Real.log (Real.log d)

lemma logd_lim : Tendsto (fun d : ℕ => Real.log (d:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma loglog : Tendsto (fun d : ℕ => Real.log (Real.log (d:ℝ)) / Real.log d) atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp logd_lim

lemma alg {m d L l R P s : ℝ} (hm : 0 < m) (hd : 0 < d) (hL : 0 < L) (hs : 0 < s) (hsl : s = L - l) :
    Real.sqrt L * (Real.sqrt m * (1 / (d * Real.sqrt d) * R) * (m * (1 / Real.sqrt s) + P * (d / L))) =
    R * Real.sqrt (m / d) * (m / d * Real.sqrt ((1 - l / L)⁻¹) + P / Real.sqrt L) := by
  have e1 : (1 - l / L)⁻¹ = L / s := by rw [hsl]; field_simp
  rw [e1, Real.sqrt_div hm.le, Real.sqrt_div hL.le]
  have h1 : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  have h2 : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have h3 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have e2 : P * (d / L) = P * d / Real.sqrt L ^ 2 := by rw [Real.sq_sqrt hL.le]; ring
  rw [e2]
  field_simp

lemma DD_eq {d : ℕ} (hd : 0 < d) : DD d = d * Real.sqrt d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  unfold DD
  rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hd', Real.rpow_one, Real.sqrt_eq_rpow]

lemma ss_pos {d : ℕ} (hL : 1 < Real.log (d:ℝ)) : 0 < ss d := by
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (d:ℝ))
  unfold ss
  linarith

lemma exp_ss {d : ℕ} (hd : 0 < d) (hL : 1 < Real.log (d:ℝ)) : Real.exp (ss d) = d / Real.log d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  unfold ss
  rw [Real.exp_sub, Real.exp_log hd', Real.exp_log (by linarith)]

lemma up_lim : Tendsto (fun m : ℕ => Real.sqrt (Real.log ((m + 1 : ℕ):ℝ)) *
    (Real.sqrt m * (1 / DD (m + 1) * (1 / Real.sqrt (xv (m + 1) / DD (m + 1) ^ 2 - 4 * et (m + 1)) +
        4096 * et (m + 1) + 2 / ((m + 1 : ℕ) * et (m + 1) ^ 3))) *
        (m * (1 / Real.sqrt (ss (m + 1))) + Real.sqrt Real.pi * Real.exp (ss (m + 1))))) atTop
    (𝓝 (10/3)) := by
  have h1 := R_lim.comp (tendsto_add_atTop_nat 1)
  have h2 := ratio_lim.sqrt
  have h3 := (((loglog.const_sub 1).inv₀ (by norm_num)).sqrt).comp (tendsto_add_atTop_nat 1)
  have hsq : Tendsto (fun d : ℕ => Real.sqrt (Real.log (d:ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp logd_lim
  have h4 := (hsq.const_div_atTop (Real.sqrt Real.pi)).comp (tendsto_add_atTop_nat 1)
  have h5 := (h1.mul h2).mul ((ratio_lim.mul h3).add h4)
  have e : 10 / 3 * Real.sqrt 1 * (1 * Real.sqrt ((1 - 0)⁻¹) + 0) = 10 / 3 := by norm_num
  rw [e] at h5
  refine h5.congr' ?_
  have hev : ∀ᶠ m : ℕ in atTop, 1 < Real.log ((m + 1 : ℕ):ℝ) :=
    (logd_lim.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop 1)
  filter_upwards [eventually_ge_atTop 1, hev] with m hm hL
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [DD_eq (by omega), exp_ss (by omega) hL, alg hm' (by positivity) (by linarith) (ss_pos hL) rfl,
    ← DD_eq (by omega)]
  rfl


lemma bounds (μ : (d : ℕ) → Measure (Mat d)) (hμ : ∀ d, 0 < d → IsHaarLaw d (μ d)) :
    ∀ᶠ m : ℕ in atTop, expectedMinimumWeight (m + 1) (μ (m + 1)) < ⊤ ∧
      m * (1 / Real.sqrt (xv (m + 1) * (Real.log m + 1) / m)) ≤
        (expectedMinimumWeight (m + 1) (μ (m + 1))).toReal ∧
      (expectedMinimumWeight (m + 1) (μ (m + 1))).toReal ≤
       Real.sqrt m * (1 / DD (m + 1) * (1 / Real.sqrt (xv (m + 1) / DD (m + 1) ^ 2 - 4 * et (m + 1)) +
        4096 * et (m + 1) + 2 / ((m + 1 : ℕ) * et (m + 1) ^ 3))) *
        (m * (1 / Real.sqrt (ss (m + 1))) + Real.sqrt Real.pi * Real.exp (ss (m + 1))) := by
  have hev : ∀ᶠ m : ℕ in atTop, 1 < Real.log ((m + 1 : ℕ):ℝ) :=
    (logd_lim.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop 1)
  have hx : ∀ᶠ m : ℕ in atTop, 0 < xv (m + 1) / DD (m + 1) ^ 2 :=
    (xv_lim.comp (tendsto_add_atTop_nat 1)).eventually (lt_mem_nhds (by norm_num))
  have hlim := xv_lim.sub (et_lim.const_mul 4)
  have hw : ∀ᶠ m : ℕ in atTop, 0 < xv (m + 1) / DD (m + 1) ^ 2 - 4 * et (m + 1) :=
    (hlim.comp (tendsto_add_atTop_nat 1)).eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hev, hx, hw, eventually_ge_atTop 7] with m hL hx hw hm
  have hD : 0 < DD (m + 1) := DD_pos (by omega)
  have hxv : 0 < xv (m + 1) := by
    rwa [lt_div_iff₀ (by positivity), zero_mul] at hx
  have hd : (1:ℝ) ≤ ((m + 1 : ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
  have he : 0 < et (m + 1) := Real.rpow_pos_of_pos (by linarith) _
  have he1 : et (m + 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd (by norm_num)
  have h1 := exp_lower (by omega) (hμ (m + 1) (by omega)) (hμ m (by omega)) hxv
  have h2 := exp_upper (by omega) (hμ (m + 1) (by omega)) (hμ m (by omega)) (ss_pos hL) he he1 hw
  have htop := h2.trans_lt ENNReal.ofReal_lt_top
  refine ⟨htop, ?_, ?_⟩
  · exact (ENNReal.ofReal_le_iff_le_toReal htop.ne).1 h1
  · refine ENNReal.toReal_le_of_le_ofReal ?_ h2
    have := Real.sqrt_pos.2 hw
    positivity

end MST

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14091.main := by
  intro μ hμ
  have hb := MST.bounds μ hμ
  refine ⟨10 / 3, by norm_num, ?_, ?_⟩
  · have h := Filter.eventually_map (f := Filter.atTop) (m := fun m : ℕ => m + 1)
      (P := fun d => OMA.S_arxiv_2611_14091.expectedMinimumWeight d (μ d) < ⊤)
    rw [Filter.map_add_atTop_eq_nat 1] at h
    exact h.2 (hb.mono fun m h => h.1)
  · rw [← Filter.tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' MST.low_lim MST.up_lim ?_ ?_
    · exact hb.mono fun m h => mul_le_mul_of_nonneg_left h.2.1 (Real.sqrt_nonneg _)
    · exact hb.mono fun m h => mul_le_mul_of_nonneg_left h.2.2 (Real.sqrt_nonneg _)
