import OMAStatements.S_arxiv_2411_12917

-- Credit: @devallibus
-- Resolution of arXiv:2411.12917: Every graph G on n vertices whose complement
-- has at most n - 3 edges satisfies q(G) = 2.

open scoped BigOperators Topology
open Matrix Filter

namespace OMA.Arxiv241112917


/-- A real-valued function on a real vector space is polynomial along every line. -/
def IsLinePoly {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V → ℝ) : Prop :=
  ∀ x y : V, ∃ p : Polynomial ℝ, ∀ t : ℝ, f (x + t • y) = p.eval t

lemma isLinePoly_const {V : Type*} [AddCommGroup V] [Module ℝ V] (c : ℝ) :
    IsLinePoly (fun _ : V => c) :=
  fun _ _ => ⟨Polynomial.C c, fun _ => by simp⟩

lemma isLinePoly_linear {V : Type*} [AddCommGroup V] [Module ℝ V] (L : V →ₗ[ℝ] ℝ) :
    IsLinePoly L := by
  intro x y
  refine ⟨Polynomial.C (L x) + Polynomial.C (L y) * Polynomial.X, fun t => ?_⟩
  simp only [map_add, map_smul, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

lemma IsLinePoly.add {V : Type*} [AddCommGroup V] [Module ℝ V] {f g : V → ℝ}
    (hf : IsLinePoly f) (hg : IsLinePoly g) : IsLinePoly (fun x => f x + g x) := by
  intro x y
  obtain ⟨p, hp⟩ := hf x y
  obtain ⟨q, hq⟩ := hg x y
  exact ⟨p + q, fun t => by simp [hp t, hq t]⟩

lemma IsLinePoly.sub {V : Type*} [AddCommGroup V] [Module ℝ V] {f g : V → ℝ}
    (hf : IsLinePoly f) (hg : IsLinePoly g) : IsLinePoly (fun x => f x - g x) := by
  intro x y
  obtain ⟨p, hp⟩ := hf x y
  obtain ⟨q, hq⟩ := hg x y
  exact ⟨p - q, fun t => by simp [hp t, hq t]⟩

lemma IsLinePoly.neg {V : Type*} [AddCommGroup V] [Module ℝ V] {f : V → ℝ}
    (hf : IsLinePoly f) : IsLinePoly (fun x => -f x) := by
  intro x y
  obtain ⟨p, hp⟩ := hf x y
  exact ⟨-p, fun t => by simp [hp t]⟩

lemma IsLinePoly.mul {V : Type*} [AddCommGroup V] [Module ℝ V] {f g : V → ℝ}
    (hf : IsLinePoly f) (hg : IsLinePoly g) : IsLinePoly (fun x => f x * g x) := by
  intro x y
  obtain ⟨p, hp⟩ := hf x y
  obtain ⟨q, hq⟩ := hg x y
  exact ⟨p * q, fun t => by simp [hp t, hq t]⟩

lemma isLinePoly_finset_sum {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) {f : ι → V → ℝ} (hf : ∀ i ∈ s, IsLinePoly (f i)) :
    IsLinePoly (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLinePoly_const 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isLinePoly_finset_prod {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) {f : ι → V → ℝ} (hf : ∀ i ∈ s, IsLinePoly (f i)) :
    IsLinePoly (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLinePoly_const 1
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Simultaneous nonvanishing for finitely many line-polynomial functions on a real module. -/
lemma exists_forall_ne_zero_of_isLinePoly {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (f : ι → V → ℝ) (hpoly : ∀ i ∈ s, IsLinePoly (f i))
    (hne : ∀ i ∈ s, ∃ x : V, f i x ≠ 0) :
    ∃ x : V, ∀ i ∈ s, f i x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | insert a s ha ih =>
    let tset : Finset ι := insert a s
    obtain ⟨x₀, hx₀⟩ := ih (fun i hi => hpoly i (Finset.mem_insert_of_mem hi))
      (fun i hi => hne i (Finset.mem_insert_of_mem hi))
    obtain ⟨x₁, hx₁⟩ := hne a (Finset.mem_insert_self a s)
    choose p hp using fun i : ↥tset => hpoly i.1 i.2 x₀ (x₁ - x₀)
    have hp_ne : ∀ i : ↥tset, p i ≠ 0 := by
      rintro ⟨i, hi⟩ h0
      rcases Finset.mem_insert.mp hi with rfl | his
      · have h1 := hp ⟨i, hi⟩ 1
        simp only [one_smul, add_sub_cancel, h0, Polynomial.eval_zero] at h1
        exact hx₁ h1
      · have h0' := hp ⟨i, hi⟩ 0
        simp only [zero_smul, add_zero, h0, Polynomial.eval_zero] at h0'
        exact hx₀ i his h0'
    let bad : Finset ℝ := Finset.univ.biUnion fun i : ↥tset => (p i).roots.toFinset
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨x₀ + t • (x₁ - x₀), fun i hi => ?_⟩
    rw [hp ⟨i, hi⟩ t]
    intro hroot
    apply ht
    rw [Finset.mem_biUnion]
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (hp_ne ⟨i, hi⟩)).mpr hroot)⟩

lemma isLinePoly_det {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (M : V → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, IsLinePoly (fun v => M v i j)) :
    IsLinePoly (fun v => (M v).det) := by
  simp_rw [Matrix.det_apply']
  refine isLinePoly_finset_sum _ fun σ _ => ?_
  refine (isLinePoly_const (Equiv.Perm.sign σ : ℝ)).mul ?_
  exact isLinePoly_finset_prod _ fun i _ => hM (σ i) i

lemma isLinePoly_adjugate {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (M : V → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, IsLinePoly (fun v => M v i j)) (i j : Fin n) :
    IsLinePoly (fun v => (M v).adjugate i j) := by
  simp_rw [Matrix.adjugate_apply]
  refine isLinePoly_det _ fun a b => ?_
  by_cases ha : a = j
  · subst ha
    by_cases hb : b = i
    · subst hb; simpa using isLinePoly_const 1
    · simpa [hb] using isLinePoly_const 0
  · simpa [ha] using hM a b

/-- Skew-symmetric matrices form a real submodule. -/
def skewSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {K | Kᵀ = -K}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change Aᵀ = -A at hA
    change Bᵀ = -B at hB
    ext i j
    have ha := congrArg (fun M => M i j) hA
    have hb := congrArg (fun M => M i j) hB
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.add_apply] at ha hb ⊢
    rw [ha, hb]; ring
  smul_mem' c {A} hA := by
    change Aᵀ = -A at hA
    ext i j
    have ha := congrArg (fun M => M i j) hA
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at ha ⊢
    rw [ha]; ring

lemma dotProduct_mulVec_skew {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : Kᵀ = -K)
    (v : Fin n → ℝ) : dotProduct v (K *ᵥ v) = 0 := by
  have h1 : dotProduct v (K *ᵥ v) = - dotProduct v (K *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hk := congrArg (fun M => M i j) hK
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hk
    rw [hk]; ring
  linarith

lemma det_one_add_skew_ne_zero {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : Kᵀ = -K) :
    (1 + K).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hdot : dotProduct v ((1 + K) *ᵥ v) = 0 := by rw [hv0, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_mulVec_skew hK, add_zero] at hdot
  change ∑ j, v j * v j = 0 at hdot
  have hall : ∀ i, v i = 0 := fun i => by
    have hle : v i * v i ≤ ∑ j, v j * v j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
    exact mul_self_eq_zero.mp (le_antisymm (hle.trans_eq hdot) (mul_self_nonneg (v i)))
  exact hv_ne (funext hall)

/-- The Cayley transform `(det (1 + K))⁻¹ • ((1 - K) * adjugate (1 + K))`. -/
noncomputable def cayley {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((1 + K).det)⁻¹ • ((1 - K) * (1 + K).adjugate)

lemma one_add_mul_cayley {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hdet : (1 + K).det ≠ 0) :
    (1 + K) * cayley K = 1 - K := by
  unfold cayley
  have hcomm : (1 + K) * (1 - K) = (1 - K) * (1 + K) := by noncomm_ring
  calc (1 + K) * (((1 + K).det)⁻¹ • ((1 - K) * (1 + K).adjugate))
      = ((1 + K).det)⁻¹ • (((1 + K) * (1 - K)) * (1 + K).adjugate) := by
          rw [Matrix.mul_smul, Matrix.mul_assoc]
    _ = ((1 + K).det)⁻¹ • ((1 - K) * ((1 + K) * (1 + K).adjugate)) := by
          rw [hcomm, Matrix.mul_assoc]
    _ = ((1 + K).det)⁻¹ • ((1 - K) * ((1 + K).det • 1)) := by
          rw [Matrix.mul_adjugate]
    _ = (1 - K) := by
          rw [Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hdet, one_smul]

lemma cayley_mul_one_add {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hdet : (1 + K).det ≠ 0) :
    cayley K * (1 + K) = 1 - K := by
  unfold cayley
  rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, inv_mul_cancel₀ hdet, one_smul]

lemma cayley_zero (n : ℕ) : cayley (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simpa using cayley_mul_one_add (K := (0 : Matrix (Fin n) (Fin n) ℝ)) (by simp)

lemma cayley_orthogonal {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : Kᵀ = -K) :
    (cayley K)ᵀ * cayley K = 1 ∧ cayley K * (cayley K)ᵀ = 1 := by
  have hdet : (1 + K).det ≠ 0 := det_one_add_skew_ne_zero hK
  have h1 : (1 + K) * cayley K = 1 - K := one_add_mul_cayley hdet
  have h1T : (cayley K)ᵀ * (1 - K) = 1 + K := by
    have ht := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one, hK] at ht
    have e1 : (1 : Matrix (Fin n) (Fin n) ℝ) + -K = 1 - K := (sub_eq_add_neg 1 K).symm
    have e2 : ((1 : Matrix (Fin n) (Fin n) ℝ) - K)ᵀ = 1 + K := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, hK, sub_neg_eq_add]
    rw [e1, e2] at ht
    exact ht
  have hleft : (cayley K)ᵀ * cayley K = 1 := by
    have hmul : (cayley K)ᵀ * ((1 + K) * cayley K) = (cayley K)ᵀ * (1 - K) :=
      congrArg ((cayley K)ᵀ * ·) h1
    rw [h1T] at hmul
    have hcomm : (1 + K) * cayley K = cayley K * (1 + K) := by
      rw [h1, cayley_mul_one_add hdet]
    rw [hcomm, ← Matrix.mul_assoc] at hmul
    have hinv : (1 + K) * (((1 + K).det)⁻¹ • (1 + K).adjugate) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    have hm2 := congrArg (· * (((1 + K).det)⁻¹ • (1 + K).adjugate)) hmul
    rw [Matrix.mul_assoc, hinv, Matrix.mul_one] at hm2
    exact hm2
  exact ⟨hleft, mul_eq_one_comm.mp hleft⟩

/-- Conjugation of `P₀` by `cayley K`. -/
noncomputable def conjCayley {n : ℕ} (P₀ K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  cayley K * P₀ * (cayley K)ᵀ

lemma conjCayley_zero {n : ℕ} (P₀ : Matrix (Fin n) (Fin n) ℝ) : conjCayley P₀ 0 = P₀ := by
  simp [conjCayley, cayley_zero]

lemma conjCayley_symm_idem_trace {n : ℕ} {P₀ K : Matrix (Fin n) (Fin n) ℝ}
    (hPs : P₀.IsSymm) (hPi : P₀ * P₀ = P₀) (hK : Kᵀ = -K) :
    (conjCayley P₀ K).IsSymm ∧
    conjCayley P₀ K * conjCayley P₀ K = conjCayley P₀ K ∧
    (conjCayley P₀ K).trace = P₀.trace := by
  obtain ⟨hoL, _⟩ := cayley_orthogonal hK
  refine ⟨?_, ?_, ?_⟩
  · unfold conjCayley Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPs.eq, Matrix.mul_assoc]
  · unfold conjCayley
    calc (cayley K * P₀ * (cayley K)ᵀ) * (cayley K * P₀ * (cayley K)ᵀ)
        = cayley K * P₀ * ((cayley K)ᵀ * cayley K) * P₀ * (cayley K)ᵀ := by
            noncomm_ring
      _ = cayley K * (P₀ * P₀) * (cayley K)ᵀ := by
            rw [hoL, Matrix.mul_one]; noncomm_ring
      _ = cayley K * P₀ * (cayley K)ᵀ := by rw [hPi]
  · unfold conjCayley
    rw [Matrix.trace_mul_cycle (cayley K) P₀ (cayley K)ᵀ, hoL, Matrix.one_mul]

lemma contDiff_finset_sum_real {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : E => (0 : ℝ))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contDiff_finset_prod_real {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : E => (1 : ℝ))
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma hasStrictFDerivAt_finset_sum_real {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} {f' : ι → E →L[ℝ] ℝ} {x₀ : E}
    (hf : ∀ i ∈ s, HasStrictFDerivAt (f i) (f' i) x₀) :
    HasStrictFDerivAt (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasStrictFDerivAt_const (0 : ℝ) x₀
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma hasDerivAt_finset_sum_real {ι : Type*}
    (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t₀ : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t₀ (0 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuousAt_finset_sum_real {ι : Type*}
    (s : Finset ι) {f : ι → ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) t₀) :
    ContinuousAt (fun t => ∑ i ∈ s, f i t) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuousAt_finset_prod_real {ι : Type*}
    (s : Finset ι) {f : ι → ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) t₀) :
    ContinuousAt (fun t => ∏ i ∈ s, f i t) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma tendsto_finset_sum_nhdsWithin {ι : Type*}
    (s : Finset ι) {f : ι → ℝ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) (𝓝[≠] (0 : ℝ)) (𝓝 (l i))) :
    Tendsto (fun t => ∑ i ∈ s, f i t) (𝓝[≠] (0 : ℝ)) (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contDiff_det_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {M : E → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => M x i j)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (M x).det) := by
  simp_rw [Matrix.det_apply']
  refine contDiff_finset_sum_real _ fun σ _ => ?_
  exact contDiff_const.mul (contDiff_finset_prod_real _ fun i _ => hM (σ i) i)

lemma contDiff_adjugate_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {M : E → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => M x i j))
    (i j : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (fun x => (M x).adjugate i j) := by
  simp_rw [Matrix.adjugate_apply]
  refine contDiff_det_real fun a b => ?_
  by_cases ha : a = j
  · subst ha
    by_cases hb : b = i
    · subst hb; simpa using contDiff_const
    · simpa [hb] using contDiff_const
  · simpa [ha] using hM a b

lemma hasStrictFDerivAt_cayley_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (M : E → Matrix (Fin n) (Fin n) ℝ)
    (hM_lin : ∀ i j, ∃ φ : E →L[ℝ] ℝ, ∀ x, M x i j = φ x) (i j : Fin n) :
    ∃ φ : E →L[ℝ] ℝ, (∀ x, M x i j = φ x) ∧
      HasStrictFDerivAt (fun x => cayley (M x) i j) ((-2 : ℝ) • φ) 0 := by
  choose φ hφ using hM_lin
  have hφ_eq : ∀ a b, (fun x => M x a b) = ⇑(φ a b) := fun a b => funext (hφ a b)
  have hM0 : M 0 = 0 := by ext a b; simp [hφ]
  have hM_smul : ∀ (s : ℝ) (q : E), M (s • q) = s • M q := fun s q => by
    ext a b; simp [hφ, map_smul, smul_eq_mul]
  have hM_cd : ∀ a b : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun x : E => M x a b) := fun a b => by
    rw [hφ_eq a b]; exact (φ a b).contDiff
  have h1_cd : ∀ a b : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun x : E => (1 + M x) a b) := fun a b =>
    contDiff_const.add (hM_cd a b)
  have hdet_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : E => (1 + M x).det) := contDiff_det_real h1_cd
  have hdet0 : (1 + M 0).det ≠ 0 := by simp [hM0]
  have hstrict : ∀ a b : Fin n,
      HasStrictFDerivAt (fun x : E => cayley (M x) a b)
        (fderiv ℝ (fun x : E => cayley (M x) a b) 0) 0 := by
    intro a b
    have hmul_ab : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : E => ((1 - M x) * (1 + M x).adjugate) a b) := by
      simp_rw [Matrix.mul_apply]
      refine contDiff_finset_sum_real _ fun k _ => ?_
      have hsub_ak : ContDiff ℝ (⊤ : ℕ∞) (fun x : E => (1 - M x) a k) :=
        contDiff_const.sub (hM_cd a k)
      exact hsub_ak.mul (contDiff_adjugate_real h1_cd k b)
    have hcd_ab : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : E => cayley (M x) a b) 0 := by
      simpa [cayley, Matrix.smul_apply, smul_eq_mul] using
        (hdet_cd.contDiffAt.inv hdet0).mul hmul_ab.contDiffAt
    exact hcd_ab.hasStrictFDerivAt (by simp)
  refine ⟨φ i j, hφ i j, ?_⟩
  suffices hfd : fderiv ℝ (fun x : E => cayley (M x) i j) 0 = (-2 : ℝ) • φ i j by
    simpa [hfd] using hstrict i j
  ext q
  have hline : ∀ a b, HasDerivAt (fun s : ℝ => cayley (M (s • q)) a b)
      (fderiv ℝ (fun x : E => cayley (M x) a b) 0 q) 0 := fun a b => by
    have hsq : HasDerivAt (fun s : ℝ => s • q) q 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const q
    have hst := (hstrict a b).hasFDerivAt
    rw [show (0 : E) = (0 : ℝ) • q by simp] at hst
    have hst0 := hst.comp_hasDerivAt (0 : ℝ) hsq
    rw [zero_smul] at hst0
    exact hst0
  have hlhs : HasDerivAt (fun s : ℝ => ((1 + M (s • q)) * cayley (M (s • q))) i j)
      (M q i j + fderiv ℝ (fun x : E => cayley (M x) i j) 0 q) 0 := by
    simp_rw [Matrix.mul_apply, hM_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hsum := hasDerivAt_finset_sum_real Finset.univ
      (f := fun k (s : ℝ) => ((1 : Matrix (Fin n) (Fin n) ℝ) i k + s * M q i k) * cayley (s • M q) k j)
      (f' := fun k => M q i k * cayley ((0 : ℝ) • M q) k j +
        ((1 : Matrix (Fin n) (Fin n) ℝ) i k + 0 * M q i k) *
          fderiv ℝ (fun x : E => cayley (M x) k j) 0 q)
      (t₀ := 0) (fun k _ => by
        have hA : HasDerivAt (fun s : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) i k + s * M q i k) (M q i k) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (M q i k)).const_add ((1 : Matrix (Fin n) (Fin n) ℝ) i k)
        have hB : HasDerivAt (fun s : ℝ => cayley (s • M q) k j)
            (fderiv ℝ (fun x : E => cayley (M x) k j) 0 q) 0 := by
          simpa [hM_smul] using hline k j
        exact hA.mul hB)
    have hval : (∑ k : Fin n, (M q i k * cayley ((0 : ℝ) • M q) k j +
        ((1 : Matrix (Fin n) (Fin n) ℝ) i k + 0 * M q i k) *
          fderiv ℝ (fun x : E => cayley (M x) k j) 0 q)) =
        M q i j + fderiv ℝ (fun x : E => cayley (M x) i j) 0 q := by
      simp only [zero_smul, cayley_zero, zero_mul, add_zero, Matrix.one_apply, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro h; exact False.elim (h (Finset.mem_univ _))
    rwa [hval] at hsum
  have hdet_line : Continuous (fun s : ℝ => (1 + M (s • q)).det) :=
    hdet_cd.continuous.comp (continuous_id.smul continuous_const)
  have hev : (fun s : ℝ => ((1 : Matrix (Fin n) (Fin n) ℝ) - M (s • q)) i j) =ᶠ[𝓝 0]
      (fun s : ℝ => ((1 + M (s • q)) * cayley (M (s • q))) i j) := by
    have hnhds : ∀ᶠ s : ℝ in 𝓝 0, (1 + M (s • q)).det ≠ 0 :=
      hdet_line.continuousAt.eventually_ne (by simp [hM0])
    exact hnhds.mono fun s hs => by dsimp only; rw [one_add_mul_cayley hs]
  have hrhs : HasDerivAt (fun s : ℝ => ((1 : Matrix (Fin n) (Fin n) ℝ) - M (s • q)) i j) (-M q i j) 0 := by
    simp_rw [hM_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (M q i j)).const_sub _
  have heq := (hlhs.congr_of_eventuallyEq hev).unique hrhs
  simp only [_root_.smul_apply, smul_eq_mul, ← hφ i j]
  linarith

/-- Flat-space Cayley IFT curve with entrywise scalar derivatives. -/
lemma cayley_ift_curve {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (u v : E → Fin n)
    (hP₀ : ∀ e : E, P₀ (u e) (v e) = 0)
    (hsurj : Function.Surjective (fun K : skewSubmodule n =>
      fun e : E => 2 * (P₀ * K.1 - K.1 * P₀) (u e) (v e)))
    (K₀ : skewSubmodule n)
    (hK₀ : ∀ e : E, 2 * (P₀ * K₀.1 - K₀.1 * P₀) (u e) (v e) = 0) :
    ∃ K : ℝ → skewSubmodule n,
      K 0 = 0 ∧
      (∀ i j : Fin n, HasDerivAt (fun t => conjCayley P₀ (K t).1 i j)
        (2 * (P₀ * K₀.1 - K₀.1 * P₀) i j) 0) ∧
      (∀ᶠ t : ℝ in 𝓝 0, ∀ e : E, conjCayley P₀ (K t).1 (u e) (v e) = 0) := by
  let Λ : skewSubmodule n →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun K e => 2 * (P₀ * K.1 - K.1 * P₀) (u e) (v e)
      map_add' := fun A B => by
        ext e
        simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul,
          Matrix.sub_apply, Matrix.add_apply, Pi.add_apply]
        ring
      map_smul' := fun c A => by
        ext e
        simp only [Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
        ring }
  obtain ⟨L, hL⟩ := Module.projective_lifting_property Λ LinearMap.id hsurj
  let M_of : ℝ × (E → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun p => p.1 • K₀.1 + (L p.2).1
  have hM_skew : ∀ p, (M_of p)ᵀ = - M_of p := fun p => (p.1 • K₀ + L p.2).2
  have hM0 : M_of 0 = 0 := by simp [M_of]
  have hM_lin : ∀ i j : Fin n, ∃ φ : ℝ × (E → ℝ) →L[ℝ] ℝ, ∀ p, M_of p i j = φ p := fun i j => by
    let lmap : (E → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y => (L y).1 i j
        map_add' := fun y₁ y₂ => by simp [map_add]
        map_smul' := fun c y => by simp [map_smul] }
    refine ⟨K₀.1 i j • ContinuousLinearMap.fst ℝ ℝ (E → ℝ) +
      lmap.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (E → ℝ)), fun p => ?_⟩
    change p.1 * K₀.1 i j + (L p.2).1 i j = K₀.1 i j * p.1 + (L p.2).1 i j
    ring
  choose φ hφ hcay_d using fun i j : Fin n => hasStrictFDerivAt_cayley_linear M_of hM_lin i j
  let D_ij : Fin n → Fin n → (ℝ × (E → ℝ) →L[ℝ] ℝ) := fun i j =>
    ∑ a : Fin n, ∑ b : Fin n,
      ((cayley (M_of 0) i a) • (P₀ a b • ((-2 : ℝ) • φ j b)) +
       (P₀ a b * cayley (M_of 0) j b) • ((-2 : ℝ) • φ i a))
  have hconj_d : ∀ i j : Fin n,
      HasStrictFDerivAt (fun p => conjCayley P₀ (M_of p) i j) (D_ij i j) (0, 0) := by
    intro i j
    have heq_fn : (fun p => conjCayley P₀ (M_of p) i j) =
        fun p => ∑ a : Fin n, ∑ b : Fin n, cayley (M_of p) i a * (P₀ a b * cayley (M_of p) j b) := by
      ext p
      simp only [conjCayley, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [heq_fn]
    have h00 : ((0 : ℝ), (0 : E → ℝ)) = 0 := rfl
    rw [h00]
    exact hasStrictFDerivAt_finset_sum_real Finset.univ fun a _ =>
      hasStrictFDerivAt_finset_sum_real Finset.univ fun b _ =>
        (hcay_d i a).mul ((hcay_d j b).const_mul (P₀ a b))
  have hconj_eval : ∀ (i j : Fin n) (p : ℝ × (E → ℝ)),
      D_ij i j p = 2 * (P₀ * M_of p - M_of p * P₀) i j := by
    intro i j p
    have hKT : ∀ a b, M_of p b a = - M_of p a b := fun a b =>
      congrArg (fun X => X a b) (hM_skew p)
    have hterm : ∀ a b : Fin n,
        ((cayley (M_of 0) i a • (P₀ a b • ((-2 : ℝ) • φ j b)) +
          (P₀ a b * cayley (M_of 0) j b) • ((-2 : ℝ) • φ i a))) p =
        (if i = a then (1 : ℝ) else 0) * (P₀ a b * (-2 * M_of p j b)) +
        (P₀ a b * if j = b then (1 : ℝ) else 0) * (-2 * M_of p i a) := by
      intro a b
      rw [hM0, cayley_zero]
      simp only [Matrix.one_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      rw [← hφ j b p, ← hφ i a p]
    have hd_expand : D_ij i j p = ∑ a : Fin n, ∑ b : Fin n,
        ((if i = a then (1 : ℝ) else 0) * (P₀ a b * (-2 * M_of p j b)) +
         (P₀ a b * if j = b then (1 : ℝ) else 0) * (-2 * M_of p i a)) := by
      dsimp only [D_ij]
      rw [_root_.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [_root_.sum_apply]
      exact Finset.sum_congr rfl fun b _ => hterm a b
    rw [hd_expand]
    have s1 : (∑ a : Fin n, ∑ b : Fin n,
        ((if i = a then (1 : ℝ) else 0) * (P₀ a b * (-2 * M_of p j b)) +
         (P₀ a b * if j = b then (1 : ℝ) else 0) * (-2 * M_of p i a))) =
        (∑ b : Fin n, P₀ i b * (-2 * M_of p j b)) + (∑ a : Fin n, P₀ a j * (-2 * M_of p i a)) := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single i]
        · simp
        · intro a _ hai; simp [Ne.symm hai]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [Ne.symm hbj]
        · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [s1]
    have s2 : ∑ a : Fin n, P₀ a j * (-2 * M_of p i a) = -2 * (M_of p * P₀) i j := by
      rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    have s3 : ∑ b : Fin n, P₀ i b * (-2 * M_of p j b) = 2 * (P₀ * M_of p) i j := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by rw [hKT b j]; ring
    rw [s2, s3, Matrix.sub_apply]; ring
  let Ψ : ℝ × (E → ℝ) → ℝ × (E → ℝ) := fun p =>
    (p.1, fun e => conjCayley P₀ (M_of p) (u e) (v e))
  have hΨ0 : Ψ (0, 0) = (0, 0) := by
    ext
    · rfl
    · rename_i e
      have : M_of (0, 0) = 0 := hM0
      simp [Ψ, this, conjCayley_zero, hP₀ e]
  have hΨ_deriv : HasStrictFDerivAt Ψ (ContinuousLinearEquiv.refl ℝ (ℝ × (E → ℝ)) :
      (ℝ × (E → ℝ)) →L[ℝ] (ℝ × (E → ℝ))) (0, 0) := by
    have h2 : HasStrictFDerivAt (fun p : ℝ × (E → ℝ) => fun e : E => conjCayley P₀ (M_of p) (u e) (v e))
        (ContinuousLinearMap.snd ℝ ℝ (E → ℝ)) (0, 0) := by
      refine (hasStrictFDerivAt_pi.mpr fun e => hconj_d (u e) (v e)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨t, y⟩ => funext fun e => ?_
      simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_snd']
      rw [hconj_eval (u e) (v e) (t, y)]
      have hlin : 2 * (P₀ * M_of (t, y) - M_of (t, y) * P₀) (u e) (v e) =
          t * (2 * (P₀ * K₀.1 - K₀.1 * P₀) (u e) (v e)) + Λ (L y) e := by
        simp only [M_of, Λ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        ring
      have hLy : Λ (L y) = y := congrFun (congrArg DFunLike.coe hL) y
      rw [hlin, hK₀ e, mul_zero, zero_add, hLy]
    exact ((ContinuousLinearMap.fst ℝ ℝ (E → ℝ)).hasStrictFDerivAt.prodMk h2).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  let inv := hΨ_deriv.localInverse Ψ (ContinuousLinearEquiv.refl ℝ (ℝ × (E → ℝ))) (0, 0)
  have hinv_deriv : HasStrictFDerivAt inv
      ((ContinuousLinearEquiv.refl ℝ (ℝ × (E → ℝ))).symm :
        (ℝ × (E → ℝ)) →L[ℝ] (ℝ × (E → ℝ))) (0, 0) := by
    simpa [hΨ0] using hΨ_deriv.to_localInverse
  have hinv0 : inv (0, 0) = (0, 0) := by
    simpa [inv, hΨ0] using hΨ_deriv.localInverse_apply_image
  have hinv_right : ∀ᶠ q : ℝ × (E → ℝ) in 𝓝 (0, 0), Ψ (inv q) = q := by
    simpa [inv, hΨ0] using hΨ_deriv.eventually_right_inverse
  let y_fn : ℝ → (E → ℝ) := fun t => (inv (t, 0)).2
  let K : ℝ → skewSubmodule n := fun t => t • K₀ + L (y_fn t)
  have hin_t : HasDerivAt (fun t : ℝ => (t, (0 : E → ℝ))) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : E → ℝ))
  have hinv_t := hinv_deriv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hin_t
  have hinv_t' : HasDerivAt (fun t : ℝ => inv (t, 0)) (1, 0) 0 := hinv_t
  have hy_deriv : HasDerivAt y_fn 0 0 :=
    (ContinuousLinearMap.snd ℝ ℝ (E → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hinv_t'
  have hp_t : HasDerivAt (fun t : ℝ => (t, y_fn t)) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk hy_deriv
  have hp_t0 : ((0 : ℝ), y_fn 0) = (0, 0) := by simp [y_fn, hinv0]
  refine ⟨K, ?_, ?_, ?_⟩
  · simp [K, y_fn, hinv0]
  · intro i j
    have hd1 := (hconj_d i j).hasFDerivAt
    rw [← hp_t0] at hd1
    have hd2 := hd1.comp_hasDerivAt 0 hp_t
    have heq_fn2 : (fun t => conjCayley P₀ (K t).1 i j) =
        ((fun p => conjCayley P₀ (M_of p) i j) ∘ fun t => (t, y_fn t)) := by
      ext t; simp [M_of, K]
    rw [heq_fn2]
    refine hd2.congr_deriv ?_
    rw [hconj_eval i j (1, 0)]
    have hM10 : M_of (1, 0) = K₀.1 := by simp [M_of]
    rw [hM10]
  · have hcont_in : Continuous (fun t : ℝ => (t, (0 : E → ℝ))) :=
      continuous_id.prodMk continuous_const
    have hev_t : ∀ᶠ t : ℝ in 𝓝 0, Ψ (inv (t, 0)) = (t, 0) :=
      hcont_in.continuousAt.eventually hinv_right
    refine hev_t.mono fun t ht e => ?_
    have h1 : (inv (t, 0)).1 = t := congrArg Prod.fst ht
    have h2 : (Ψ (inv (t, 0))).2 = 0 := congrArg Prod.snd ht
    have hM_eq : M_of (inv (t, 0)) = (K t).1 := by
      rcases h_eq : inv (t, 0) with ⟨s, z⟩
      have hs : s = t := by simpa [h_eq] using h1
      have hz : z = y_fn t := by simp [y_fn, h_eq]
      subst hs hz
      simp [M_of, K]
    have h2e := congrFun h2 e
    simpa [Ψ, hM_eq] using h2e

/-- A symmetric idempotent projector for `Hᶜ` with rank in `[3, n-1]`, nonparallel rows, and SSP. -/
structure IsGoodProj {n : ℕ} (H : SimpleGraph (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) : Prop where
  symm : P.IsSymm
  idem : P * P = P
  trace_ge : 3 ≤ P.trace
  trace_le : P.trace ≤ (n : ℝ) - 1
  diag_pos : ∀ i, 0 < P i i
  nonpar : ∀ i j, i ≠ j → P i j ^ 2 < P i i * P j j
  support : ∀ i j, i ≠ j → (P i j = 0 ↔ H.Adj i j)
  ssp : ∀ X : Matrix (Fin n) (Fin n) ℝ,
    X.IsSymm → (∀ i, X i i = 0) → (∀ i j, ¬ H.Adj i j → X i j = 0) → X * P = P * X → X = 0

lemma IsGoodProj.reindex {n : ℕ} {H H' : SimpleGraph (Fin n)} {P : Matrix (Fin n) (Fin n) ℝ}
    (h : IsGoodProj H P) (σ : Equiv.Perm (Fin n))
    (hH : ∀ i j, H'.Adj i j ↔ H.Adj (σ i) (σ j)) :
    IsGoodProj H' (P.submatrix σ σ) where
  symm := h.symm.submatrix σ
  idem := by rw [Matrix.submatrix_mul_equiv, h.idem]
  trace_ge := by
    have htr : (P.submatrix σ σ).trace = P.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp σ (fun i => P i i)
    linarith [h.trace_ge]
  trace_le := by
    have htr : (P.submatrix σ σ).trace = P.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp σ (fun i => P i i)
    linarith [h.trace_le]
  diag_pos := fun i => h.diag_pos (σ i)
  nonpar := fun i j hij => h.nonpar (σ i) (σ j) (σ.injective.ne hij)
  support := fun i j hij => (h.support (σ i) (σ j) (σ.injective.ne hij)).trans (hH i j).symm
  ssp := by
    intro X hXsymm hXdiag hXsupp hXP
    let Y := X.submatrix σ.symm σ.symm
    have hYsymm : Y.IsSymm := hXsymm.submatrix σ.symm
    have hYdiag : ∀ i, Y i i = 0 := fun i => hXdiag (σ.symm i)
    have hYsupp : ∀ i j, ¬ H.Adj i j → Y i j = 0 := fun i j hn =>
      hXsupp (σ.symm i) (σ.symm j) (by simpa [hH] using hn)
    have hPeq : (P.submatrix σ σ).submatrix σ.symm σ.symm = P := by ext i j; simp
    have hYP : Y * P = P * Y := by
      have h1 : (X * P.submatrix σ σ).submatrix σ.symm σ.symm =
          (P.submatrix σ σ * X).submatrix σ.symm σ.symm := by rw [hXP]
      rw [← Matrix.submatrix_mul_equiv X (P.submatrix σ σ) σ.symm σ.symm σ.symm,
          ← Matrix.submatrix_mul_equiv (P.submatrix σ σ) X σ.symm σ.symm σ.symm, hPeq] at h1
      exact h1
    have hY0 := h.ssp Y hYsymm hYdiag hYsupp hYP
    ext i j
    have := congrArg (fun M => M (σ i) (σ j)) hY0
    simpa [Y] using this

/-- Canonical ordered edge pairs `(i, j)` with `i < j` and `H.Adj i j`. -/
noncomputable def edgePairs {n : ℕ} (H : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  by classical exact Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2

def symmBasis {n : ℕ} (p : Fin n × Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1) then 1 else 0

lemma symmBasis_isSymm {n : ℕ} (p : Fin n × Fin n) : (symmBasis p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmBasis, Matrix.of_apply]
  split_ifs <;> tauto

noncomputable def symmOfVec {n : ℕ} (H : SimpleGraph (Fin n)) (y : ↥(edgePairs H) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ e : ↥(edgePairs H), y e • symmBasis e.1

lemma symmOfVec_apply_lt {n : ℕ} (H : SimpleGraph (Fin n)) (y : ↥(edgePairs H) → ℝ)
    {i j : Fin n} (hlt : i < j) (hadj : H.Adj i j) :
    symmOfVec H y i j = y ⟨(i, j), by classical simp [edgePairs, hlt, hadj]⟩ := by
  classical
  unfold symmOfVec
  rw [Matrix.sum_apply]
  have hmem : (i, j) ∈ edgePairs H := by simp [edgePairs, hlt, hadj]
  rw [Finset.sum_eq_single ⟨(i, j), hmem⟩]
  · simp [symmBasis]
  · rintro ⟨⟨a, b⟩, hab⟩ _ hne
    have hab' : a < b ∧ H.Adj a b := by simpa [edgePairs] using hab
    have hfalse : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hne rfl
      · exact lt_asymm hlt hab'.1
    simp [symmBasis, hfalse]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma symmOfVec_properties {n : ℕ} (H : SimpleGraph (Fin n)) (y : ↥(edgePairs H) → ℝ) :
    (symmOfVec H y).IsSymm ∧
    (∀ i, symmOfVec H y i i = 0) ∧
    (∀ i j, ¬ H.Adj i j → symmOfVec H y i j = 0) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [symmOfVec, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [show symmBasis e.1 j i = symmBasis e.1 i j from
      congrArg (fun M => M i j) (symmBasis_isSymm e.1)]
  · intro i
    simp only [symmOfVec, Matrix.sum_apply, Matrix.smul_apply, symmBasis, Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun ⟨⟨a, b⟩, hab⟩ _ => ?_
    have hab' : a < b := (by simpa [edgePairs] using hab : a < b ∧ H.Adj a b).1
    have : ¬ ((i = a ∧ i = b) ∨ (i = b ∧ i = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact lt_irrefl _ hab'
    simp [this]
  · intro i j hn
    simp only [symmOfVec, Matrix.sum_apply, Matrix.smul_apply, symmBasis, Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun ⟨⟨a, b⟩, hab⟩ _ => ?_
    have hab' : a < b ∧ H.Adj a b := by simpa [edgePairs] using hab
    have : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hn hab'.2
      · exact hn hab'.2.symm
    simp [this]

lemma eq_symmOfVec {n : ℕ} (H : SimpleGraph (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ)
    (hXsymm : X.IsSymm) (hXdiag : ∀ i, X i i = 0) (hXsupp : ∀ i j, ¬ H.Adj i j → X i j = 0) :
    X = symmOfVec H (fun e => X e.1.1 e.1.2) := by
  classical
  have ⟨hSsymm, hSdiag, hSsupp⟩ := symmOfVec_properties H (fun e => X e.1.1 e.1.2)
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · by_cases hadj : H.Adj i j
    · rw [symmOfVec_apply_lt H _ hlt hadj]
    · rw [hXsupp i j hadj, hSsupp i j hadj]
  · rw [hXdiag i, hSdiag i]
  · by_cases hadj : H.Adj i j
    · have h1 : X i j = X j i := congrArg (fun M => M j i) hXsymm
      have h2 : symmOfVec H (fun e => X e.1.1 e.1.2) i j =
          symmOfVec H (fun e => X e.1.1 e.1.2) j i := congrArg (fun M => M j i) hSsymm
      rw [h1, h2, symmOfVec_apply_lt H _ hgt hadj.symm]
    · rw [hXsupp i j hadj, hSsupp i j hadj]

/-- Gram matrix of the SSP commutator operator on `edgePairs H`. -/
noncomputable def sspGram {n : ℕ} (H : SimpleGraph (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix ↥(edgePairs H) ↥(edgePairs H) ℝ :=
  Matrix.of fun e₁ e₂ => ∑ i : Fin n, ∑ j : Fin n,
    ((symmBasis e₁.1 * P - P * symmBasis e₁.1) i j) *
    ((symmBasis e₂.1 * P - P * symmBasis e₂.1) i j)

lemma symmOfVec_comm_apply {n : ℕ} (H : SimpleGraph (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ)
    (y : ↥(edgePairs H) → ℝ) (i j : Fin n) :
    (symmOfVec H y * P - P * symmOfVec H y) i j =
      ∑ e : ↥(edgePairs H), y e * ((symmBasis e.1 * P - P * symmBasis e.1) i j) := by
  simp only [symmOfVec, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun e _ => by ring

lemma dotProduct_sspGram_mulVec {n : ℕ} (H : SimpleGraph (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ)
    (y : ↥(edgePairs H) → ℝ) :
    dotProduct y (sspGram H P *ᵥ y) =
      ∑ i : Fin n, ∑ j : Fin n, ((symmOfVec H y * P - P * symmOfVec H y) i j) ^ 2 := by
  have hL : dotProduct y (sspGram H P *ᵥ y) =
      ∑ e₁ : ↥(edgePairs H), ∑ e₂ : ↥(edgePairs H), ∑ i : Fin n, ∑ j : Fin n,
        y e₁ * y e₂ * ((symmBasis e₁.1 * P - P * symmBasis e₁.1) i j) *
        ((symmBasis e₂.1 * P - P * symmBasis e₂.1) i j) := by
    simp only [dotProduct, Matrix.mulVec, sspGram, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hR : (∑ i : Fin n, ∑ j : Fin n, ((symmOfVec H y * P - P * symmOfVec H y) i j) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ e₁ : ↥(edgePairs H), ∑ e₂ : ↥(edgePairs H),
        y e₁ * y e₂ * ((symmBasis e₁.1 * P - P * symmBasis e₁.1) i j) *
        ((symmBasis e₂.1 * P - P * symmBasis e₂.1) i j) := by
    simp_rw [symmOfVec_comm_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => by ring
  rw [hL, hR]
  -- Swap (e₁, e₂, i, j) -> (i, j, e₁, e₂)
  have s1 : ∀ e₁ : ↥(edgePairs H),
      (∑ e₂ : ↥(edgePairs H), ∑ i : Fin n, ∑ j : Fin n,
        y e₁ * y e₂ * (symmBasis e₁.1 * P - P * symmBasis e₁.1) i j *
        (symmBasis e₂.1 * P - P * symmBasis e₂.1) i j) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ e₂ : ↥(edgePairs H),
        y e₁ * y e₂ * (symmBasis e₁.1 * P - P * symmBasis e₁.1) i j *
        (symmBasis e₂.1 * P - P * symmBasis e₂.1) i j := fun e₁ => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  simp_rw [s1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma ssp_iff_sspGram_det_ne_zero {n : ℕ} (H : SimpleGraph (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) :
    (∀ X : Matrix (Fin n) (Fin n) ℝ,
      X.IsSymm → (∀ i, X i i = 0) → (∀ i j, ¬ H.Adj i j → X i j = 0) → X * P = P * X → X = 0) ↔
    (sspGram H P).det ≠ 0 := by
  constructor
  · intro hssp hdet
    obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hdot : dotProduct y (sspGram H P *ᵥ y) = 0 := by rw [hy0, dotProduct_zero]
    rw [dotProduct_sspGram_mulVec] at hdot
    have hcomm0 : symmOfVec H y * P - P * symmOfVec H y = 0 := by
      ext i j
      have h1 : ((symmOfVec H y * P - P * symmOfVec H y) i j) ^ 2 ≤
          ∑ b : Fin n, ((symmOfVec H y * P - P * symmOfVec H y) i b) ^ 2 :=
        Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ b : Fin n, ((symmOfVec H y * P - P * symmOfVec H y) i b) ^ 2 ≤
          ∑ a : Fin n, ∑ b : Fin n, ((symmOfVec H y * P - P * symmOfVec H y) a b) ^ 2 :=
        Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq0 : ((symmOfVec H y * P - P * symmOfVec H y) i j) ^ 2 = 0 :=
        le_antisymm ((h1.trans h2).trans_eq hdot) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have ⟨hS1, hS2, hS3⟩ := symmOfVec_properties H y
    have hX0 := hssp (symmOfVec H y) hS1 hS2 hS3 (sub_eq_zero.mp hcomm0)
    apply hy_ne
    ext ⟨⟨a, b⟩, hab⟩
    have hab' : a < b ∧ H.Adj a b := by classical simpa [edgePairs] using hab
    have := congrArg (fun M => M a b) hX0
    rw [symmOfVec_apply_lt H y hab'.1 hab'.2] at this
    exact this
  · intro hdet X hXsymm hXdiag hXsupp hXP
    let y : ↥(edgePairs H) → ℝ := fun e => X e.1.1 e.1.2
    have hXeq : X = symmOfVec H y := eq_symmOfVec H X hXsymm hXdiag hXsupp
    have hcomm : symmOfVec H y * P - P * symmOfVec H y = 0 := by
      rw [← hXeq, sub_eq_zero]; exact hXP
    have hmul0 : sspGram H P *ᵥ y = 0 := by
      ext e₁
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, sspGram, Matrix.of_apply, Finset.sum_mul]
      have hswap : (∑ e₂ : ↥(edgePairs H), ∑ i : Fin n, ∑ j : Fin n,
            (symmBasis e₁.1 * P - P * symmBasis e₁.1) i j *
            (symmBasis e₂.1 * P - P * symmBasis e₂.1) i j * y e₂) =
          ∑ i : Fin n, ∑ j : Fin n,
            (symmBasis e₁.1 * P - P * symmBasis e₁.1) i j *
            ((symmOfVec H y * P - P * symmOfVec H y) i j) := by
        simp_rw [symmOfVec_comm_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e₂ _ => by ring
      rw [hswap, hcomm]
      simp
    have hy0 : y = 0 := by
      by_contra hne
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hne, hmul0⟩)
    rw [hXeq, hy0]
    ext i j; simp [symmOfVec]

lemma commutator_dual_eq_sspGram_mulVec {n : ℕ} (H : SimpleGraph (Fin n))
    {P : Matrix (Fin n) (Fin n) ℝ} (hPsymm : P.IsSymm) (y : ↥(edgePairs H) → ℝ)
    (e₁ : ↥(edgePairs H)) :
    2 * (P * (P * symmOfVec H y - symmOfVec H y * P) -
      (P * symmOfVec H y - symmOfVec H y * P) * P) e₁.1.1 e₁.1.2 = (sspGram H P *ᵥ y) e₁ := by
  classical
  set K := P * symmOfVec H y - symmOfVec H y * P
  rcases e₁ with ⟨⟨a, b⟩, hab⟩
  have hab' : a < b ∧ H.Adj a b := by simpa [edgePairs] using hab
  have ⟨hXsymm, _, _⟩ := symmOfVec_properties H y
  have hKskew : Kᵀ = -K := by
    dsimp [K]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hPsymm.eq, hXsymm.eq]
    ext i j; simp
  have hPKsymm : (P * K - K * P).IsSymm := by
    change (P * K - K * P)ᵀ = P * K - K * P
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hKskew, hPsymm.eq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_apply]
    ring
  have hstep1 : 2 * (P * K - K * P) a b =
      ∑ i : Fin n, ∑ j : Fin n, symmBasis (a, b) i j * (P * K - K * P) i j := by
    have hsum : ∑ p : Fin n × Fin n, symmBasis (a, b) p.1 p.2 * (P * K - K * P) p.1 p.2 =
        (P * K - K * P) a b + (P * K - K * P) b a := by
      have hpair : (a, b) ≠ (b, a) := fun h => hab'.1.ne (Prod.mk.inj h).1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a, b)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpair.symm, Finset.mem_univ (b, a)⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase (a, b)).erase (b, a),
          symmBasis (a, b) x.1 x.2 * (P * K - K * P) x.1 x.2 = 0 := by
        refine Finset.sum_eq_zero fun ⟨i, j⟩ hx => ?_
        have hx1 : (i, j) ≠ (b, a) := (Finset.mem_erase.mp hx).1
        have hx2 : (i, j) ≠ (a, b) := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hx2 rfl
          · exact hx1 rfl
        simp [symmBasis, this]
      rw [hrest, add_zero]
      simp [symmBasis]
    rw [Fintype.sum_prod_type] at hsum
    have hba : (P * K - K * P) b a = (P * K - K * P) a b :=
      congrArg (fun M => M a b) hPKsymm
    linarith
  rw [hstep1]
  have hPs : ∀ i j, P j i = P i j := fun i j => congrArg (fun M => M i j) hPsymm
  have hstep2 : (∑ i : Fin n, ∑ j : Fin n, symmBasis (a, b) i j * (P * K - K * P) i j) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((symmBasis (a, b) * P - P * symmBasis (a, b)) i j) *
        (symmOfVec H y * P - P * symmOfVec H y) i j := by
    have hKneg : ∀ i j, (symmOfVec H y * P - P * symmOfVec H y) i j = - K i j := fun i j => by
      dsimp [K]; simp
    simp_rw [hKneg]
    have lhs_eq : (∑ i : Fin n, ∑ j : Fin n, symmBasis (a, b) i j * (P * K - K * P) i j) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, symmBasis (a, b) i j * P i k * K k j) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, symmBasis (a, b) i j * K i k * P k j) := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    have rhs_eq : (∑ i : Fin n, ∑ j : Fin n,
          ((symmBasis (a, b) * P - P * symmBasis (a, b)) i j) * (- K i j)) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, P i k * symmBasis (a, b) k j * K i j) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, symmBasis (a, b) i k * P k j * K i j) := by
      have hterm : ∀ i j,
          ((symmBasis (a, b) * P - P * symmBasis (a, b)) i j) * (- K i j) =
          (∑ k, P i k * symmBasis (a, b) k j * K i j) -
          (∑ k, symmBasis (a, b) i k * P k j * K i j) := by
        intro i j
        simp only [Matrix.sub_apply, Matrix.mul_apply]
        have h1 : (∑ k, symmBasis (a, b) i k * P k j - ∑ k, P i k * symmBasis (a, b) k j) * (-K i j) =
            (∑ k, P i k * symmBasis (a, b) k j) * K i j - (∑ k, symmBasis (a, b) i k * P k j) * K i j := by ring
        rw [h1, Finset.sum_mul, Finset.sum_mul]
      simp_rw [hterm, Finset.sum_sub_distrib]
    rw [lhs_eq, rhs_eq]
    congr 1
    · -- Reorder (i, j, k) -> (k, j, i)
      have sw : ∀ i : Fin n,
          (∑ j : Fin n, ∑ k : Fin n, symmBasis (a, b) i j * P i k * K k j) =
          ∑ k : Fin n, ∑ j : Fin n, P k i * symmBasis (a, b) i j * K k j := fun i => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hPs i k]; ring
      simp_rw [sw]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hPs k j]; ring
  rw [hstep2]
  simp only [Matrix.mulVec, dotProduct, sspGram, Matrix.of_apply, symmOfVec_comm_apply,
    Finset.mul_sum, Finset.sum_mul]
  have sw2 : ∀ i : Fin n,
      (∑ j : Fin n, ∑ e₂ : ↥(edgePairs H),
        (symmBasis (a, b) * P - P * symmBasis (a, b)) i j *
        (y e₂ * (symmBasis e₂.1 * P - P * symmBasis e₂.1) i j)) =
      ∑ e₂ : ↥(edgePairs H), ∑ j : Fin n,
        (symmBasis (a, b) * P - P * symmBasis (a, b)) i j *
        (symmBasis e₂.1 * P - P * symmBasis e₂.1) i j * y e₂ := fun i => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [sw2]
  exact Finset.sum_comm

/-- Surjectivity of `K ↦ (2(P₀ K - K P₀)_{e})` from SSP of `P₀` on `H`. -/
lemma ssp_surjective_commutator {n : ℕ} (H : SimpleGraph (Fin n))
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hPsymm : P₀.IsSymm)
    (hssp : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      X.IsSymm → (∀ i, X i i = 0) → (∀ i j, ¬ H.Adj i j → X i j = 0) → X * P₀ = P₀ * X → X = 0) :
    Function.Surjective (fun K : skewSubmodule n =>
      fun e : ↥(edgePairs H) => 2 * (P₀ * K.1 - K.1 * P₀) e.1.1 e.1.2) := by
  have hdet : (sspGram H P₀).det ≠ 0 := (ssp_iff_sspGram_det_ne_zero H P₀).mp hssp
  intro b
  let y : ↥(edgePairs H) → ℝ := ((sspGram H P₀).det)⁻¹ • ((sspGram H P₀).adjugate *ᵥ b)
  have hy_eq : sspGram H P₀ *ᵥ y = b := by
    dsimp [y]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  let Kmat := P₀ * symmOfVec H y - symmOfVec H y * P₀
  have ⟨hXsymm, _, _⟩ := symmOfVec_properties H y
  have hKskew : Kmat ∈ skewSubmodule n := by
    change Kmatᵀ = -Kmat
    dsimp [Kmat]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hPsymm.eq, hXsymm.eq]
    ext i j; simp
  refine ⟨⟨Kmat, hKskew⟩, ?_⟩
  ext e₁
  change 2 * (P₀ * Kmat - Kmat * P₀) e₁.1.1 e₁.1.2 = b e₁
  dsimp only [Kmat]
  rw [commutator_dual_eq_sspGram_mulVec H hPsymm y e₁, hy_eq]

/-- Continuity of `(sspGram H (P t)).det` at `0` from entrywise continuity of `P t` at `0`. -/
lemma continuousAt_sspGram_det {n : ℕ} (H : SimpleGraph (Fin n))
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hcont : ∀ i j : Fin n, ContinuousAt (fun t => P t i j) 0) :
    ContinuousAt (fun t => (sspGram H (P t)).det) 0 := by
  simp_rw [Matrix.det_apply']
  refine continuousAt_finset_sum_real _ fun σ _ => continuousAt_const.mul ?_
  refine continuousAt_finset_prod_real _ fun e _ => ?_
  simp only [sspGram, Matrix.of_apply]
  refine continuousAt_finset_sum_real _ fun i _ => continuousAt_finset_sum_real _ fun j _ => ?_
  have hcomm_c : ∀ p : Fin n × Fin n, ContinuousAt (fun t => (symmBasis p * P t - P t * symmBasis p) i j) 0 := by
    intro p
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    exact (continuousAt_finset_sum_real _ fun k _ => continuousAt_const.mul (hcont k j)).sub
      (continuousAt_finset_sum_real _ fun k _ => (hcont i k).mul continuousAt_const)
  exact (hcomm_c _).mul (hcomm_c _)

lemma exists_pos_of_eventually_nhds_zero {P : ℝ → Prop} (h : ∀ᶠ t : ℝ in 𝓝 0, P t) :
    ∃ t : ℝ, 0 < t ∧ P t := by
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hball⟩ := h
  refine ⟨ε / 2, by linarith, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
  linarith

/-- SSP Supergraph / Edge-Deletion Lemma: deleting one edge from `H'` preserves `IsGoodProj`. -/
lemma ssp_delete_edge {n : ℕ} {H H' : SimpleGraph (Fin n)} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    (hGood : IsGoodProj H' P₀) {u₀ v₀ : Fin n} (huv : u₀ < v₀) (hadj' : H'.Adj u₀ v₀)
    (hH_adj : ∀ i j, H.Adj i j ↔ H'.Adj i j ∧ ¬ ((i = u₀ ∧ j = v₀) ∨ (i = v₀ ∧ j = u₀))) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsGoodProj H P := by
  classical
  have hH_le : H ≤ H' := fun i j hij => ((hH_adj i j).mp hij).1
  have hssp_H : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      X.IsSymm → (∀ i, X i i = 0) → (∀ i j, ¬ H.Adj i j → X i j = 0) → X * P₀ = P₀ * X → X = 0 :=
    fun X h1 h2 h3 h4 => hGood.ssp X h1 h2 (fun i j hn' => h3 i j (fun hh => hn' (hH_le hh))) h4
  have hsurj' := ssp_surjective_commutator H' hGood.symm hGood.ssp
  have he₀_mem : (u₀, v₀) ∈ edgePairs H' := by simp [edgePairs, huv, hadj']
  obtain ⟨K₀, hK₀_spec⟩ := hsurj' (fun e => if e.1 = (u₀, v₀) then 1 else 0)
  have hK₀_H : ∀ e : ↥(edgePairs H), 2 * (P₀ * K₀.1 - K₀.1 * P₀) e.1.1 e.1.2 = 0 := by
    rintro ⟨⟨a, b⟩, hab⟩
    have hab' : a < b ∧ H.Adj a b := by simpa [edgePairs] using hab
    have hab_H' : (a, b) ∈ edgePairs H' := by simp [edgePairs, hab'.1, hH_le hab'.2]
    have hval := congrFun hK₀_spec ⟨(a, b), hab_H'⟩
    have hne : (a, b) ≠ (u₀, v₀) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ((hH_adj a b).mp hab'.2).2 (Or.inl ⟨rfl, rfl⟩)
    simpa [hne] using hval
  have hK₀_u0v0 : 2 * (P₀ * K₀.1 - K₀.1 * P₀) u₀ v₀ = 1 := by
    simpa using congrFun hK₀_spec ⟨(u₀, v₀), he₀_mem⟩
  have hP₀_H : ∀ e : ↥(edgePairs H), P₀ e.1.1 e.1.2 = 0 := by
    rintro ⟨⟨a, b⟩, hab⟩
    have hab' : a < b ∧ H.Adj a b := by simpa [edgePairs] using hab
    exact (hGood.support a b hab'.1.ne).mpr (hH_le hab'.2)
  have hsurj_H := ssp_surjective_commutator H hGood.symm hssp_H
  obtain ⟨K, hK0, hderiv, hev_zero⟩ := cayley_ift_curve P₀
    (fun e : ↥(edgePairs H) => e.1.1) (fun e : ↥(edgePairs H) => e.1.2)
    hP₀_H hsurj_H K₀ hK₀_H
  let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => conjCayley P₀ (K t).1
  have hP0 : P 0 = P₀ := by simp [P, hK0, conjCayley_zero]
  have hcont : ∀ i j, ContinuousAt (fun t => P t i j) 0 := fun i j => (hderiv i j).continuousAt
  have hev_diag : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : Fin n, 0 < P t i i := by
    rw [eventually_all]
    intro i
    exact (hcont i i).eventually (lt_mem_nhds (by simpa [hP0] using hGood.diag_pos i))
  have hev_nonpar : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j : Fin n, i ≠ j → P t i j ^ 2 < P t i i * P t j j := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    by_cases hij : i = j
    · subst hij; exact Eventually.of_forall fun _ hne => False.elim (hne rfl)
    · have hc : ContinuousAt (fun t => P t i i * P t j j - P t i j ^ 2) 0 :=
        ((hcont i i).mul (hcont j j)).sub ((hcont i j).pow 2)
      have hpos0 : 0 < P 0 i i * P 0 j j - P 0 i j ^ 2 := by
        rw [hP0]; linarith [hGood.nonpar i j hij]
      exact (hc.eventually (lt_mem_nhds hpos0)).mono fun t ht _ => by linarith
  have hev_nonedge : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j : Fin n, i ≠ j → ¬ H'.Adj i j → P t i j ≠ 0 := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    by_cases hcond : i ≠ j ∧ ¬ H'.Adj i j
    · have hnz0 : P 0 i j ≠ 0 := by
        rw [hP0]; exact fun h0 => hcond.2 ((hGood.support i j hcond.1).mp h0)
      exact ((hcont i j).eventually_ne hnz0).mono fun t ht _ _ => ht
    · exact Eventually.of_forall fun _ h1 h2 => False.elim (hcond ⟨h1, h2⟩)
  have hev_u0v0 : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → P t u₀ v₀ ≠ 0 := by
    have hd : HasDerivAt (fun t => P t u₀ v₀) 1 0 :=
      (hderiv u₀ v₀).congr_deriv hK₀_u0v0
    have hp0 : P 0 u₀ v₀ = 0 := by
      rw [hP0]; exact (hGood.support u₀ v₀ huv.ne).mpr hadj'
    have hslope : Tendsto (fun t : ℝ => t⁻¹ * (P t u₀ v₀ - P 0 u₀ v₀)) (𝓝[≠] 0) (𝓝 1) := by
      simpa [zero_add, smul_eq_mul] using hd.tendsto_slope_zero
    have hev_pos : ∀ᶠ t : ℝ in 𝓝[≠] 0, (0 : ℝ) < t⁻¹ * (P t u₀ v₀ - P 0 u₀ v₀) :=
      hslope.eventually (lt_mem_nhds zero_lt_one)
    rw [eventually_nhdsWithin_iff] at hev_pos
    refine hev_pos.mono fun t ht hne hzero => ?_
    have := ht hne
    simp [hp0, hzero] at this
  have hev_ssp : ∀ᶠ t : ℝ in 𝓝 0, (sspGram H (P t)).det ≠ 0 := by
    have hdet0 : (sspGram H (P 0)).det ≠ 0 := by
      rw [hP0]; exact (ssp_iff_sspGram_det_ne_zero H P₀).mp hssp_H
    exact (continuousAt_sspGram_det H P hcont).eventually_ne hdet0
  obtain ⟨t, ht_pos, ⟨⟨⟨⟨hz, hd⟩, hnp⟩, hne'⟩, hu0⟩, hssp_t⟩ :=
    exists_pos_of_eventually_nhds_zero
      (((((hev_zero.and hev_diag).and hev_nonpar).and hev_nonedge).and hev_u0v0).and hev_ssp)
  obtain ⟨hsymm_t, hidem_t, htr_t⟩ := conjCayley_symm_idem_trace hGood.symm hGood.idem (K t).2
  refine ⟨P t, {
    symm := hsymm_t
    idem := hidem_t
    trace_ge := by linarith [hGood.trace_ge, htr_t]
    trace_le := by linarith [hGood.trace_le, htr_t]
    diag_pos := hd
    nonpar := hnp
    support := fun i j hij => by
      constructor
      · intro hp0
        by_contra hnH
        by_cases hadj_H' : H'.Adj i j
        · have hor : (i = u₀ ∧ j = v₀) ∨ (i = v₀ ∧ j = u₀) := by
            by_contra hnot; exact hnH ((hH_adj i j).mpr ⟨hadj_H', hnot⟩)
          rcases hor with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · rw [hi, hj] at hp0; exact hu0 ht_pos.ne' hp0
          · rw [hi, hj] at hp0
            have hsym_ij : P t v₀ u₀ = P t u₀ v₀ := congrArg (fun M => M u₀ v₀) hsymm_t
            exact hu0 ht_pos.ne' (hsym_ij.symm.trans hp0)
        · exact hne' i j hij hadj_H' hp0
      · intro hadjH
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact hz ⟨(i, j), by simp [edgePairs, hlt, hadjH]⟩
        · exact False.elim (hij rfl)
        · have hsym_ij : P t i j = P t j i := congrArg (fun M => M j i) hsymm_t
          rw [hsym_ij]
          exact hz ⟨(j, i), by simp [edgePairs, hgt, hadjH.symm]⟩
    ssp := (ssp_iff_sspGram_det_ne_zero H (P t)).mpr hssp_t
  }⟩

/-- Existence of a tangent vector `w ∈ range(P)` orthogonal to `p` avoiding all coordinate zeros and row directions. -/
lemma exists_pendant_tangent {n : ℕ} {H : SimpleGraph (Fin n)} {P : Matrix (Fin n) (Fin n) ℝ}
    (hGood : IsGoodProj H P) (p : Fin n) :
    ∃ w : Fin n → ℝ,
      P *ᵥ w = w ∧
      w p = 0 ∧
      (∀ i : Fin n, i ≠ p → w i ≠ 0) ∧
      (∀ i : Fin n, 0 < dotProduct w w * P i i - (w i) ^ 2) := by
  classical
  have hPherm : P.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hGood.symm
  let ev : Fin n → ℝ := hPherm.eigenvalues
  let b : Fin n → (Fin n → ℝ) := fun k => ⇑(hPherm.eigenvectorBasis k)
  have hb_mul : ∀ k, P *ᵥ b k = ev k • b k := fun k => hPherm.mulVec_eigenvectorBasis k
  have hb_orth : ∀ k₁ k₂, dotProduct (b k₁) (b k₂) = if k₁ = k₂ then 1 else 0 := by
    intro k₁ k₂
    have ho := orthonormal_iff_ite.mp hPherm.eigenvectorBasis.orthonormal k₁ k₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at ho
    exact ho
  have hev_01 : ∀ k, ev k = 0 ∨ ev k = 1 := by
    intro k
    have hv2 : (P * P) *ᵥ b k = (ev k ^ 2) • b k := by
      rw [← Matrix.mulVec_mulVec, hb_mul k, Matrix.mulVec_smul, hb_mul k, smul_smul, sq]
    rw [hGood.idem, hb_mul k] at hv2
    have hdot := congrArg (dotProduct (b k)) hv2
    simp only [dotProduct_smul, hb_orth k k, ↓reduceIte, smul_eq_mul, mul_one] at hdot
    have hfac : ev k * (ev k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  let S₁ : Finset (Fin n) := Finset.univ.filter fun k => ev k = 1
  have hcard3 : 3 ≤ S₁.card := by
    have htr := hPherm.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
    have hsum_S1 : ∑ k : Fin n, ev k = (S₁.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => ev k = 1)]
      have h1 : ∑ k ∈ S₁, ev k = (S₁.card : ℝ) := by
        calc ∑ k ∈ S₁, ev k = ∑ _k ∈ S₁, (1 : ℝ) :=
              Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
          _ = (S₁.card : ℝ) := by simp
      have h0 : ∑ k ∈ Finset.univ.filter (fun k => ¬ ev k = 1), ev k = 0 :=
        Finset.sum_eq_zero fun k hk => (hev_01 k).resolve_right (Finset.mem_filter.mp hk).2
      linarith
    have : (3 : ℝ) ≤ (S₁.card : ℝ) := by linarith [hGood.trace_ge, htr, hsum_S1]
    exact_mod_cast this
  -- Extract 3 distinct indices k₁, k₂, k₃ ∈ S₁
  have h1lt : 1 < S₁.card := by omega
  obtain ⟨k₁, hk₁, k₂, hk₂, hk₁₂⟩ := Finset.one_lt_card.mp h1lt
  have hcard_rem : 0 < ((S₁.erase k₁).erase k₂).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk₁₂.symm, hk₂⟩),
        Finset.card_erase_of_mem hk₁]
    omega
  obtain ⟨k₃, hk₃_mem⟩ := Finset.card_pos.mp hcard_rem
  have hk₃₂ : k₃ ≠ k₂ := (Finset.mem_erase.mp hk₃_mem).1
  have hk₃₁ : k₃ ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₃_mem).2).1
  have hk₃ : k₃ ∈ S₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₃_mem).2).2
  have hb1_P : P *ᵥ b k₁ = b k₁ := by rw [hb_mul k₁, (Finset.mem_filter.mp hk₁).2, one_smul]
  have hb2_P : P *ᵥ b k₂ = b k₂ := by rw [hb_mul k₂, (Finset.mem_filter.mp hk₂).2, one_smul]
  have hb3_P : P *ᵥ b k₃ = b k₃ := by rw [hb_mul k₃, (Finset.mem_filter.mp hk₃).2, one_smul]
  -- Submodule S_p = { w | P *ᵥ w = w ∧ w p = 0 }
  let S_p : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {w | P *ᵥ w = w ∧ w p = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => ⟨by rw [Matrix.mulVec_add, hx.1, hy.1], by simp [hx.2, hy.2]⟩
      smul_mem' := fun c {x} hx => ⟨by rw [Matrix.mulVec_smul, hx.1], by simp [hx.2]⟩ }
  -- Construct two linearly independent vectors u₁, u₂ ∈ S_p
  have hex_indep : ∃ u₁ u₂ : S_p, ∀ c₁ c₂ : ℝ, c₁ • u₁.1 + c₂ • u₂.1 = 0 → c₁ = 0 ∧ c₂ = 0 := by
    by_cases h10 : b k₁ p = 0
    · by_cases h20 : b k₂ p = 0
      · refine ⟨⟨b k₁, hb1_P, h10⟩, ⟨b k₂, hb2_P, h20⟩, fun c₁ c₂ hcomb => ?_⟩
        have hd1 := congrArg (dotProduct (b k₁)) hcomb
        have hd2 := congrArg (dotProduct (b k₂)) hcomb
        simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, hb_orth, ↓reduceIte,
          hk₁₂, hk₁₂.symm, smul_eq_mul] at hd1 hd2
        exact ⟨by linarith, by linarith⟩
      · let v₂ := (b k₂ p) • b k₃ - (b k₃ p) • b k₂
        have hv₂ : v₂ ∈ S_p := ⟨by simp [v₂, Matrix.mulVec_sub, Matrix.mulVec_smul, hb2_P, hb3_P],
          by simp [v₂]; ring⟩
        refine ⟨⟨b k₁, hb1_P, h10⟩, ⟨v₂, hv₂⟩, fun c₁ c₂ hcomb => ?_⟩
        have hd1 := congrArg (dotProduct (b k₁)) hcomb
        have hd3 := congrArg (dotProduct (b k₃)) hcomb
        simp only [v₂, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_zero, hb_orth,
          ↓reduceIte, hk₁₂, hk₃₁.symm, hk₃₁, hk₃₂, smul_eq_mul] at hd1 hd3
        have hc1 : c₁ = 0 := by linarith
        have hc2 : c₂ * b k₂ p = 0 := by linarith
        exact ⟨hc1, (mul_eq_zero.mp hc2).resolve_right h20⟩
    · let v₁ := (b k₁ p) • b k₂ - (b k₂ p) • b k₁
      let v₂ := (b k₁ p) • b k₃ - (b k₃ p) • b k₁
      have hv₁ : v₁ ∈ S_p := ⟨by simp [v₁, Matrix.mulVec_sub, Matrix.mulVec_smul, hb1_P, hb2_P],
        by simp [v₁]; ring⟩
      have hv₂ : v₂ ∈ S_p := ⟨by simp [v₂, Matrix.mulVec_sub, Matrix.mulVec_smul, hb1_P, hb3_P],
        by simp [v₂]; ring⟩
      refine ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, fun c₁ c₂ hcomb => ?_⟩
      have hd2 := congrArg (dotProduct (b k₂)) hcomb
      have hd3 := congrArg (dotProduct (b k₃)) hcomb
      simp only [v₁, v₂, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_zero, hb_orth,
        ↓reduceIte, hk₁₂.symm, hk₃₁, hk₃₂.symm, hk₃₂, smul_eq_mul] at hd2 hd3
      have hc1 : c₁ * b k₁ p = 0 := by linarith
      have hc2 : c₂ * b k₁ p = 0 := by linarith
      exact ⟨(mul_eq_zero.mp hc1).resolve_right h10, (mul_eq_zero.mp hc2).resolve_right h10⟩
  obtain ⟨u₁, u₂, hindep⟩ := hex_indep
  -- Cauchy-Schwarz identity for any w ∈ S_p and any i : Fin n
  have hCS_id : ∀ (w : ↥S_p) (i : Fin n),
      let z : Fin n → ℝ := P i i • w.1 - (w.1 i) • (fun j => P j i)
      dotProduct z z = P i i * (dotProduct w.1 w.1 * P i i - (w.1 i) ^ 2) := by
    intro w i z
    have hPs : ∀ a c, P a c = P c a := fun a c => congrArg (fun M => M c a) hGood.symm
    have hcol_norm : dotProduct (fun j => P j i) (fun j => P j i) = P i i := by
      simp only [dotProduct]
      calc ∑ j : Fin n, P j i * P j i = ∑ j : Fin n, P i j * P j i :=
            Finset.sum_congr rfl fun j _ => by rw [hPs i j]
        _ = (P * P) i i := by rw [Matrix.mul_apply]
        _ = P i i := by rw [hGood.idem]
    have hw_col : dotProduct w.1 (fun j => P j i) = w.1 i := by
      simp only [dotProduct]
      calc ∑ j : Fin n, w.1 j * P j i = ∑ j : Fin n, P i j * w.1 j :=
            Finset.sum_congr rfl fun j _ => by rw [hPs i j]; ring
        _ = (P *ᵥ w.1) i := rfl
        _ = w.1 i := by rw [w.2.1]
    have hcol_w : dotProduct (fun j => P j i) w.1 = w.1 i := by
      rw [dotProduct_comm, hw_col]
    dsimp [z]
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      hcol_norm, hw_col, hcol_w, smul_eq_mul]
    ring
  have hCS_nonneg : ∀ (w : ↥S_p) (i : Fin n), 0 ≤ dotProduct w.1 w.1 * P i i - (w.1 i) ^ 2 := by
    intro w i
    have hid := hCS_id w i
    have hnn : 0 ≤ dotProduct (P i i • w.1 - (w.1 i) • fun j => P j i)
        (P i i • w.1 - (w.1 i) • fun j => P j i) :=
      Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hPii := hGood.diag_pos i
    nlinarith
  -- Index set of polynomial constraints on S_p: Sum (Fin n) {i : Fin n // i ≠ p}
  let Idx := Fin n ⊕ {i : Fin n // i ≠ p}
  let f : Idx → ↥S_p → ℝ := fun idx w =>
    match idx with
    | Sum.inl i => dotProduct w.1 w.1 * P i i - (w.1 i) ^ 2
    | Sum.inr ⟨i, _⟩ => w.1 i
  have coord_poly : ∀ j : Fin n, IsLinePoly (fun w : ↥S_p => w.1 j) := fun j =>
    isLinePoly_linear { toFun := fun w : ↥S_p => w.1 j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hpoly : ∀ idx ∈ (Finset.univ : Finset Idx), IsLinePoly (f idx) := by
    rintro (i | ⟨i, _⟩) _
    · dsimp [f]
      simp_rw [sq]
      have hdot_p : IsLinePoly (fun w : ↥S_p => dotProduct w.1 w.1) :=
        isLinePoly_finset_sum Finset.univ fun j _ => (coord_poly j).mul (coord_poly j)
      exact (hdot_p.mul (isLinePoly_const (P i i))).sub ((coord_poly i).mul (coord_poly i))
    · exact coord_poly i
  have hne : ∀ idx ∈ (Finset.univ : Finset Idx), ∃ w : ↥S_p, f idx w ≠ 0 := by
    rintro (i | ⟨i, hip⟩) _
    · -- Either u₁ or u₂ has f (inl i) ≠ 0
      by_contra hall0
      push Not at hall0
      have h10 := hall0 u₁
      have h20 := hall0 u₂
      dsimp [f] at h10 h20
      have hz1 : P i i • u₁.1 - (u₁.1 i) • (fun j => P j i) = 0 := by
        have hid := hCS_id u₁ i
        rw [h10, mul_zero] at hid
        ext j
        have hle : ((P i i • u₁.1 - (u₁.1 i) • fun k => P k i) j) ^ 2 ≤
            dotProduct (P i i • u₁.1 - (u₁.1 i) • fun k => P k i)
              (P i i • u₁.1 - (u₁.1 i) • fun k => P k i) := by
          simp only [dotProduct, sq]
          exact Finset.single_le_sum (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hid) (sq_nonneg _))
      have hz2 : P i i • u₂.1 - (u₂.1 i) • (fun j => P j i) = 0 := by
        have hid := hCS_id u₂ i
        rw [h20, mul_zero] at hid
        ext j
        have hle : ((P i i • u₂.1 - (u₂.1 i) • fun k => P k i) j) ^ 2 ≤
            dotProduct (P i i • u₂.1 - (u₂.1 i) • fun k => P k i)
              (P i i • u₂.1 - (u₂.1 i) • fun k => P k i) := by
          simp only [dotProduct, sq]
          exact Finset.single_le_sum (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hid) (sq_nonneg _))
      have hPii_ne : P i i ≠ 0 := (hGood.diag_pos i).ne'
      have hu1_i_ne : u₁.1 i ≠ 0 := by
        intro hui0
        rw [hui0, zero_smul, sub_zero] at hz1
        have hu1_zero : u₁.1 = 0 := (smul_eq_zero.mp hz1).resolve_left hPii_ne
        have := (hindep 1 0 (by simp [hu1_zero])).1
        norm_num at this
      have hlin_dep : (u₂.1 i) • u₁.1 + (- u₁.1 i) • u₂.1 = 0 := by
        have hscale : P i i • ((u₂.1 i) • u₁.1 + (- u₁.1 i) • u₂.1) = 0 := by
          ext j
          have e1 := congrFun hz1 j
          have e2 := congrFun hz2 j
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at e1 e2 ⊢
          linear_combination u₂.1 i * e1 - u₁.1 i * e2
        exact (smul_eq_zero.mp hscale).resolve_left hPii_ne
      have hc2 := (hindep (u₂.1 i) (- u₁.1 i) hlin_dep).2
      exact hu1_i_ne (neg_eq_zero.mp hc2)
    · -- Explicit witness z_i = P p p • col_i - P p i • col_p ∈ S_p
      let col : Fin n → (Fin n → ℝ) := fun a j => P j a
      have hcol_P : ∀ a, P *ᵥ col a = col a := fun a => by
        ext j
        simp only [col, Matrix.mulVec, dotProduct]
        simpa [Matrix.mul_apply] using congrArg (fun M => M j a) hGood.idem
      let z : Fin n → ℝ := P p p • col i - P p i • col p
      have hz_mem : z ∈ S_p := by
        refine ⟨by simp [z, Matrix.mulVec_sub, Matrix.mulVec_smul, hcol_P], ?_⟩
        have hPs : P p i = P i p := congrArg (fun M => M i p) hGood.symm
        simp only [z, col, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [hPs]; ring
      refine ⟨⟨z, hz_mem⟩, ?_⟩
      dsimp [f, z, col]
      have hPs : P i p = P p i := congrArg (fun M => M p i) hGood.symm
      rw [hPs]
      have hnp := hGood.nonpar p i hip.symm
      linarith
  obtain ⟨w, hw⟩ := exists_forall_ne_zero_of_isLinePoly Finset.univ f hpoly hne
  refine ⟨w.1, w.2.1, w.2.2, ?_, ?_⟩
  · intro i hip
    exact hw (Sum.inr ⟨i, hip⟩) (Finset.mem_univ _)
  · intro i
    have hne_i : dotProduct w.1 w.1 * P i i - (w.1 i) ^ 2 ≠ 0 :=
      hw (Sum.inl i) (Finset.mem_univ _)
    exact lt_of_le_of_ne (hCS_nonneg w i) hne_i.symm

/-- Stiefel / Cayley Pendant-Extension Lemma: adjoining a degree-1 vertex `last n` adjacent to `p` preserves `IsGoodProj`. -/
lemma pendant_extend_fin {n : ℕ} {H : SimpleGraph (Fin n)} {Hplus : SimpleGraph (Fin (n + 1))}
    {P_old : Matrix (Fin n) (Fin n) ℝ} (hGood : IsGoodProj H P_old) (p : Fin n)
    (hH_old : ∀ i j : Fin n, Hplus.Adj (Fin.castSucc i) (Fin.castSucc j) ↔ H.Adj i j)
    (hH_new : ∀ i : Fin n, Hplus.Adj (Fin.castSucc i) (Fin.last n) ↔ i = p) :
    ∃ P_new : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, IsGoodProj Hplus P_new := by
  classical
  -- Note n ≥ 4 since 3 ≤ P_old.trace ≤ n - 1
  have hn4 : 4 ≤ n := by
    have : (4 : ℝ) ≤ (n : ℝ) := by linarith [hGood.trace_ge, hGood.trace_le]
    exact_mod_cast this
  obtain ⟨w, hwP, hwp, hwi_nz, hw_nonpar⟩ := exists_pendant_tangent hGood p
  have hw_norm_pos : 0 < dotProduct w w := by
    obtain ⟨i, hip⟩ : ∃ i : Fin n, i ≠ p := by
      by_cases hp0 : p = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [hp0]; intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hp0⟩
    have hpos_sq : 0 < w i * w i := mul_self_pos.mpr (hwi_nz i hip)
    have hle : w i * w i ≤ dotProduct w w :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)
    linarith
  have eq_cast_or_last : ∀ a : Fin (n + 1), (∃ i : Fin n, a = Fin.castSucc i) ∨ a = Fin.last n :=
    fun a => Fin.lastCases (Or.inr rfl) (fun i => Or.inl ⟨i, rfl⟩) a
  -- Pad P_old with 0 at Fin.last n
  let P₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of (Fin.lastCases (fun _ => 0) fun i => Fin.lastCases 0 fun j => P_old i j)
  have hP₀_cc : ∀ i j : Fin n, P₀ (Fin.castSucc i) (Fin.castSucc j) = P_old i j := fun i j => by
    simp [P₀]
  have hP₀_cl : ∀ i : Fin n, P₀ (Fin.castSucc i) (Fin.last n) = 0 := fun i => by simp [P₀]
  have hP₀_lc : ∀ j : Fin (n + 1), P₀ (Fin.last n) j = 0 := fun j => by simp [P₀]
  have hP₀_symm : P₀.IsSymm := by
    ext a b
    rcases eq_cast_or_last a with ⟨i, rfl⟩ | rfl <;> rcases eq_cast_or_last b with ⟨j, rfl⟩ | rfl
    · simp only [Matrix.transpose_apply, hP₀_cc]
      exact congrArg (fun M => M i j) hGood.symm
    · simp [P₀]
    · simp [P₀]
    · simp [P₀]
  have hP₀_idem : P₀ * P₀ = P₀ := by
    ext a b
    simp only [Matrix.mul_apply, Fin.sum_univ_castSucc]
    rcases eq_cast_or_last a with ⟨i, rfl⟩ | rfl <;> rcases eq_cast_or_last b with ⟨j, rfl⟩ | rfl
    · simp only [hP₀_cc, hP₀_cl, zero_mul, add_zero, ← Matrix.mul_apply]
      exact congrArg (fun M => M i j) hGood.idem
    · simp [hP₀_cl, hP₀_lc]
    · simp [hP₀_lc]
    · simp [hP₀_lc]
  have hP₀_trace : P₀.trace = P_old.trace := by
    simp [Matrix.trace, Fin.sum_univ_castSucc, hP₀_cc, hP₀_lc]
  -- Check SSP of P₀ on Hplus
  have hP₀_ssp : ∀ X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      X.IsSymm → (∀ a, X a a = 0) → (∀ a b, ¬ Hplus.Adj a b → X a b = 0) →
      X * P₀ = P₀ * X → X = 0 := by
    intro X hXsymm hXdiag hXsupp hXP
    have hX_cl_other : ∀ i : Fin n, i ≠ p → X (Fin.castSucc i) (Fin.last n) = 0 := fun i hip =>
      hXsupp _ _ (by rw [hH_new]; exact hip)
    have hX_pl : X (Fin.castSucc p) (Fin.last n) = 0 := by
      have hentry := congrArg (fun M => M (Fin.castSucc p) (Fin.last n)) hXP
      simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, hP₀_cl, hP₀_lc, hP₀_cc,
        mul_zero, zero_mul, add_zero, Finset.sum_const_zero] at hentry
      rw [Finset.sum_eq_single p] at hentry
      · exact (mul_eq_zero.mp hentry.symm).resolve_left (hGood.diag_pos p).ne'
      · intro k _ hkp; rw [hX_cl_other k hkp, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hX_cl : ∀ i : Fin n, X (Fin.castSucc i) (Fin.last n) = 0 := fun i => by
      by_cases hip : i = p
      · subst hip; exact hX_pl
      · exact hX_cl_other i hip
    have hX_lc : ∀ i : Fin n, X (Fin.last n) (Fin.castSucc i) = 0 := fun i => by
      have hs : X (Fin.last n) (Fin.castSucc i) = X (Fin.castSucc i) (Fin.last n) :=
        congrArg (fun M => M (Fin.castSucc i) (Fin.last n)) hXsymm
      rw [hs, hX_cl i]
    let X₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => X (Fin.castSucc i) (Fin.castSucc j)
    have hX₀_symm : X₀.IsSymm := by
      ext i j
      simp only [X₀, Matrix.transpose_apply, Matrix.of_apply]
      exact congrArg (fun M => M (Fin.castSucc i) (Fin.castSucc j)) hXsymm
    have hX₀_diag : ∀ i, X₀ i i = 0 := fun i => hXdiag (Fin.castSucc i)
    have hX₀_supp : ∀ i j, ¬ H.Adj i j → X₀ i j = 0 := fun i j hn =>
      hXsupp _ _ (by rwa [hH_old])
    have hX₀P : X₀ * P_old = P_old * X₀ := by
      ext i j
      have hentry := congrArg (fun M => M (Fin.castSucc i) (Fin.castSucc j)) hXP
      simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, hP₀_cc, hP₀_cl, hP₀_lc,
        hX_cl, hX_lc, mul_zero, add_zero] at hentry
      simpa [X₀, Matrix.mul_apply] using hentry
    have hX₀_0 := hGood.ssp X₀ hX₀_symm hX₀_diag hX₀_supp hX₀P
    ext a b
    rcases eq_cast_or_last a with ⟨i, rfl⟩ | rfl <;> rcases eq_cast_or_last b with ⟨j, rfl⟩ | rfl
    · exact congrArg (fun M => M i j) hX₀_0
    · exact hX_cl i
    · exact hX_lc j
    · exact hXdiag (Fin.last n)
  -- Define K₀ ∈ skewSubmodule (n + 1)
  let K₀_mat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of (Fin.lastCases
      (Fin.lastCases 0 fun j => -((1 / 2 : ℝ) * w j))
      (fun i => Fin.lastCases ((1 / 2 : ℝ) * w i) fun _ => 0))
  have hK₀_skew : K₀_mat ∈ skewSubmodule (n + 1) := by
    change K₀_matᵀ = -K₀_mat
    ext a b
    rcases eq_cast_or_last a with ⟨i, rfl⟩ | rfl <;> rcases eq_cast_or_last b with ⟨j, rfl⟩ | rfl <;>
      simp [K₀_mat]
  let K₀ : skewSubmodule (n + 1) := ⟨K₀_mat, hK₀_skew⟩
  have hcomm_cc : ∀ i j : Fin n,
      2 * (P₀ * K₀.1 - K₀.1 * P₀) (Fin.castSucc i) (Fin.castSucc j) = 0 := by
    intro i j
    simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, P₀, K₀, K₀_mat]
  have hcomm_cl : ∀ i : Fin n,
      2 * (P₀ * K₀.1 - K₀.1 * P₀) (Fin.castSucc i) (Fin.last n) = w i := by
    intro i
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, hP₀_cc, hP₀_cl, hP₀_lc,
      K₀, K₀_mat, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
      mul_zero, add_zero, Finset.sum_const_zero, sub_zero]
    have hsum : ∑ k : Fin n, P_old i k * (1 / 2 * w k) = (1 / 2 : ℝ) * (P_old *ᵥ w) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, hwP]; ring
  have hcomm_lc : ∀ j : Fin n,
      2 * (P₀ * K₀.1 - K₀.1 * P₀) (Fin.last n) (Fin.castSucc j) = w j := by
    intro j
    have hPs : ∀ a b, P_old a b = P_old b a := fun a b => congrArg (fun M => M b a) hGood.symm
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, hP₀_cc, hP₀_lc,
      K₀, K₀_mat, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
      mul_zero, zero_mul, add_zero, Finset.sum_const_zero, zero_sub]
    have hsum : ∑ k : Fin n, -(1 / 2 * w k) * P_old k j = -((1 / 2 : ℝ) * (P_old *ᵥ w) j) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [hPs j k]; ring
    rw [hsum, hwP]; ring
  have hK₀_edges : ∀ e : ↥(edgePairs Hplus), 2 * (P₀ * K₀.1 - K₀.1 * P₀) e.1.1 e.1.2 = 0 := by
    rintro ⟨⟨a, b⟩, hab⟩
    have hab' : a < b ∧ Hplus.Adj a b := by simpa [edgePairs] using hab
    rcases eq_cast_or_last a with ⟨i, rfl⟩ | rfl
    · rcases eq_cast_or_last b with ⟨j, rfl⟩ | rfl
      · exact hcomm_cc i j
      · have hip : i = p := (hH_new i).mp hab'.2
        rw [hcomm_cl i, hip, hwp]
    · exact False.elim (not_lt_of_ge (Fin.le_last b) hab'.1)
  have hP₀_edges : ∀ e : ↥(edgePairs Hplus), P₀ e.1.1 e.1.2 = 0 := by
    rintro ⟨⟨a, b⟩, hab⟩
    have hab' : a < b ∧ Hplus.Adj a b := by simpa [edgePairs] using hab
    rcases eq_cast_or_last a with ⟨i, rfl⟩ | rfl
    · rcases eq_cast_or_last b with ⟨j, rfl⟩ | rfl
      · rw [hP₀_cc]
        have hij : i ≠ j := fun h => hab'.1.ne (congrArg Fin.castSucc h)
        exact (hGood.support i j hij).mpr ((hH_old i j).mp hab'.2)
      · exact hP₀_cl i
    · exact False.elim (not_lt_of_ge (Fin.le_last b) hab'.1)
  have hsurj_plus := ssp_surjective_commutator Hplus hP₀_symm hP₀_ssp
  obtain ⟨K, hK0, hderiv, hev_zero⟩ := cayley_ift_curve P₀
    (fun e : ↥(edgePairs Hplus) => e.1.1) (fun e : ↥(edgePairs Hplus) => e.1.2)
    hP₀_edges hsurj_plus K₀ hK₀_edges
  let P : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun t => conjCayley P₀ (K t).1
  have hP0 : P 0 = P₀ := by simp [P, hK0, conjCayley_zero]
  have hcont : ∀ a b, ContinuousAt (fun t => P t a b) 0 := fun a b => (hderiv a b).continuousAt
  have hslope_lc : ∀ i : Fin n,
      Tendsto (fun t : ℝ => t⁻¹ * P t (Fin.last n) (Fin.castSucc i)) (𝓝[≠] 0) (𝓝 (w i)) := by
    intro i
    have hd : HasDerivAt (fun t => P t (Fin.last n) (Fin.castSucc i)) (w i) 0 :=
      (hderiv (Fin.last n) (Fin.castSucc i)).congr_deriv (hcomm_lc i)
    have hp0 : P 0 (Fin.last n) (Fin.castSucc i) = 0 := by rw [hP0, hP₀_lc]
    simpa [zero_add, hp0, smul_eq_mul] using hd.tendsto_slope_zero
  have hslope2_ll : Tendsto (fun t : ℝ => (t⁻¹) ^ 2 * P t (Fin.last n) (Fin.last n))
      (𝓝[≠] 0) (𝓝 (dotProduct w w)) := by
    have hid_ll : ∀ t : ℝ,
        P t (Fin.last n) (Fin.last n) * (1 - P t (Fin.last n) (Fin.last n)) =
        ∑ i : Fin n, (P t (Fin.last n) (Fin.castSucc i)) ^ 2 := by
      intro t
      obtain ⟨hs_t, hi_t, _⟩ := conjCayley_symm_idem_trace hP₀_symm hP₀_idem (K t).2
      have h1 := congrArg (fun M => M (Fin.last n) (Fin.last n)) hi_t
      simp only [Matrix.mul_apply, Fin.sum_univ_castSucc] at h1
      change (∑ i : Fin n, P t (Fin.last n) (Fin.castSucc i) * P t (Fin.castSucc i) (Fin.last n)) +
        P t (Fin.last n) (Fin.last n) * P t (Fin.last n) (Fin.last n) =
        P t (Fin.last n) (Fin.last n) at h1
      have h2 : ∑ i : Fin n, P t (Fin.last n) (Fin.castSucc i) * P t (Fin.castSucc i) (Fin.last n) =
          ∑ i : Fin n, (P t (Fin.last n) (Fin.castSucc i)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsym : P t (Fin.castSucc i) (Fin.last n) = P t (Fin.last n) (Fin.castSucc i) :=
          congrArg (fun M => M (Fin.last n) (Fin.castSucc i)) hs_t
        rw [hsym, sq]
      rw [h2] at h1
      linarith
    have hprod_tend : Tendsto
        (fun t : ℝ => (∑ i : Fin n, (t⁻¹ * P t (Fin.last n) (Fin.castSucc i)) ^ 2) /
          (1 - P t (Fin.last n) (Fin.last n)))
        (𝓝[≠] 0) (𝓝 (dotProduct w w / 1)) := by
      have hnum : Tendsto (fun t : ℝ => ∑ i : Fin n, (t⁻¹ * P t (Fin.last n) (Fin.castSucc i)) ^ 2)
          (𝓝[≠] 0) (𝓝 (∑ i : Fin n, (w i) ^ 2)) :=
        tendsto_finset_sum_nhdsWithin Finset.univ fun i _ => (hslope_lc i).pow 2
      have hden0 : ContinuousAt (fun t : ℝ => 1 - P t (Fin.last n) (Fin.last n)) 0 :=
        (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0).sub (hcont (Fin.last n) (Fin.last n))
      have hden : Tendsto (fun t : ℝ => 1 - P t (Fin.last n) (Fin.last n)) (𝓝[≠] 0) (𝓝 1) := by
        have ht0 := hden0.tendsto
        have hval0 : (1 : ℝ) - P 0 (Fin.last n) (Fin.last n) = 1 := by rw [hP0, hP₀_lc, sub_zero]
        rw [hval0] at ht0
        exact ht0.mono_left nhdsWithin_le_nhds
      have hdot_eq : ∑ i : Fin n, (w i) ^ 2 = dotProduct w w := by simp only [dotProduct, sq]
      rw [← hdot_eq]
      exact hnum.div hden one_ne_zero
    rw [div_one] at hprod_tend
    refine hprod_tend.congr' ?_
    have hev_den : ∀ᶠ t : ℝ in 𝓝[≠] 0, 1 - P t (Fin.last n) (Fin.last n) ≠ 0 := by
      have hc : ContinuousAt (fun t : ℝ => 1 - P t (Fin.last n) (Fin.last n)) 0 :=
        (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0).sub (hcont (Fin.last n) (Fin.last n))
      have h0 : 1 - P 0 (Fin.last n) (Fin.last n) ≠ 0 := by rw [hP0, hP₀_lc]; norm_num
      exact (hc.eventually_ne h0).filter_mono nhdsWithin_le_nhds
    refine hev_den.mono fun t hden_ne => ?_
    dsimp only
    have hid_t := hid_ll t
    have hsum_sq : ∑ i : Fin n, (t⁻¹ * P t (Fin.last n) (Fin.castSucc i)) ^ 2 =
        (t⁻¹) ^ 2 * ∑ i : Fin n, (P t (Fin.last n) (Fin.castSucc i)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_sq, ← hid_t]
    field_simp [hden_ne]
  have hev_old_diag : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : Fin n, 0 < P t (Fin.castSucc i) (Fin.castSucc i) := by
    rw [eventually_all]; intro i
    exact (hcont _ _).eventually (lt_mem_nhds (by dsimp only; rw [hP0, hP₀_cc]; exact hGood.diag_pos i))
  have hev_new_diag : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → 0 < P t (Fin.last n) (Fin.last n) := by
    have hp := hslope2_ll.eventually (lt_mem_nhds hw_norm_pos)
    rw [eventually_nhdsWithin_iff] at hp
    refine hp.mono fun t ht hne => ?_
    have h1 := ht hne
    have ht2 : 0 < (t⁻¹) ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hne)
    nlinarith
  have hev_old_nonpar : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j : Fin n, i ≠ j →
      P t (Fin.castSucc i) (Fin.castSucc j) ^ 2 <
      P t (Fin.castSucc i) (Fin.castSucc i) * P t (Fin.castSucc j) (Fin.castSucc j) := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    by_cases hij : i = j
    · subst hij; exact Eventually.of_forall fun _ h => False.elim (h rfl)
    · have hc : ContinuousAt (fun t =>
          P t (Fin.castSucc i) (Fin.castSucc i) * P t (Fin.castSucc j) (Fin.castSucc j) -
          P t (Fin.castSucc i) (Fin.castSucc j) ^ 2) 0 :=
        ((hcont _ _).mul (hcont _ _)).sub ((hcont _ _).pow 2)
      have hpos0 : 0 < P 0 (Fin.castSucc i) (Fin.castSucc i) * P 0 (Fin.castSucc j) (Fin.castSucc j) -
          P 0 (Fin.castSucc i) (Fin.castSucc j) ^ 2 := by
        rw [hP0, hP₀_cc, hP₀_cc, hP₀_cc]; linarith [hGood.nonpar i j hij]
      exact (hc.eventually (lt_mem_nhds hpos0)).mono fun t ht _ => by linarith
  have hev_new_nonpar : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → ∀ i : Fin n,
      P t (Fin.last n) (Fin.castSucc i) ^ 2 <
      P t (Fin.last n) (Fin.last n) * P t (Fin.castSucc i) (Fin.castSucc i) := by
    suffices ∀ i : Fin n, ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 →
        P t (Fin.last n) (Fin.castSucc i) ^ 2 <
        P t (Fin.last n) (Fin.last n) * P t (Fin.castSucc i) (Fin.castSucc i) by
      rw [← eventually_all] at this
      exact this.mono fun t ht hne i => ht i hne
    intro i
    have htend_i : Tendsto (fun t : ℝ =>
        ((t⁻¹) ^ 2 * P t (Fin.last n) (Fin.last n)) * P t (Fin.castSucc i) (Fin.castSucc i) -
        (t⁻¹ * P t (Fin.last n) (Fin.castSucc i)) ^ 2)
        (𝓝[≠] 0) (𝓝 (dotProduct w w * P_old i i - (w i) ^ 2)) := by
      have hc_ii : Tendsto (fun t : ℝ => P t (Fin.castSucc i) (Fin.castSucc i)) (𝓝[≠] 0) (𝓝 (P_old i i)) := by
        have := (hcont (Fin.castSucc i) (Fin.castSucc i)).tendsto
        rw [hP0, hP₀_cc] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact (hslope2_ll.mul hc_ii).sub ((hslope_lc i).pow 2)
    have hp := htend_i.eventually (lt_mem_nhds (hw_nonpar i))
    rw [eventually_nhdsWithin_iff] at hp
    refine hp.mono fun t ht hne => ?_
    have h1 := ht hne
    have hmul_eq : ((t⁻¹) ^ 2 * P t (Fin.last n) (Fin.last n)) * P t (Fin.castSucc i) (Fin.castSucc i) -
        (t⁻¹ * P t (Fin.last n) (Fin.castSucc i)) ^ 2 =
        (t⁻¹) ^ 2 * (P t (Fin.last n) (Fin.last n) * P t (Fin.castSucc i) (Fin.castSucc i) -
          P t (Fin.last n) (Fin.castSucc i) ^ 2) := by ring
    rw [hmul_eq] at h1
    have ht2 : 0 < (t⁻¹) ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hne)
    nlinarith
  have hev_old_nonedge : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j : Fin n, i ≠ j → ¬ H.Adj i j →
      P t (Fin.castSucc i) (Fin.castSucc j) ≠ 0 := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    by_cases hcond : i ≠ j ∧ ¬ H.Adj i j
    · have hnz0 : P 0 (Fin.castSucc i) (Fin.castSucc j) ≠ 0 := by
        rw [hP0, hP₀_cc]; exact fun h0 => hcond.2 ((hGood.support i j hcond.1).mp h0)
      exact ((hcont _ _).eventually_ne hnz0).mono fun t ht _ _ => ht
    · exact Eventually.of_forall fun _ h1 h2 => False.elim (hcond ⟨h1, h2⟩)
  have hev_new_nonedge : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → ∀ i : Fin n, i ≠ p →
      P t (Fin.last n) (Fin.castSucc i) ≠ 0 := by
    suffices ∀ i : Fin n, ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → i ≠ p →
        P t (Fin.last n) (Fin.castSucc i) ≠ 0 by
      rw [← eventually_all] at this
      exact this.mono fun t ht hne i hip => ht i hne hip
    intro i
    by_cases hip : i = p
    · exact Eventually.of_forall fun _ _ hne => False.elim (hne hip)
    · have hp := (hslope_lc i).eventually_ne (hwi_nz i hip)
      rw [eventually_nhdsWithin_iff] at hp
      refine hp.mono fun t ht hne _ hzero => ?_
      have := ht hne
      simp [hzero] at this
  have hev_ssp : ∀ᶠ t : ℝ in 𝓝 0, (sspGram Hplus (P t)).det ≠ 0 := by
    have hdet0 : (sspGram Hplus (P 0)).det ≠ 0 := by
      rw [hP0]; exact (ssp_iff_sspGram_det_ne_zero Hplus P₀).mp hP₀_ssp
    exact (continuousAt_sspGram_det Hplus P hcont).eventually_ne hdet0
  obtain ⟨t, ht_pos, ⟨⟨⟨⟨⟨⟨⟨hz, hd_old⟩, hd_new⟩, hnp_old⟩, hnp_new⟩, hne_old⟩, hne_new⟩, hssp_t⟩⟩ :=
    exists_pos_of_eventually_nhds_zero
      (((((((hev_zero.and hev_old_diag).and hev_new_diag).and hev_old_nonpar).and
        hev_new_nonpar).and hev_old_nonedge).and hev_new_nonedge).and hev_ssp)
  obtain ⟨hsymm_t, hidem_t, htr_t⟩ := conjCayley_symm_idem_trace hP₀_symm hP₀_idem (K t).2
  have hsym_apply : ∀ a b, P t a b = P t b a := fun a b => congrArg (fun M => M b a) hsymm_t
  refine ⟨P t, {
    symm := hsymm_t
    idem := hidem_t
    trace_ge := by linarith [hGood.trace_ge, htr_t, hP₀_trace]
    trace_le := by
      push_cast
      linarith [hGood.trace_le, htr_t, hP₀_trace]
    diag_pos := fun a => Fin.lastCases (hd_new ht_pos.ne') hd_old a
    nonpar := fun a b hab => by
      rcases eq_cast_or_last a with ⟨i, rfl⟩ | rfl <;> rcases eq_cast_or_last b with ⟨j, rfl⟩ | rfl
      · exact hnp_old i j (fun h => hab (congrArg Fin.castSucc h))
      · rw [hsym_apply (Fin.castSucc i) (Fin.last n), mul_comm (P t (Fin.castSucc i) _) _]
        exact hnp_new ht_pos.ne' i
      · exact hnp_new ht_pos.ne' j
      · exact False.elim (hab rfl)
    support := fun a b hab => by
      constructor
      · intro hp0
        by_contra hn_adj
        rcases eq_cast_or_last a with ⟨i, rfl⟩ | rfl <;> rcases eq_cast_or_last b with ⟨j, rfl⟩ | rfl
        · have hij : i ≠ j := fun h => hab (congrArg Fin.castSucc h)
          have hnH : ¬ H.Adj i j := fun hh => hn_adj ((hH_old i j).mpr hh)
          exact hne_old i j hij hnH hp0
        · have hip : i ≠ p := fun hip => hn_adj ((hH_new i).mpr hip)
          rw [hsym_apply] at hp0
          exact hne_new ht_pos.ne' i hip hp0
        · have hjp : j ≠ p := fun hjp => hn_adj ((hH_new j).mpr hjp).symm
          exact hne_new ht_pos.ne' j hjp hp0
        · exact hab rfl
      · intro hadj_ab
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact hz ⟨(a, b), by simp [edgePairs, hlt, hadj_ab]⟩
        · exact False.elim (hab rfl)
        · rw [hsym_apply]
          exact hz ⟨(b, a), by simp [edgePairs, hgt, hadj_ab.symm]⟩
    ssp := (ssp_iff_sspGram_det_ne_zero Hplus (P t)).mpr hssp_t
  }⟩


lemma exists_perm_two {α : Type*} [DecidableEq α] {x y c₀ c₁ : α}
    (hxy : x ≠ y) (hc : c₀ ≠ c₁) :
    ∃ σ : Equiv.Perm α, σ x = c₀ ∧ σ y = c₁ := by
  let σ₁ := Equiv.swap x c₀
  have h1 : σ₁ x = c₀ := Equiv.swap_apply_left x c₀
  have hy_ne : σ₁ y ≠ c₀ := by rw [← h1]; exact σ₁.injective.ne hxy.symm
  let σ₂ := Equiv.swap (σ₁ y) c₁
  refine ⟨σ₂ * σ₁, ?_, ?_⟩
  · simp [Equiv.Perm.mul_apply, h1, σ₂, Equiv.swap_apply_of_ne_of_ne hy_ne.symm hc]
  · simp [Equiv.Perm.mul_apply, σ₂]

lemma exists_perm_three {α : Type*} [DecidableEq α] {x y z c₀ c₁ c₂ : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc12 : c₁ ≠ c₂) :
    ∃ σ : Equiv.Perm α, σ x = c₀ ∧ σ y = c₁ ∧ σ z = c₂ := by
  obtain ⟨σ₁, hx1, hy1⟩ := exists_perm_two hxy hc01
  have hz0 : σ₁ z ≠ c₀ := by rw [← hx1]; exact σ₁.injective.ne hxz.symm
  have hz1 : σ₁ z ≠ c₁ := by rw [← hy1]; exact σ₁.injective.ne hyz.symm
  let σ₂ := Equiv.swap (σ₁ z) c₂
  refine ⟨σ₂ * σ₁, ?_, ?_, ?_⟩
  · simp [Equiv.Perm.mul_apply, hx1, σ₂, Equiv.swap_apply_of_ne_of_ne hz0.symm hc02]
  · simp [Equiv.Perm.mul_apply, hy1, σ₂, Equiv.swap_apply_of_ne_of_ne hz1.symm hc12]
  · simp [Equiv.Perm.mul_apply, σ₂]

lemma exists_perm_four {α : Type*} [DecidableEq α] {x y z w c₀ c₁ c₂ c₃ : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc03 : c₀ ≠ c₃)
    (hc12 : c₁ ≠ c₂) (hc13 : c₁ ≠ c₃) (hc23 : c₂ ≠ c₃) :
    ∃ σ : Equiv.Perm α, σ x = c₀ ∧ σ y = c₁ ∧ σ z = c₂ ∧ σ w = c₃ := by
  obtain ⟨σ₁, hx1, hy1, hz1⟩ := exists_perm_three hxy hxz hyz hc01 hc02 hc12
  have hw0 : σ₁ w ≠ c₀ := by rw [← hx1]; exact σ₁.injective.ne hxw.symm
  have hw1 : σ₁ w ≠ c₁ := by rw [← hy1]; exact σ₁.injective.ne hyw.symm
  have hw2 : σ₁ w ≠ c₂ := by rw [← hz1]; exact σ₁.injective.ne hzw.symm
  let σ₂ := Equiv.swap (σ₁ w) c₃
  refine ⟨σ₂ * σ₁, ?_, ?_, ?_, ?_⟩
  · simp [Equiv.Perm.mul_apply, hx1, σ₂, Equiv.swap_apply_of_ne_of_ne hw0.symm hc03]
  · simp [Equiv.Perm.mul_apply, hy1, σ₂, Equiv.swap_apply_of_ne_of_ne hw1.symm hc13]
  · simp [Equiv.Perm.mul_apply, hz1, σ₂, Equiv.swap_apply_of_ne_of_ne hw2.symm hc23]
  · simp [Equiv.Perm.mul_apply, σ₂]

lemma q_eq_two_of_projector {n : ℕ} {G : SimpleGraph (Fin n)}
    (hadj₀ : ∃ u v : Fin n, G.Adj u v)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hPsymm : P.IsSymm) (hPidem : P * P = P) (hP0 : P ≠ 0) (hP1 : P ≠ 1)
    (hPsupp : ∀ i j : Fin n, i ≠ j → (P i j = 0 ↔ ¬ G.Adj i j)) :
    OMA.S_arxiv_2411_12917.q G = 2 := by
  obtain ⟨u₀, v₀, huv₀⟩ := hadj₀
  have hne_uv : u₀ ≠ v₀ := G.ne_of_adj huv₀
  have : Nonempty (Fin n) := ⟨u₀⟩
  have hge : ∀ A ∈ OMA.S_arxiv_2411_12917.S G, 2 ≤ (spectrum ℝ A).ncard := by
    intro A ⟨hAsymm, hAsupp⟩
    have hAherm : A.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hAsymm
    have hspec : spectrum ℝ A = Set.range hAherm.eigenvalues := hAherm.spectrum_real_eq_range_eigenvalues
    have hfin : (spectrum ℝ A).Finite := Matrix.finite_real_spectrum
    have hne_spec : (spectrum ℝ A).Nonempty := ⟨hAherm.eigenvalues u₀, by rw [hspec]; exact ⟨u₀, rfl⟩⟩
    have hpos : 0 < (spectrum ℝ A).ncard := (Set.ncard_pos hfin).mpr hne_spec
    by_contra hlt
    have heq1 : (spectrum ℝ A).ncard = 1 := by omega
    obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp heq1
    have hev_const : hAherm.eigenvalues = fun _ => c := by
      ext i
      have hi : hAherm.eigenvalues i ∈ spectrum ℝ A := by rw [hspec]; exact ⟨i, rfl⟩
      rw [hc] at hi
      exact hi
    have hA_scalar : A = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have hst := hAherm.spectral_theorem
      have hdiag : (RCLike.ofReal ∘ hAherm.eigenvalues : Fin n → ℝ) = fun _ => c := by
        ext i; simp [hev_const]
      rw [hdiag, show Matrix.diagonal (fun _ : Fin n => c) = c • (1 : Matrix (Fin n) (Fin n) ℝ) by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]] at hst
      rw [map_smul, map_one] at hst
      exact hst
    have hA0 : A u₀ v₀ = 0 := by rw [hA_scalar]; simp [hne_uv]
    exact ((hAsupp u₀ v₀ hne_uv).mpr huv₀) hA0
  have hPmem : P ∈ OMA.S_arxiv_2411_12917.S G :=
    ⟨hPsymm, fun i j hij => not_iff_comm.mp (hPsupp i j hij).symm⟩
  have hPherm : P.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hPsymm
  have hP_ev01 : ∀ i : Fin n, hPherm.eigenvalues i = 0 ∨ hPherm.eigenvalues i = 1 := by
    intro i
    let v : Fin n → ℝ := ⇑(hPherm.eigenvectorBasis i)
    have hv_ne : v ≠ 0 := by
      have := hPherm.eigenvectorBasis.orthonormal.ne_zero i
      simpa [v] using this
    have hv_eq : P *ᵥ v = (hPherm.eigenvalues i) • v := hPherm.mulVec_eigenvectorBasis i
    have hv2 : (P * P) *ᵥ v = (hPherm.eigenvalues i ^ 2) • v := by
      rw [← Matrix.mulVec_mulVec, hv_eq, Matrix.mulVec_smul, hv_eq, smul_smul, sq]
    rw [hPidem, hv_eq] at hv2
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv_ne
    have hscalar := congrFun hv2 j
    simp only [Pi.smul_apply, smul_eq_mul] at hscalar
    have hroot : hPherm.eigenvalues i ^ 2 - hPherm.eigenvalues i = 0 := by
      have : (hPherm.eigenvalues i ^ 2 - hPherm.eigenvalues i) * v j = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hj
    have hfac : hPherm.eigenvalues i * (hPherm.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hP_spec : spectrum ℝ P = ({0, 1} : Set ℝ) := by
    rw [hPherm.spectrum_real_eq_range_eigenvalues]
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; exact hP_ev01 i
    · rintro (rfl | rfl)
      · by_contra hno0
        push Not at hno0
        have hall1 : hPherm.eigenvalues = fun _ => 1 := by
          ext i; exact (hP_ev01 i).resolve_left (hno0 i)
        have hst := hPherm.spectral_theorem
        have hdiag : (RCLike.ofReal ∘ hPherm.eigenvalues : Fin n → ℝ) = fun _ => 1 := by
          ext i; simp [hall1]
        rw [hdiag, Matrix.diagonal_one, map_one] at hst
        exact hP1 hst
      · by_contra hno1
        push Not at hno1
        have hall0 : hPherm.eigenvalues = 0 := by
          ext i; exact (hP_ev01 i).resolve_right (hno1 i)
        exact hP0 (hPherm.eigenvalues_eq_zero_iff.mp hall0)
  have hP_ncard : (spectrum ℝ P).ncard = 2 := by
    rw [hP_spec, Set.ncard_pair (by norm_num : (0 : ℝ) ≠ 1)]
  unfold OMA.S_arxiv_2411_12917.q
  apply le_antisymm
  · exact Nat.sInf_le ⟨P, hPmem, hP_ncard⟩
  · refine le_csInf ⟨2, P, hPmem, hP_ncard⟩ ?_
    rintro k ⟨A, hA, rfl⟩
    exact hge A hA

lemma q_top_eq_two {n : ℕ} (hn : 2 ≤ n) :
    OMA.S_arxiv_2411_12917.q (⊤ : SimpleGraph (Fin n)) = 2 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (1 : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine q_eq_two_of_projector ⟨i₀, i₁, by simp [hne01]⟩ P ?_ ?_ ?_ ?_ ?_
  · ext i j; simp [P]
  · ext i j
    simp only [Matrix.mul_apply, P, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro h0
    have := congrArg (fun M => M i₀ i₀) h0
    simp [P, hn_pos.ne'] at this
  · intro h1
    have := congrArg (fun M => M i₀ i₁) h1
    simp [P, hne01, hn_pos.ne'] at this
  · intro i j hij
    simp [P, hij, hn_pos.ne']

def A4_int (i j : Fin 4) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 25 | 0, 1 => 0  | 0, 2 => 5  | 0, _ => 5
  | 1, 0 => 0  | 1, 1 => 9  | 1, 2 => 9  | 1, _ => -9
  | 2, 0 => 5  | 2, 1 => 9  | 2, 2 => 10 | 2, _ => -8
  | _, 0 => 5  | _, 1 => -9 | _, 2 => -8 | _, _ => 10

noncomputable def P4_seed : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (1 / 27 : ℝ) * (A4_int i j : ℝ)

lemma q_four_one_edge {G : SimpleGraph (Fin 4)} {u₀ v₀ : Fin 4} (huv : u₀ ≠ v₀)
    (hGc : ∀ i j : Fin 4, Gᶜ.Adj i j ↔ (i = u₀ ∧ j = v₀) ∨ (i = v₀ ∧ j = u₀)) :
    OMA.S_arxiv_2411_12917.q G = 2 := by
  obtain ⟨σ, hσu, hσv⟩ := exists_perm_two huv (by decide : (0 : Fin 4) ≠ 1)
  have hA_symm : ∀ i j : Fin 4, A4_int j i = A4_int i j := by decide
  have hA_idem : ∀ i j : Fin 4, ∑ k : Fin 4, A4_int i k * A4_int k j = 27 * A4_int i j := by decide
  have hA_supp : ∀ a b : Fin 4, a ≠ b → (A4_int a b = 0 ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) := by decide
  have hA00 : A4_int 0 0 = 25 := by decide
  have hP0_symm : P4_seed.IsSymm := by
    ext i j
    simp only [P4_seed, Matrix.transpose_apply, Matrix.of_apply, hA_symm i j]
  have hP0_idem : P4_seed * P4_seed = P4_seed := by
    ext i j
    simp only [P4_seed, Matrix.mul_apply, Matrix.of_apply]
    have h := congrArg (Int.cast (R := ℝ)) (hA_idem i j)
    push_cast at h
    calc ∑ k : Fin 4, 1 / 27 * (A4_int i k : ℝ) * (1 / 27 * (A4_int k j : ℝ))
        = (1 / 27) ^ 2 * ∑ k : Fin 4, (A4_int i k : ℝ) * (A4_int k j : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = (1 / 27) ^ 2 * (27 * (A4_int i j : ℝ)) := by rw [h]
      _ = 1 / 27 * (A4_int i j : ℝ) := by ring
  have hP0_supp : ∀ a b : Fin 4, a ≠ b → (P4_seed a b = 0 ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) := by
    intro a b hab
    simp only [P4_seed, Matrix.of_apply, mul_eq_zero, (by norm_num : (1 / 27 : ℝ) ≠ 0), false_or,
      Int.cast_eq_zero]
    exact hA_supp a b hab
  let w₁ : Fin 4 := σ.symm 2
  have hw₁u : w₁ ≠ u₀ := fun h => by
    have : σ w₁ = σ u₀ := congrArg σ h
    simp [w₁, hσu] at this
  have hw₁v : w₁ ≠ v₀ := fun h => by
    have : σ w₁ = σ v₀ := congrArg σ h
    simp [w₁, hσv] at this
  have hadj_uw : G.Adj u₀ w₁ := by
    rw [← compl_compl G, SimpleGraph.compl_adj]
    refine ⟨hw₁u.symm, ?_⟩
    rw [hGc u₀ w₁]
    rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact hw₁v h2
    · exact huv h1
  let P : Matrix (Fin 4) (Fin 4) ℝ := P4_seed.submatrix σ σ
  refine q_eq_two_of_projector ⟨u₀, w₁, hadj_uw⟩ P (hP0_symm.submatrix σ)
    (by rw [Matrix.submatrix_mul_equiv, hP0_idem]) ?_ ?_ ?_
  · intro h0
    have := congrArg (fun M => M u₀ u₀) h0
    simp only [P, Matrix.submatrix_apply, Matrix.zero_apply, hσu, P4_seed, Matrix.of_apply, hA00] at this
    norm_num at this
  · intro h1
    have := congrArg (fun M => M u₀ u₀) h1
    simp only [P, Matrix.submatrix_apply, Matrix.one_apply, ↓reduceIte, hσu, P4_seed,
      Matrix.of_apply, hA00] at this
    norm_num at this
  · intro i j hij
    have h1 := hP0_supp (σ i) (σ j) (σ.injective.ne hij)
    have h2 : ((σ i = 0 ∧ σ j = 1) ∨ (σ i = 1 ∧ σ j = 0)) ↔ Gᶜ.Adj i j := by
      rw [hGc i j, ← hσu, ← hσv, σ.injective.eq_iff, σ.injective.eq_iff,
        σ.injective.eq_iff, σ.injective.eq_iff]
    dsimp only [P]
    rw [Matrix.submatrix_apply, h1, h2]
    simp [SimpleGraph.compl_adj, hij]

/-- Standard `P₃ ⊔ 2K₁` seed on `Fin 5` (edges `{0,1}` and `{1,2}`). -/
def H_seed1 : SimpleGraph (Fin 5) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun i => by fin_cases i <;> decide⟩

instance : DecidableRel H_seed1.Adj := fun i j => by unfold H_seed1; infer_instance

lemma H_seed1_adj_iff (a b : Fin 5) :
    H_seed1.Adj a b ↔ s(a, b) = s((0 : Fin 5), 1) ∨ s(a, b) = s((1 : Fin 5), 2) := by
  simp only [H_seed1, Sym2.eq_iff]
  tauto

def A_seed1 (i j : Fin 5) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 34 | 0, 1 => 0  | 0, 2 => 6   | 0, 3 => 4   | 0, _ => 4
  | 1, 0 => 0  | 1, 1 => 4  | 1, 2 => 0   | 1, 3 => -8  | 1, _ => 8
  | 2, 0 => 6  | 2, 1 => 0  | 2, 2 => 18  | 2, 3 => -12 | 2, _ => -12
  | 3, 0 => 4  | 3, 1 => -8 | 3, 2 => -12 | 3, 3 => 26  | 3, _ => -6
  | _, 0 => 4  | _, 1 => 8  | _, 2 => -12 | _, 3 => -6  | _, _ => 26

noncomputable def P_seed1 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j => (1 / 36 : ℝ) * (A_seed1 i j : ℝ)

def E1_seed1 (i j : Fin 5) : ℤ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

def E2_seed1 (i j : Fin 5) : ℤ :=
  if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

lemma isGoodProj_seed1 : IsGoodProj H_seed1 P_seed1 := by
  have hA_symm : ∀ i j : Fin 5, A_seed1 j i = A_seed1 i j := by decide
  have hA_idem : ∀ i j : Fin 5, ∑ k : Fin 5, A_seed1 i k * A_seed1 k j = 36 * A_seed1 i j := by decide
  have hA_tr : ∑ i : Fin 5, A_seed1 i i = 108 := by decide
  have hA_diag : ∀ i : Fin 5, 0 < A_seed1 i i := by decide
  have hA_nonpar : ∀ i j : Fin 5, i ≠ j → (A_seed1 i j) ^ 2 < A_seed1 i i * A_seed1 j j := by decide
  have hA_supp : ∀ i j : Fin 5, i ≠ j → (A_seed1 i j = 0 ↔ H_seed1.Adj i j) := by decide
  have hC1_01 : ∑ k : Fin 5, (E1_seed1 0 k * A_seed1 k 1 - A_seed1 0 k * E1_seed1 k 1) = -30 := by decide
  have hC2_01 : ∑ k : Fin 5, (E2_seed1 0 k * A_seed1 k 1 - A_seed1 0 k * E2_seed1 k 1) = -6 := by decide
  have hC1_21 : ∑ k : Fin 5, (E1_seed1 2 k * A_seed1 k 1 - A_seed1 2 k * E1_seed1 k 1) = -6 := by decide
  have hC2_21 : ∑ k : Fin 5, (E2_seed1 2 k * A_seed1 k 1 - A_seed1 2 k * E2_seed1 k 1) = -14 := by decide
  have htr_val : P_seed1.trace = 3 := by
    simp only [Matrix.trace, Matrix.diag_apply, P_seed1, Matrix.of_apply, ← Finset.mul_sum]
    have h := congrArg (Int.cast (R := ℝ)) hA_tr
    push_cast at h
    rw [h]; norm_num
  refine {
    symm := by ext i j; simp only [P_seed1, Matrix.transpose_apply, Matrix.of_apply, hA_symm i j]
    idem := by
      ext i j
      simp only [P_seed1, Matrix.mul_apply, Matrix.of_apply]
      have h := congrArg (Int.cast (R := ℝ)) (hA_idem i j)
      push_cast at h
      calc ∑ k : Fin 5, 1 / 36 * (A_seed1 i k : ℝ) * (1 / 36 * (A_seed1 k j : ℝ))
          = (1 / 36) ^ 2 * ∑ k : Fin 5, (A_seed1 i k : ℝ) * (A_seed1 k j : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = (1 / 36) ^ 2 * (36 * (A_seed1 i j : ℝ)) := by rw [h]
        _ = 1 / 36 * (A_seed1 i j : ℝ) := by ring
    trace_ge := by linarith [htr_val]
    trace_le := by norm_num [htr_val]
    diag_pos := fun i => by
      simp only [P_seed1, Matrix.of_apply]
      have hi : (0 : ℝ) < (A_seed1 i i : ℝ) := by exact_mod_cast hA_diag i
      linarith
    nonpar := fun i j hij => by
      simp only [P_seed1, Matrix.of_apply]
      have hij' : ((A_seed1 i j : ℝ)) ^ 2 < (A_seed1 i i : ℝ) * (A_seed1 j j : ℝ) := by
        exact_mod_cast hA_nonpar i j hij
      nlinarith
    support := fun i j hij => by
      simp only [P_seed1, Matrix.of_apply, mul_eq_zero, (by norm_num : (1 / 36 : ℝ) ≠ 0),
        false_or, Int.cast_eq_zero]
      exact hA_supp i j hij
    ssp := by
      intro X hXsymm hXdiag hXsupp hXP
      have hX_decomp : ∀ i j : Fin 5,
          X i j = X 0 1 * (E1_seed1 i j : ℝ) + X 1 2 * (E2_seed1 i j : ℝ) := by
        intro i j
        by_cases h1 : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
        · have hnot2 : ¬ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) := by
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
          simp only [E1_seed1, E2_seed1, h1, hnot2, ↓reduceIte,
            Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero]
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact congrArg (fun M => M 0 1) hXsymm
        · by_cases h2 : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
          · simp only [E1_seed1, E2_seed1, h1, h2, ↓reduceIte,
              Int.cast_one, Int.cast_zero, mul_one, mul_zero, zero_add]
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact congrArg (fun M => M 1 2) hXsymm
          · have hnadj : ¬ H_seed1.Adj i j := by
              change ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
              tauto
            simp only [E1_seed1, E2_seed1, h1, h2, ↓reduceIte,
              Int.cast_zero, mul_zero, add_zero, hXsupp i j hnadj]
      have hcomm : ∀ i j : Fin 5,
          X 0 1 * (∑ k : Fin 5, ((E1_seed1 i k : ℝ) * (A_seed1 k j : ℝ) - (A_seed1 i k : ℝ) * (E1_seed1 k j : ℝ))) +
          X 1 2 * (∑ k : Fin 5, ((E2_seed1 i k : ℝ) * (A_seed1 k j : ℝ) - (A_seed1 i k : ℝ) * (E2_seed1 k j : ℝ))) = 0 := by
        intro i j
        have heq := congrArg (fun M => M i j) hXP
        simp only [Matrix.mul_apply, P_seed1, Matrix.of_apply] at heq
        have hsL : (∑ k : Fin 5, X i k * (1 / 36 * (A_seed1 k j : ℝ))) =
            ∑ k : Fin 5, (X 0 1 * (E1_seed1 i k : ℝ) + X 1 2 * (E2_seed1 i k : ℝ)) * (1 / 36 * (A_seed1 k j : ℝ)) :=
          Finset.sum_congr rfl fun k _ => by rw [hX_decomp i k]
        have hsR : (∑ k : Fin 5, 1 / 36 * (A_seed1 i k : ℝ) * X k j) =
            ∑ k : Fin 5, 1 / 36 * (A_seed1 i k : ℝ) * (X 0 1 * (E1_seed1 k j : ℝ) + X 1 2 * (E2_seed1 k j : ℝ)) :=
          Finset.sum_congr rfl fun k _ => by rw [hX_decomp k j]
        rw [hsL, hsR] at heq
        have hlin : (1 / 36 : ℝ) * (
            X 0 1 * (∑ k : Fin 5, ((E1_seed1 i k : ℝ) * (A_seed1 k j : ℝ) - (A_seed1 i k : ℝ) * (E1_seed1 k j : ℝ))) +
            X 1 2 * (∑ k : Fin 5, ((E2_seed1 i k : ℝ) * (A_seed1 k j : ℝ) - (A_seed1 i k : ℝ) * (E2_seed1 k j : ℝ)))) =
            (∑ k : Fin 5, (X 0 1 * (E1_seed1 i k : ℝ) + X 1 2 * (E2_seed1 i k : ℝ)) * (1 / 36 * (A_seed1 k j : ℝ))) -
            (∑ k : Fin 5, 1 / 36 * (A_seed1 i k : ℝ) * (X 0 1 * (E1_seed1 k j : ℝ) + X 1 2 * (E2_seed1 k j : ℝ))) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        linarith
      have eq1 := hcomm 0 1
      have eq2 := hcomm 2 1
      have r1 : (∑ k : Fin 5, ((E1_seed1 0 k : ℝ) * (A_seed1 k 1 : ℝ) - (A_seed1 0 k : ℝ) * (E1_seed1 k 1 : ℝ))) = -30 := by
        exact_mod_cast hC1_01
      have r2 : (∑ k : Fin 5, ((E2_seed1 0 k : ℝ) * (A_seed1 k 1 : ℝ) - (A_seed1 0 k : ℝ) * (E2_seed1 k 1 : ℝ))) = -6 := by
        exact_mod_cast hC2_01
      have r3 : (∑ k : Fin 5, ((E1_seed1 2 k : ℝ) * (A_seed1 k 1 : ℝ) - (A_seed1 2 k : ℝ) * (E1_seed1 k 1 : ℝ))) = -6 := by
        exact_mod_cast hC1_21
      have r4 : (∑ k : Fin 5, ((E2_seed1 2 k : ℝ) * (A_seed1 k 1 : ℝ) - (A_seed1 2 k : ℝ) * (E2_seed1 k 1 : ℝ))) = -14 := by
        exact_mod_cast hC2_21
      rw [r1, r2] at eq1
      rw [r3, r4] at eq2
      have ha0 : X 0 1 = 0 := by linarith
      have hb0 : X 1 2 = 0 := by linarith
      ext i j
      rw [hX_decomp i j, ha0, hb0]
      simp
  }

/-- Standard `2K₂ ⊔ K₁` seed on `Fin 5` (edges `{0,1}` and `{2,3}`). -/
def H_seed2 : SimpleGraph (Fin 5) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun i => by fin_cases i <;> decide⟩

instance : DecidableRel H_seed2.Adj := fun i j => by unfold H_seed2; infer_instance

lemma H_seed2_adj_iff (a b : Fin 5) :
    H_seed2.Adj a b ↔ s(a, b) = s((0 : Fin 5), 1) ∨ s(a, b) = s((2 : Fin 5), 3) := by
  simp only [H_seed2, Sym2.eq_iff]
  tauto

def A_seed2 (i j : Fin 5) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 6  | 0, 1 => 0  | 0, 2 => -3 | 0, 3 => 6  | 0, _ => -3
  | 1, 0 => 0  | 1, 1 => 14 | 1, 2 => -1 | 1, 3 => -2 | 1, _ => -3
  | 2, 0 => -3 | 2, 1 => -1 | 2, 2 => 13 | 2, 3 => 0  | 2, _ => -4
  | 3, 0 => 6  | 3, 1 => -2 | 3, 2 => 0  | 3, 3 => 7  | 3, _ => -4
  | _, 0 => -3 | _, 1 => -3 | _, 2 => -4 | _, 3 => -4 | _, _ => 5

noncomputable def P_seed2 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j => (1 / 15 : ℝ) * (A_seed2 i j : ℝ)

def E1_seed2 (i j : Fin 5) : ℤ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

def E2_seed2 (i j : Fin 5) : ℤ :=
  if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0

lemma isGoodProj_seed2 : IsGoodProj H_seed2 P_seed2 := by
  have hA_symm : ∀ i j : Fin 5, A_seed2 j i = A_seed2 i j := by decide
  have hA_idem : ∀ i j : Fin 5, ∑ k : Fin 5, A_seed2 i k * A_seed2 k j = 15 * A_seed2 i j := by decide
  have hA_tr : ∑ i : Fin 5, A_seed2 i i = 45 := by decide
  have hA_diag : ∀ i : Fin 5, 0 < A_seed2 i i := by decide
  have hA_nonpar : ∀ i j : Fin 5, i ≠ j → (A_seed2 i j) ^ 2 < A_seed2 i i * A_seed2 j j := by decide
  have hA_supp : ∀ i j : Fin 5, i ≠ j → (A_seed2 i j = 0 ↔ H_seed2.Adj i j) := by decide
  have hC1_01 : ∑ k : Fin 5, (E1_seed2 0 k * A_seed2 k 1 - A_seed2 0 k * E1_seed2 k 1) = 8 := by decide
  have hC2_01 : ∑ k : Fin 5, (E2_seed2 0 k * A_seed2 k 1 - A_seed2 0 k * E2_seed2 k 1) = 0 := by decide
  have hC1_23 : ∑ k : Fin 5, (E1_seed2 2 k * A_seed2 k 3 - A_seed2 2 k * E1_seed2 k 3) = 0 := by decide
  have hC2_23 : ∑ k : Fin 5, (E2_seed2 2 k * A_seed2 k 3 - A_seed2 2 k * E2_seed2 k 3) = -6 := by decide
  have htr_val : P_seed2.trace = 3 := by
    simp only [Matrix.trace, Matrix.diag_apply, P_seed2, Matrix.of_apply, ← Finset.mul_sum]
    have h := congrArg (Int.cast (R := ℝ)) hA_tr
    push_cast at h
    rw [h]; norm_num
  refine {
    symm := by ext i j; simp only [P_seed2, Matrix.transpose_apply, Matrix.of_apply, hA_symm i j]
    idem := by
      ext i j
      simp only [P_seed2, Matrix.mul_apply, Matrix.of_apply]
      have h := congrArg (Int.cast (R := ℝ)) (hA_idem i j)
      push_cast at h
      calc ∑ k : Fin 5, 1 / 15 * (A_seed2 i k : ℝ) * (1 / 15 * (A_seed2 k j : ℝ))
          = (1 / 15) ^ 2 * ∑ k : Fin 5, (A_seed2 i k : ℝ) * (A_seed2 k j : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = (1 / 15) ^ 2 * (15 * (A_seed2 i j : ℝ)) := by rw [h]
        _ = 1 / 15 * (A_seed2 i j : ℝ) := by ring
    trace_ge := by linarith [htr_val]
    trace_le := by norm_num [htr_val]
    diag_pos := fun i => by
      simp only [P_seed2, Matrix.of_apply]
      have hi : (0 : ℝ) < (A_seed2 i i : ℝ) := by exact_mod_cast hA_diag i
      linarith
    nonpar := fun i j hij => by
      simp only [P_seed2, Matrix.of_apply]
      have hij' : ((A_seed2 i j : ℝ)) ^ 2 < (A_seed2 i i : ℝ) * (A_seed2 j j : ℝ) := by
        exact_mod_cast hA_nonpar i j hij
      nlinarith
    support := fun i j hij => by
      simp only [P_seed2, Matrix.of_apply, mul_eq_zero, (by norm_num : (1 / 15 : ℝ) ≠ 0),
        false_or, Int.cast_eq_zero]
      exact hA_supp i j hij
    ssp := by
      intro X hXsymm hXdiag hXsupp hXP
      have hX_decomp : ∀ i j : Fin 5,
          X i j = X 0 1 * (E1_seed2 i j : ℝ) + X 2 3 * (E2_seed2 i j : ℝ) := by
        intro i j
        by_cases h1 : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
        · have hnot2 : ¬ ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) := by
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
          simp only [E1_seed2, E2_seed2, h1, hnot2, ↓reduceIte,
            Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero]
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact congrArg (fun M => M 0 1) hXsymm
        · by_cases h2 : (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
          · simp only [E1_seed2, E2_seed2, h1, h2, ↓reduceIte,
              Int.cast_one, Int.cast_zero, mul_one, mul_zero, zero_add]
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact congrArg (fun M => M 2 3) hXsymm
          · have hnadj : ¬ H_seed2.Adj i j := by
              change ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
              tauto
            simp only [E1_seed2, E2_seed2, h1, h2, ↓reduceIte,
              Int.cast_zero, mul_zero, add_zero, hXsupp i j hnadj]
      have hcomm : ∀ i j : Fin 5,
          X 0 1 * (∑ k : Fin 5, ((E1_seed2 i k : ℝ) * (A_seed2 k j : ℝ) - (A_seed2 i k : ℝ) * (E1_seed2 k j : ℝ))) +
          X 2 3 * (∑ k : Fin 5, ((E2_seed2 i k : ℝ) * (A_seed2 k j : ℝ) - (A_seed2 i k : ℝ) * (E2_seed2 k j : ℝ))) = 0 := by
        intro i j
        have heq := congrArg (fun M => M i j) hXP
        simp only [Matrix.mul_apply, P_seed2, Matrix.of_apply] at heq
        have hsL : (∑ k : Fin 5, X i k * (1 / 15 * (A_seed2 k j : ℝ))) =
            ∑ k : Fin 5, (X 0 1 * (E1_seed2 i k : ℝ) + X 2 3 * (E2_seed2 i k : ℝ)) * (1 / 15 * (A_seed2 k j : ℝ)) :=
          Finset.sum_congr rfl fun k _ => by rw [hX_decomp i k]
        have hsR : (∑ k : Fin 5, 1 / 15 * (A_seed2 i k : ℝ) * X k j) =
            ∑ k : Fin 5, 1 / 15 * (A_seed2 i k : ℝ) * (X 0 1 * (E1_seed2 k j : ℝ) + X 2 3 * (E2_seed2 k j : ℝ)) :=
          Finset.sum_congr rfl fun k _ => by rw [hX_decomp k j]
        rw [hsL, hsR] at heq
        have hlin : (1 / 15 : ℝ) * (
            X 0 1 * (∑ k : Fin 5, ((E1_seed2 i k : ℝ) * (A_seed2 k j : ℝ) - (A_seed2 i k : ℝ) * (E1_seed2 k j : ℝ))) +
            X 2 3 * (∑ k : Fin 5, ((E2_seed2 i k : ℝ) * (A_seed2 k j : ℝ) - (A_seed2 i k : ℝ) * (E2_seed2 k j : ℝ)))) =
            (∑ k : Fin 5, (X 0 1 * (E1_seed2 i k : ℝ) + X 2 3 * (E2_seed2 i k : ℝ)) * (1 / 15 * (A_seed2 k j : ℝ))) -
            (∑ k : Fin 5, 1 / 15 * (A_seed2 i k : ℝ) * (X 0 1 * (E1_seed2 k j : ℝ) + X 2 3 * (E2_seed2 k j : ℝ))) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        linarith
      have eq1 := hcomm 0 1
      have eq2 := hcomm 2 3
      have r1 : (∑ k : Fin 5, ((E1_seed2 0 k : ℝ) * (A_seed2 k 1 : ℝ) - (A_seed2 0 k : ℝ) * (E1_seed2 k 1 : ℝ))) = 8 := by
        exact_mod_cast hC1_01
      have r2 : (∑ k : Fin 5, ((E2_seed2 0 k : ℝ) * (A_seed2 k 1 : ℝ) - (A_seed2 0 k : ℝ) * (E2_seed2 k 1 : ℝ))) = 0 := by
        exact_mod_cast hC2_01
      have r3 : (∑ k : Fin 5, ((E1_seed2 2 k : ℝ) * (A_seed2 k 3 : ℝ) - (A_seed2 2 k : ℝ) * (E1_seed2 k 3 : ℝ))) = 0 := by
        exact_mod_cast hC1_23
      have r4 : (∑ k : Fin 5, ((E2_seed2 2 k : ℝ) * (A_seed2 k 3 : ℝ) - (A_seed2 2 k : ℝ) * (E2_seed2 k 3 : ℝ))) = -6 := by
        exact_mod_cast hC2_23
      rw [r1, r2] at eq1
      rw [r3, r4] at eq2
      have ha0 : X 0 1 = 0 := by linarith
      have hb0 : X 2 3 = 0 := by linarith
      ext i j
      rw [hX_decomp i j, ha0, hb0]
      simp
  }

/-- Base case `n = 5` with two complement edges: every `5`-vertex graph `H` with `2` edges admits `IsGoodProj`. -/
lemma good_proj_five_two_edges (H : SimpleGraph (Fin 5))
    {a₁ b₁ a₂ b₂ : Fin 5} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hne_pair : (a₁, b₁) ≠ (a₂, b₂))
    (hH_iff : ∀ i j : Fin 5, H.Adj i j ↔
      (i = a₁ ∧ j = b₁) ∨ (i = b₁ ∧ j = a₁) ∨ (i = a₂ ∧ j = b₂) ∨ (i = b₂ ∧ j = a₂)) :
    ∃ P : Matrix (Fin 5) (Fin 5) ℝ, IsGoodProj H P := by
  classical
  have h1_ne : a₁ ≠ b₁ := hab₁.ne
  have h2_ne : a₂ ≠ b₂ := hab₂.ne
  have hH_sym2 : ∀ i j : Fin 5, H.Adj i j ↔ s(i, j) = s(a₁, b₁) ∨ s(i, j) = s(a₂, b₂) := by
    intro i j
    rw [hH_iff i j, Sym2.eq_iff, Sym2.eq_iff]
    tauto
  by_cases hshare : (({a₁, b₁} : Finset (Fin 5)) ∩ {a₂, b₂}).Nonempty
  · obtain ⟨v, hv⟩ := hshare
    rw [Finset.mem_inter] at hv
    let x : Fin 5 := if v = a₁ then b₁ else a₁
    let y : Fin 5 := if v = a₂ then b₂ else a₂
    have hv1 : s(a₁, b₁) = s(x, v) := by
      rcases Finset.mem_insert.mp hv.1 with rfl | hv_b1
      · simp [x, Sym2.eq_swap]
      · rcases Finset.mem_singleton.mp hv_b1 with rfl
        simp [x, h1_ne.symm]
    have hv2 : s(a₂, b₂) = s(v, y) := by
      rcases Finset.mem_insert.mp hv.2 with rfl | hv_b2
      · simp [y]
      · rcases Finset.mem_singleton.mp hv_b2 with rfl
        simp [y, h2_ne.symm, Sym2.eq_swap]
    have hvx : v ≠ x := by
      rcases Finset.mem_insert.mp hv.1 with rfl | hv_b1
      · simp [x, h1_ne]
      · rcases Finset.mem_singleton.mp hv_b1 with rfl
        simp [x, h1_ne.symm]
    have hvy : v ≠ y := by
      rcases Finset.mem_insert.mp hv.2 with rfl | hv_b2
      · simp [y, h2_ne]
      · rcases Finset.mem_singleton.mp hv_b2 with rfl
        simp [y, h2_ne.symm]
    have hxy : x ≠ y := by
      intro heq
      have hs_eq : s(a₁, b₁) = s(a₂, b₂) := by rw [hv1, hv2, heq, Sym2.eq_swap]
      rcases Sym2.eq_iff.mp hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne_pair rfl
      · exact lt_asymm hab₁ hab₂
    obtain ⟨σ, hσx, hσv, hσy⟩ := exists_perm_three hvx.symm hxy hvy
      (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 2) (by decide : (1 : Fin 5) ≠ 2)
    refine ⟨P_seed1.submatrix σ σ, isGoodProj_seed1.reindex σ fun i j => ?_⟩
    rw [hH_sym2 i j, hv1, hv2]
    have h1 : s(i, j) = s(x, v) ↔ s(σ i, σ j) = s((0 : Fin 5), 1) := by
      rw [← hσx, ← hσv, Sym2.eq_iff, Sym2.eq_iff, σ.injective.eq_iff, σ.injective.eq_iff,
        σ.injective.eq_iff, σ.injective.eq_iff]
    have h2 : s(i, j) = s(v, y) ↔ s(σ i, σ j) = s((1 : Fin 5), 2) := by
      rw [← hσv, ← hσy, Sym2.eq_iff, Sym2.eq_iff, σ.injective.eq_iff, σ.injective.eq_iff,
        σ.injective.eq_iff, σ.injective.eq_iff]
    rw [h1, h2, ← H_seed1_adj_iff]
  · rw [Finset.not_nonempty_iff_eq_empty] at hshare
    have hdisj : ∀ u ∈ ({a₁, b₁} : Finset (Fin 5)), u ∉ ({a₂, b₂} : Finset (Fin 5)) :=
      fun u hu1 hu2 => Finset.notMem_empty u (hshare ▸ Finset.mem_inter.mpr ⟨hu1, hu2⟩)
    have ha1_a2 : a₁ ≠ a₂ := fun h => hdisj a₁ (by simp) (by simp [h])
    have ha1_b2 : a₁ ≠ b₂ := fun h => hdisj a₁ (by simp) (by simp [h])
    have hb1_a2 : b₁ ≠ a₂ := fun h => hdisj b₁ (by simp) (by simp [h])
    have hb1_b2 : b₁ ≠ b₂ := fun h => hdisj b₁ (by simp) (by simp [h])
    obtain ⟨σ, hσ0, hσ1, hσ2, hσ3⟩ := exists_perm_four
      h1_ne ha1_a2 ha1_b2 hb1_a2 hb1_b2 h2_ne
      (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 3)
      (by decide : (1 : Fin 5) ≠ 2) (by decide : (1 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 3)
    refine ⟨P_seed2.submatrix σ σ, isGoodProj_seed2.reindex σ fun i j => ?_⟩
    rw [hH_sym2 i j]
    have h1 : s(i, j) = s(a₁, b₁) ↔ s(σ i, σ j) = s((0 : Fin 5), 1) := by
      rw [← hσ0, ← hσ1, Sym2.eq_iff, Sym2.eq_iff, σ.injective.eq_iff, σ.injective.eq_iff,
        σ.injective.eq_iff, σ.injective.eq_iff]
    have h2 : s(i, j) = s(a₂, b₂) ↔ s(σ i, σ j) = s((2 : Fin 5), 3) := by
      rw [← hσ2, ← hσ3, Sym2.eq_iff, Sym2.eq_iff, σ.injective.eq_iff, σ.injective.eq_iff,
        σ.injective.eq_iff, σ.injective.eq_iff]
    rw [h1, h2, ← H_seed2_adj_iff]


noncomputable def cayleyNum {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - K) * (1 + K).adjugate

lemma cayley_eq_cayleyNum {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    cayley K = ((1 + K).det)⁻¹ • cayleyNum K := rfl

lemma dotProduct_cayley_mulVec {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : Kᵀ = -K)
    (u v : Fin d → ℝ) :
    dotProduct (cayley K *ᵥ u) (cayley K *ᵥ v) = dotProduct u v := by
  have ho := (cayley_orthogonal hK).1
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ho, Matrix.vecMul_one]

lemma isLinePoly_cayleyNum_entry {d : ℕ} (i j : Fin d) :
    IsLinePoly (fun K : ↥(skewSubmodule d) => cayleyNum K.1 i j) := by
  have hentry : ∀ a b : Fin d, IsLinePoly (fun K : ↥(skewSubmodule d) => K.1 a b) := fun a b =>
    isLinePoly_linear {
      toFun := fun K : ↥(skewSubmodule d) => K.1 a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1p : ∀ a b : Fin d, IsLinePoly (fun K : ↥(skewSubmodule d) => (1 + K.1) a b) := fun a b =>
    (isLinePoly_const ((1 : Matrix (Fin d) (Fin d) ℝ) a b)).add (hentry a b)
  have h1m : ∀ a b : Fin d, IsLinePoly (fun K : ↥(skewSubmodule d) => (1 - K.1) a b) := fun a b =>
    (isLinePoly_const ((1 : Matrix (Fin d) (Fin d) ℝ) a b)).sub (hentry a b)
  simp_rw [cayleyNum, Matrix.mul_apply]
  exact isLinePoly_finset_sum Finset.univ fun k _ =>
    (h1m i k).mul (isLinePoly_adjugate (fun K : ↥(skewSubmodule d) => 1 + K.1) h1p k j)

lemma cayley_mulVec_eq_of_linear {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : Kᵀ = -K)
    {u w : Fin d → ℝ} (heq : (1 + K) *ᵥ w = (1 - K) *ᵥ u) :
    cayley K *ᵥ u = w := by
  have hdet : (1 + K).det ≠ 0 := det_one_add_skew_ne_zero hK
  have h1 : (1 + K) *ᵥ (cayley K *ᵥ u) = (1 + K) *ᵥ w := by
    rw [Matrix.mulVec_mulVec, one_add_mul_cayley hdet, heq]
  have hsub : (1 + K) *ᵥ (cayley K *ᵥ u - w) = 0 := by
    rw [Matrix.mulVec_sub, h1, sub_self]
  have hadj := congrArg ((1 + K).adjugate *ᵥ ·) hsub
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  exact sub_eq_zero.mp ((smul_eq_zero.mp hadj).resolve_left hdet)

lemma exists_cayley_unit_of_pos {d : ℕ} {u x : Fin d → ℝ}
    (hu : dotProduct u u = 1) (hx : dotProduct x x = 1) (hpos : 0 < 1 + dotProduct u x) :
    ∃ K : ↥(skewSubmodule d),
      cayley K.1 *ᵥ u = x ∧
      ∀ z : Fin d → ℝ, dotProduct u z = 0 → dotProduct x z = 0 → cayley K.1 *ᵥ z = z := by
  let c : ℝ := 1 + dotProduct u x
  have hc_ne : c ≠ 0 := hpos.ne'
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => c⁻¹ * (u i * x j - x i * u j)
  have hM_skew : M ∈ skewSubmodule d := by
    change Mᵀ = -M
    ext i j
    simp only [M, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    ring
  refine ⟨⟨M, hM_skew⟩, ?_, ?_⟩
  · apply cayley_mulVec_eq_of_linear hM_skew
    ext i
    have h1 : (M *ᵥ x) i = c⁻¹ * (u i - (dotProduct u x) * x i) := by
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
      calc ∑ j : Fin d, c⁻¹ * (u i * x j - x i * u j) * x j
          = c⁻¹ * (u i * (∑ j : Fin d, x j * x j) - x i * (∑ j : Fin d, u j * x j)) := by
              simp only [_root_.mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = c⁻¹ * (u i - (dotProduct u x) * x i) := by
              change c⁻¹ * (u i * dotProduct x x - x i * dotProduct u x) = _
              rw [hx]; ring
    have h2 : (M *ᵥ u) i = c⁻¹ * ((dotProduct u x) * u i - x i) := by
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
      have hxu : dotProduct x u = dotProduct u x := dotProduct_comm x u
      calc ∑ j : Fin d, c⁻¹ * (u i * x j - x i * u j) * u j
          = c⁻¹ * (u i * (∑ j : Fin d, x j * u j) - x i * (∑ j : Fin d, u j * u j)) := by
              simp only [_root_.mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = c⁻¹ * ((dotProduct u x) * u i - x i) := by
              change c⁻¹ * (u i * dotProduct x u - x i * dotProduct u u) = _
              rw [hu, hxu]; ring
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply, h1, h2]
    have hc_def : dotProduct u x = c - 1 := by simp [c]
    rw [hc_def]
    field_simp [hc_ne]
    ring
  · intro z huz hxz
    apply cayley_mulVec_eq_of_linear hM_skew
    have hMz : M *ᵥ z = 0 := by
      ext i
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      calc ∑ j : Fin d, c⁻¹ * (u i * x j - x i * u j) * z j
          = c⁻¹ * (u i * dotProduct x z - x i * dotProduct u z) := by
              simp only [dotProduct, _root_.mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [huz, hxz]; ring
    simp [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hMz]

lemma exists_cayley_pm_unit {d : ℕ} {u x : Fin d → ℝ}
    (hu : dotProduct u u = 1) (hx : dotProduct x x = 1) :
    ∃ (K : ↥(skewSubmodule d)) (s : ℝ), (s = 1 ∨ s = -1) ∧
      cayley K.1 *ᵥ u = s • x ∧
      ∀ z : Fin d → ℝ, dotProduct u z = 0 → dotProduct x z = 0 → cayley K.1 *ᵥ z = z := by
  by_cases hpos : 0 < 1 + dotProduct u x
  · obtain ⟨K, hKu, hKz⟩ := exists_cayley_unit_of_pos hu hx hpos
    exact ⟨K, 1, Or.inl rfl, by simpa using hKu, hKz⟩
  · have hpos_neg : 0 < 1 + dotProduct u (-x) := by
      rw [dotProduct_neg]; linarith
    have hx_neg : dotProduct (-x) (-x) = 1 := by simp [hx]
    obtain ⟨K, hKu, hKz⟩ := exists_cayley_unit_of_pos hu hx_neg hpos_neg
    refine ⟨K, -1, Or.inr rfl, by simpa using hKu, fun z huz hxz => hKz z huz ?_⟩
    rw [neg_dotProduct, hxz, neg_zero]

lemma exists_two_cayley_pm_orthonormal {d : ℕ} {u₁ u₂ x₁ x₂ : Fin d → ℝ}
    (hu₁ : dotProduct u₁ u₁ = 1) (hu₂ : dotProduct u₂ u₂ = 1) (hu₁₂ : dotProduct u₁ u₂ = 0)
    (hx₁ : dotProduct x₁ x₁ = 1) (hx₂ : dotProduct x₂ x₂ = 1) (hx₁₂ : dotProduct x₁ x₂ = 0) :
    ∃ (K₁ K₂ : ↥(skewSubmodule d)) (s₁ s₂ : ℝ),
      (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      (cayley K₂.1 * cayley K₁.1) *ᵥ u₁ = s₁ • x₁ ∧
      (cayley K₂.1 * cayley K₁.1) *ᵥ u₂ = s₂ • x₂ := by
  obtain ⟨K₁, s₁, hs₁, h1_u1, _⟩ := exists_cayley_pm_unit hu₁ hx₁
  let v₂ : Fin d → ℝ := cayley K₁.1 *ᵥ u₂
  have hv₂_unit : dotProduct v₂ v₂ = 1 := by
    rw [dotProduct_cayley_mulVec K₁.2, hu₂]
  have hv₂_x1 : dotProduct v₂ x₁ = 0 := by
    have horth : dotProduct (cayley K₁.1 *ᵥ u₁) v₂ = 0 := by
      rw [dotProduct_cayley_mulVec K₁.2, hu₁₂]
    rw [h1_u1, smul_dotProduct, smul_eq_mul, dotProduct_comm x₁ v₂] at horth
    rcases hs₁ with rfl | rfl <;> linarith
  obtain ⟨K₂, s₂, hs₂, h2_v2, h2_fix⟩ := exists_cayley_pm_unit hv₂_unit hx₂
  refine ⟨K₁, K₂, s₁, s₂, hs₁, hs₂, ?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, h1_u1, Matrix.mulVec_smul, h2_fix x₁ hv₂_x1 (dotProduct_comm x₁ x₂ ▸ hx₁₂)]
  · rw [← Matrix.mulVec_mulVec]; exact h2_v2

lemma fin_eq_castSucc_or_last {m : ℕ} (a : Fin (m + 1)) :
    (∃ i : Fin m, a = Fin.castSucc i) ∨ a = Fin.last m :=
  Fin.lastCases (motive := fun x => (∃ i : Fin m, x = Fin.castSucc i) ∨ x = Fin.last m)
    (Or.inr rfl) (fun i => Or.inl ⟨i, rfl⟩) a

lemma fin_eq_castAdd_or_natAdd {s₁ s₂ : ℕ} (a : Fin (s₁ + s₂)) :
    (∃ i : Fin s₁, a = Fin.castAdd s₂ i) ∨ (∃ j : Fin s₂, a = Fin.natAdd s₁ j) :=
  Fin.addCases (motive := fun x => (∃ i : Fin s₁, x = Fin.castAdd s₂ i) ∨ (∃ j : Fin s₂, x = Fin.natAdd s₁ j))
    (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) a

/-! ### Core Gram Representations (`IsCoreGram`) and Stress-Freeness (`IsStressFree`) -/

structure IsCoreGram {s r : ℕ} (F : SimpleGraph (Fin s)) (M : Matrix (Fin s) (Fin r) ℝ) : Prop where
  row_norm_pos : ∀ i : Fin s, 0 < dotProduct (M i) (M i)
  nonpar : ∀ i j : Fin s, i ≠ j →
    (dotProduct (M i) (M j)) ^ 2 < dotProduct (M i) (M i) * dotProduct (M j) (M j)
  support : ∀ i j : Fin s, i ≠ j → (dotProduct (M i) (M j) = 0 ↔ F.Adj i j)

def IsStressFree {s r : ℕ} (F : SimpleGraph (Fin s)) (M : Matrix (Fin s) (Fin r) ℝ) : Prop :=
  ∀ X : Matrix (Fin s) (Fin s) ℝ,
    X.IsSymm → (∀ i, X i i = 0) → (∀ i j, ¬ F.Adj i j → X i j = 0) → X * M = 0 → X = 0

lemma IsCoreGram.reindex {s s' r : ℕ} {F : SimpleGraph (Fin s)} {F' : SimpleGraph (Fin s')}
    {M : Matrix (Fin s) (Fin r) ℝ} (h : IsCoreGram F M) (σ : Fin s' ≃ Fin s)
    (hF : ∀ i j, F'.Adj i j ↔ F.Adj (σ i) (σ j)) :
    IsCoreGram F' (M.submatrix σ id) where
  row_norm_pos := fun i => h.row_norm_pos (σ i)
  nonpar := fun i j hij => h.nonpar (σ i) (σ j) (σ.injective.ne hij)
  support := fun i j hij => (h.support (σ i) (σ j) (σ.injective.ne hij)).trans (hF i j).symm

lemma IsStressFree.reindex {s s' r : ℕ} {F : SimpleGraph (Fin s)} {F' : SimpleGraph (Fin s')}
    {M : Matrix (Fin s) (Fin r) ℝ} (hsf : IsStressFree F M) (σ : Fin s' ≃ Fin s)
    (hF : ∀ i j, F'.Adj i j ↔ F.Adj (σ i) (σ j)) :
    IsStressFree F' (M.submatrix σ id) := by
  intro X hXsymm hXdiag hXsupp hXM
  let Y : Matrix (Fin s) (Fin s) ℝ := X.submatrix σ.symm σ.symm
  have hYsymm : Y.IsSymm := hXsymm.submatrix σ.symm
  have hYdiag : ∀ i, Y i i = 0 := fun i => hXdiag (σ.symm i)
  have hYsupp : ∀ i j, ¬ F.Adj i j → Y i j = 0 := fun i j hn =>
    hXsupp (σ.symm i) (σ.symm j) (by simpa [hF] using hn)
  have hYM : Y * M = 0 := by
    ext i a
    have heq := congrArg (fun Z => Z (σ.symm i) a) hXM
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.zero_apply] at heq ⊢
    rw [← Equiv.sum_comp σ (fun k => Y i k * M k a)]
    simpa [Y] using heq
  have hY0 := hsf Y hYsymm hYdiag hYsupp hYM
  ext i j
  have := congrArg (fun Z => Z (σ i) (σ j)) hY0
  simpa [Y] using this

lemma IsCoreGram.padColZero {s r : ℕ} {F : SimpleGraph (Fin s)} {M : Matrix (Fin s) (Fin r) ℝ}
    (h : IsCoreGram F M) :
    IsCoreGram F (Matrix.of fun i => Fin.lastCases 0 (M i)) := by
  let P : Matrix (Fin s) (Fin (r + 1)) ℝ := Matrix.of fun i => Fin.lastCases 0 (M i)
  have hdot : ∀ i j : Fin s, dotProduct (P i) (P j) = dotProduct (M i) (M j) := fun i j => by
    simp [P, dotProduct, Fin.sum_univ_castSucc]
  exact {
    row_norm_pos := fun i => by rw [hdot]; exact h.row_norm_pos i
    nonpar := fun i j hij => by rw [hdot, hdot, hdot]; exact h.nonpar i j hij
    support := fun i j hij => by rw [hdot]; exact h.support i j hij
  }

lemma IsCoreGram.castCols {s r₁ r₂ : ℕ} {F : SimpleGraph (Fin s)} {M : Matrix (Fin s) (Fin r₁) ℝ}
    (hr : r₁ = r₂) (h : IsCoreGram F M) :
    IsCoreGram F (M.submatrix id (finCongr hr).symm) := by
  subst hr
  simpa using h

lemma IsStressFree.castCols {s r₁ r₂ : ℕ} {F : SimpleGraph (Fin s)} {M : Matrix (Fin s) (Fin r₁) ℝ}
    (hr : r₁ = r₂) (h : IsStressFree F M) :
    IsStressFree F (M.submatrix id (finCongr hr).symm) := by
  subst hr
  simpa using h

/-! ### Pendant Gram Row Extension in `ℝ^d` (`d ≥ 3`) -/

lemma pendant_gram_step {m d : ℕ} {H : SimpleGraph (Fin m)} {Hplus : SimpleGraph (Fin (m + 1))}
    {M : Matrix (Fin m) (Fin d) ℝ} (hM : IsCoreGram H M) (p : Fin m) (hd : 3 ≤ d)
    (hH_old : ∀ i j : Fin m, Hplus.Adj (Fin.castSucc i) (Fin.castSucc j) ↔ H.Adj i j)
    (hH_new : ∀ i : Fin m, Hplus.Adj (Fin.castSucc i) (Fin.last m) ↔ i = p) :
    ∃ M' : Matrix (Fin (m + 1)) (Fin d) ℝ,
      IsCoreGram Hplus M' ∧ (IsStressFree H M → IsStressFree Hplus M') := by
  classical
  let k₀ : Fin d := ⟨0, by omega⟩
  let k₁ : Fin d := ⟨1, by omega⟩
  let k₂ : Fin d := ⟨2, by omega⟩
  have hk01 : k₀ ≠ k₁ := by simp [k₀, k₁]
  have hk02 : k₀ ≠ k₂ := by simp [k₀, k₂]
  have hk12 : k₁ ≠ k₂ := by simp [k₁, k₂]
  let e₀ : Fin d → ℝ := Pi.single k₀ 1
  let e₁ : Fin d → ℝ := Pi.single k₁ 1
  let e₂ : Fin d → ℝ := Pi.single k₂ 1
  let S_p : Submodule ℝ (Fin d → ℝ) :=
    { carrier := {w | dotProduct (M p) w = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by change dotProduct (M p) (x + y) = 0; rw [dotProduct_add, hx, hy, add_zero]
      smul_mem' := fun c {x} hx => by change dotProduct (M p) (c • x) = 0; rw [dotProduct_smul, hx, smul_zero] }
  -- Two linearly independent vectors in S_p
  have hex_indep : ∃ u₁ u₂ : ↥S_p, ∀ c₁ c₂ : ℝ, c₁ • u₁.1 + c₂ • u₂.1 = 0 → c₁ = 0 ∧ c₂ = 0 := by
    by_cases h0 : M p k₀ = 0
    · by_cases h1 : M p k₁ = 0
      · refine ⟨⟨e₀, by simp [S_p, e₀, h0]⟩, ⟨e₁, by simp [S_p, e₁, h1]⟩, fun c₁ c₂ hc => ?_⟩
        have eq0 := congrFun hc k₀
        have eq1 := congrFun hc k₁
        simp [e₀, e₁, hk01, hk01.symm] at eq0 eq1
        exact ⟨eq0, eq1⟩
      · let v₂ : Fin d → ℝ := (M p k₁) • e₂ - (M p k₂) • e₁
        have hv₂ : v₂ ∈ S_p := by
          change dotProduct (M p) v₂ = 0
          simp [v₂, e₁, e₂, dotProduct_sub, dotProduct_smul]; ring
        refine ⟨⟨e₀, by simp [S_p, e₀, h0]⟩, ⟨v₂, hv₂⟩, fun c₁ c₂ hc => ?_⟩
        have eq0 := congrFun hc k₀
        have eq2 := congrFun hc k₂
        simp [e₀, e₁, e₂, v₂, hk01, hk02, hk02.symm, hk12.symm] at eq0 eq2
        exact ⟨eq0, eq2.resolve_right h1⟩
    · let v₁ : Fin d → ℝ := (M p k₀) • e₁ - (M p k₁) • e₀
      let v₂ : Fin d → ℝ := (M p k₀) • e₂ - (M p k₂) • e₀
      have hv₁ : v₁ ∈ S_p := by
        change dotProduct (M p) v₁ = 0
        simp [v₁, e₀, e₁, dotProduct_sub, dotProduct_smul]; ring
      have hv₂ : v₂ ∈ S_p := by
        change dotProduct (M p) v₂ = 0
        simp [v₂, e₀, e₂, dotProduct_sub, dotProduct_smul]; ring
      refine ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, fun c₁ c₂ hc => ?_⟩
      have eq1 := congrFun hc k₁
      have eq2 := congrFun hc k₂
      simp [e₀, e₁, e₂, v₁, v₂, hk01.symm, hk02.symm, hk12, hk12.symm] at eq1 eq2
      exact ⟨eq1.resolve_right h0, eq2.resolve_right h0⟩
  obtain ⟨u₁, u₂, hindep⟩ := hex_indep
  -- Polynomial constraints on S_p: Sum (Fin m) {i : Fin m // i ≠ p}
  let Idx := Fin m ⊕ {i : Fin m // i ≠ p}
  let f : Idx → ↥S_p → ℝ := fun idx w =>
    match idx with
    | Sum.inl i => dotProduct (M i) (M i) * dotProduct w.1 w.1 - (dotProduct (M i) w.1) ^ 2
    | Sum.inr ⟨i, _⟩ => dotProduct (M i) w.1
  have coord_poly : ∀ a : Fin d, IsLinePoly (fun w : ↥S_p => w.1 a) := fun a =>
    isLinePoly_linear { toFun := fun w : ↥S_p => w.1 a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have dot_const_poly : ∀ v : Fin d → ℝ, IsLinePoly (fun w : ↥S_p => dotProduct v w.1) := fun v =>
    isLinePoly_finset_sum Finset.univ fun a _ => (isLinePoly_const (v a)).mul (coord_poly a)
  have norm_poly : IsLinePoly (fun w : ↥S_p => dotProduct w.1 w.1) :=
    isLinePoly_finset_sum Finset.univ fun a _ => (coord_poly a).mul (coord_poly a)
  have hpoly : ∀ idx ∈ (Finset.univ : Finset Idx), IsLinePoly (f idx) := by
    rintro (i | ⟨i, _⟩) _
    · dsimp [f]; simp_rw [sq]
      exact ((isLinePoly_const (dotProduct (M i) (M i))).mul norm_poly).sub
        ((dot_const_poly (M i)).mul (dot_const_poly (M i)))
    · exact dot_const_poly (M i)
  -- Cauchy-Schwarz vector identity: ‖‖a‖² b - (a ⬝ b) a‖² = ‖a‖² (‖a‖² ‖b‖² - (a ⬝ b)²)
  have hCS_vec : ∀ (a b : Fin d → ℝ),
      let z := (dotProduct a a) • b - (dotProduct a b) • a
      dotProduct z z = dotProduct a a * (dotProduct a a * dotProduct b b - (dotProduct a b) ^ 2) := by
    intro a b z
    dsimp [z]
    have hba : dotProduct b a = dotProduct a b := dotProduct_comm b a
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, hba, smul_eq_mul]
    ring
  have hne : ∀ idx ∈ (Finset.univ : Finset Idx), ∃ w : ↥S_p, f idx w ≠ 0 := by
    rintro (i | ⟨i, hip⟩) _
    · by_contra hall0
      push Not at hall0
      have h10 := hall0 u₁
      have h20 := hall0 u₂
      dsimp [f] at h10 h20
      have hMi_pos := hM.row_norm_pos i
      have hz1 : (dotProduct (M i) (M i)) • u₁.1 - (dotProduct (M i) u₁.1) • (M i) = 0 := by
        have hid := hCS_vec (M i) u₁.1
        rw [h10, mul_zero] at hid
        ext a
        have hle : (((dotProduct (M i) (M i)) • u₁.1 - (dotProduct (M i) u₁.1) • (M i)) a) ^ 2 ≤
            dotProduct ((dotProduct (M i) (M i)) • u₁.1 - (dotProduct (M i) u₁.1) • (M i))
              ((dotProduct (M i) (M i)) • u₁.1 - (dotProduct (M i) u₁.1) • (M i)) := by
          simp only [dotProduct, sq]
          exact Finset.single_le_sum (fun b _ => mul_self_nonneg _) (Finset.mem_univ a)
        exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hid) (sq_nonneg _))
      have hz2 : (dotProduct (M i) (M i)) • u₂.1 - (dotProduct (M i) u₂.1) • (M i) = 0 := by
        have hid := hCS_vec (M i) u₂.1
        rw [h20, mul_zero] at hid
        ext a
        have hle : (((dotProduct (M i) (M i)) • u₂.1 - (dotProduct (M i) u₂.1) • (M i)) a) ^ 2 ≤
            dotProduct ((dotProduct (M i) (M i)) • u₂.1 - (dotProduct (M i) u₂.1) • (M i))
              ((dotProduct (M i) (M i)) • u₂.1 - (dotProduct (M i) u₂.1) • (M i)) := by
          simp only [dotProduct, sq]
          exact Finset.single_le_sum (fun b _ => mul_self_nonneg _) (Finset.mem_univ a)
        exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hid) (sq_nonneg _))
      have hu1_dot_ne : dotProduct (M i) u₁.1 ≠ 0 := by
        intro hd0
        rw [hd0, zero_smul, sub_zero] at hz1
        have hu1_0 : u₁.1 = 0 := (smul_eq_zero.mp hz1).resolve_left hMi_pos.ne'
        have := (hindep 1 0 (by simp [hu1_0])).1
        norm_num at this
      have hcomb : (dotProduct (M i) u₂.1) • u₁.1 + (- dotProduct (M i) u₁.1) • u₂.1 = 0 := by
        have hsc : (dotProduct (M i) (M i)) •
            ((dotProduct (M i) u₂.1) • u₁.1 + (- dotProduct (M i) u₁.1) • u₂.1) = 0 := by
          ext a
          have e1 := congrFun hz1 a
          have e2 := congrFun hz2 a
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at e1 e2 ⊢
          linear_combination (dotProduct (M i) u₂.1) * e1 - (dotProduct (M i) u₁.1) * e2
        exact (smul_eq_zero.mp hsc).resolve_left hMi_pos.ne'
      exact hu1_dot_ne (neg_eq_zero.mp (hindep _ _ hcomb).2)
    · let z : Fin d → ℝ := (dotProduct (M p) (M p)) • (M i) - (dotProduct (M p) (M i)) • (M p)
      have hz_mem : z ∈ S_p := by
        change dotProduct (M p) z = 0
        simp only [z, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
      refine ⟨⟨z, hz_mem⟩, ?_⟩
      dsimp [f]
      have hpos : 0 < dotProduct (M p) (M p) * dotProduct (M i) (M i) - (dotProduct (M p) (M i)) ^ 2 := by
        linarith [hM.nonpar p i hip.symm]
      have hid : dotProduct (M i) z =
          dotProduct (M p) (M p) * dotProduct (M i) (M i) - (dotProduct (M p) (M i)) ^ 2 := by
        simp only [z, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm (M i) (M p)]
        ring
      rw [hid]
      exact hpos.ne'
  obtain ⟨w, hw⟩ := exists_forall_ne_zero_of_isLinePoly Finset.univ f hpoly hne
  have hw_nonpar : ∀ i : Fin m, (dotProduct (M i) w.1) ^ 2 < dotProduct (M i) (M i) * dotProduct w.1 w.1 := by
    intro i
    have hne_i : dotProduct (M i) (M i) * dotProduct w.1 w.1 - (dotProduct (M i) w.1) ^ 2 ≠ 0 :=
      hw (Sum.inl i) (Finset.mem_univ _)
    have hid := hCS_vec (M i) w.1
    have hnn : 0 ≤ dotProduct ((dotProduct (M i) (M i)) • w.1 - (dotProduct (M i) w.1) • (M i))
        ((dotProduct (M i) (M i)) • w.1 - (dotProduct (M i) w.1) • (M i)) :=
      Finset.sum_nonneg fun a _ => mul_self_nonneg _
    have hMp_pos := hM.row_norm_pos i
    have hge : 0 ≤ dotProduct (M i) (M i) * dotProduct w.1 w.1 - (dotProduct (M i) w.1) ^ 2 := by
      nlinarith
    have hgt : 0 < dotProduct (M i) (M i) * dotProduct w.1 w.1 - (dotProduct (M i) w.1) ^ 2 :=
      lt_of_le_of_ne hge hne_i.symm
    linarith
  have hw_norm_pos : 0 < dotProduct w.1 w.1 := by
    have hp := hw_nonpar p
    have h0 : dotProduct (M p) w.1 = 0 := w.2
    have hMp := hM.row_norm_pos p
    rw [h0] at hp
    nlinarith
  let M' : Matrix (Fin (m + 1)) (Fin d) ℝ := Matrix.of (Fin.lastCases w.1 fun i => M i)
  have hM'_c : ∀ i : Fin m, M' (Fin.castSucc i) = M i := fun i => by ext a; simp [M']
  have hM'_l : M' (Fin.last m) = w.1 := by ext a; simp [M']
  refine ⟨M', {
    row_norm_pos := fun a => by
      rcases fin_eq_castSucc_or_last a with ⟨i, rfl⟩ | rfl
      · rw [hM'_c]; exact hM.row_norm_pos i
      · rw [hM'_l]; exact hw_norm_pos
    nonpar := fun a b hab => by
      rcases fin_eq_castSucc_or_last a with ⟨i, rfl⟩ | rfl <;> rcases fin_eq_castSucc_or_last b with ⟨j, rfl⟩ | rfl
      · rw [hM'_c, hM'_c]; exact hM.nonpar i j (fun h => hab (congrArg Fin.castSucc h))
      · rw [hM'_c, hM'_l]; exact hw_nonpar i
      · rw [hM'_l, hM'_c, dotProduct_comm w.1 (M j), mul_comm (dotProduct w.1 w.1)]
        exact hw_nonpar j
      · exact False.elim (hab rfl)
    support := fun a b hab => by
      rcases fin_eq_castSucc_or_last a with ⟨i, rfl⟩ | rfl <;> rcases fin_eq_castSucc_or_last b with ⟨j, rfl⟩ | rfl
      · rw [hM'_c, hM'_c, hH_old]
        exact hM.support i j (fun h => hab (congrArg Fin.castSucc h))
      · rw [hM'_c, hM'_l, hH_new]
        by_cases hip : i = p
        · subst hip; exact ⟨fun _ => rfl, fun _ => w.2⟩
        · exact ⟨fun h0 => False.elim (hw (Sum.inr ⟨i, hip⟩) (Finset.mem_univ _) h0),
                 fun h => False.elim (hip h)⟩
      · rw [hM'_l, hM'_c, dotProduct_comm w.1 (M j), Hplus.adj_comm, hH_new]
        by_cases hjp : j = p
        · subst hjp; exact ⟨fun _ => rfl, fun _ => w.2⟩
        · exact ⟨fun h0 => False.elim (hw (Sum.inr ⟨j, hjp⟩) (Finset.mem_univ _) h0),
                 fun h => False.elim (hjp h)⟩
      · exact False.elim (hab rfl)
  }, fun hsf X hXsymm hXdiag hXsupp hXM' => ?_⟩
  -- Stress-freeness preservation for pendant step!
  have hX_lo : ∀ i : Fin m, i ≠ p → X (Fin.last m) (Fin.castSucc i) = 0 := fun i hip =>
    hXsupp _ _ (by rw [Hplus.adj_comm, hH_new]; exact hip)
  have hX_lp : X (Fin.last m) (Fin.castSucc p) = 0 := by
    have hrow : ∑ b : Fin (m + 1), X (Fin.last m) b • M' b = 0 := by
      ext a
      simpa [Matrix.mul_apply, Pi.smul_apply, smul_eq_mul] using
        congrArg (fun Z => Z (Fin.last m) a) hXM'
    rw [Fin.sum_univ_castSucc, hXdiag (Fin.last m), zero_smul, add_zero] at hrow
    rw [Finset.sum_eq_single p] at hrow
    · rw [hM'_c p] at hrow
      have hd := congrArg (dotProduct (M p)) hrow
      rw [dotProduct_smul, dotProduct_zero, smul_eq_mul] at hd
      exact (mul_eq_zero.mp hd).resolve_right (hM.row_norm_pos p).ne'
    · intro i _ hip; rw [hX_lo i hip, zero_smul]
    · intro h; exact False.elim (h (Finset.mem_univ p))
  have hX_last_l : ∀ i : Fin m, X (Fin.last m) (Fin.castSucc i) = 0 := fun i =>
    if hip : i = p then hip ▸ hX_lp else hX_lo i hip
  have hX_last_r : ∀ i : Fin m, X (Fin.castSucc i) (Fin.last m) = 0 := fun i => by
    have hsym : X (Fin.castSucc i) (Fin.last m) = X (Fin.last m) (Fin.castSucc i) :=
      congrArg (fun Z => Z (Fin.last m) (Fin.castSucc i)) hXsymm
    rw [hsym, hX_last_l i]
  let X₀ : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => X (Fin.castSucc i) (Fin.castSucc j)
  have hX₀_symm : X₀.IsSymm := by
    ext i j; exact congrArg (fun Z => Z (Fin.castSucc i) (Fin.castSucc j)) hXsymm
  have hX₀_diag : ∀ i, X₀ i i = 0 := fun i => hXdiag (Fin.castSucc i)
  have hX₀_supp : ∀ i j, ¬ H.Adj i j → X₀ i j = 0 := fun i j hn =>
    hXsupp _ _ (by rwa [hH_old])
  have hX₀_M : X₀ * M = 0 := by
    ext i a
    have heq := congrArg (fun Z => Z (Fin.castSucc i) a) hXM'
    simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, hX_last_r i, zero_mul, add_zero,
      Matrix.zero_apply] at heq
    have h1 : ∑ k : Fin m, X (Fin.castSucc i) (Fin.castSucc k) * M k a = 0 := by
      simpa [hM'_c] using heq
    exact h1
  have hX₀_0 := hsf X₀ hX₀_symm hX₀_diag hX₀_supp hX₀_M
  ext a b
  rcases fin_eq_castSucc_or_last a with ⟨i, rfl⟩ | rfl <;> rcases fin_eq_castSucc_or_last b with ⟨j, rfl⟩ | rfl
  · exact congrArg (fun Z => Z i j) hX₀_0
  · simp [hX_last_r i]
  · simp [hX_last_l j]
  · simp [hXdiag (Fin.last m)]

/-! ### Path Graphs and Cycle Graphs (`core_gram_cycleGraph`) -/

lemma core_gram_pathGraph (r : ℕ) :
    ∃ M : Matrix (Fin (r + 1)) (Fin 3) ℝ, IsCoreGram (SimpleGraph.pathGraph (r + 1)) M := by
  induction r with
  | zero =>
    let M : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ a => if a = 0 then 1 else 0
    refine ⟨M, {
      row_norm_pos := fun i => by fin_cases i; norm_num [M, dotProduct, Fin.sum_univ_three]
      nonpar := fun i j hij => by fin_cases i; fin_cases j; exact False.elim (hij rfl)
      support := fun i j hij => by fin_cases i; fin_cases j; exact False.elim (hij rfl)
    }⟩
  | succ r ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨M', hM', _⟩ := pendant_gram_step (Hplus := SimpleGraph.pathGraph (r + 2)) hM (Fin.last r) (by omega)
      (fun i j => by simp [SimpleGraph.pathGraph_adj])
      (fun i => by
        have hi := i.2
        rw [SimpleGraph.pathGraph_adj, Fin.ext_iff]
        simp only [Fin.val_castSucc, Fin.val_last]
        omega)
    exact ⟨M', hM'⟩

def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma cross3_zero (a b : Fin 3 → ℝ) : cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
lemma cross3_one (a b : Fin 3 → ℝ) : cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
lemma cross3_two (a b : Fin 3 → ℝ) : cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

lemma dotProduct_self_cross3_left (a b : Fin 3 → ℝ) : dotProduct a (cross3 a b) = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, cross3_zero, cross3_one, cross3_two]
  ring

lemma dotProduct_self_cross3_right (a b : Fin 3 → ℝ) : dotProduct b (cross3 a b) = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, cross3_zero, cross3_one, cross3_two]
  ring

lemma dotProduct_cross3_self (a b : Fin 3 → ℝ) :
    dotProduct (cross3 a b) (cross3 a b) =
    dotProduct a a * dotProduct b b - (dotProduct a b) ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_three, cross3_zero, cross3_one, cross3_two]
  ring

lemma dotProduct_cross3_assoc (a b c : Fin 3 → ℝ) :
    dotProduct a (cross3 b c) = dotProduct (cross3 a b) c := by
  simp only [dotProduct, Fin.sum_univ_three, cross3_zero, cross3_one, cross3_two]
  ring

lemma cross3_cross3_norm_orth {a b c : Fin 3 → ℝ} (hab : dotProduct a b = 0) :
    dotProduct a a * dotProduct (cross3 b c) (cross3 b c) - (dotProduct a (cross3 b c)) ^ 2 =
    (dotProduct a c) ^ 2 * dotProduct b b := by
  have hlag := dotProduct_cross3_self a (cross3 b c)
  rw [← hlag]
  have hid : cross3 a (cross3 b c) = (dotProduct a c) • b - (dotProduct a b) • c := by
    ext k
    fin_cases k <;> simp [cross3, dotProduct, Fin.sum_univ_three] <;> ring
  rw [hid, hab, zero_smul, sub_zero, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

def A_C4_int (i j : Fin 4) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 1 | 0, _ => 0
  | 1, 2 => 1 | 1, _ => 0
  | 2, 0 => 1 | 2, 1 => 1 | 2, _ => 0
  | _, 2 => 1 | _, 3 => 1 | _, _ => 0

lemma core_gram_cycleGraph_three :
    ∃ M : Matrix (Fin 3) (Fin 4) ℝ, IsCoreGram (SimpleGraph.cycleGraph 3) M := by
  let M₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => if i = j then 1 else 0
  have h3 : IsCoreGram (SimpleGraph.cycleGraph 3) M₃ := {
    row_norm_pos := fun i => by fin_cases i <;> norm_num [M₃, dotProduct, Fin.sum_univ_three]
    nonpar := fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all [M₃, dotProduct]
    support := fun i j hij => by
      rw [SimpleGraph.cycleGraph_three_eq_top]
      fin_cases i <;> fin_cases j <;> simp_all [M₃, dotProduct]
  }
  exact ⟨_, h3.padColZero⟩

lemma core_gram_cycleGraph_four :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ, IsCoreGram (SimpleGraph.cycleGraph 4) M := by
  have hnorm : ∀ i : Fin 4, 0 < ∑ k : Fin 4, A_C4_int i k * A_C4_int i k := by decide
  have hnonpar : ∀ i j : Fin 4, i ≠ j →
      (∑ k : Fin 4, A_C4_int i k * A_C4_int j k) ^ 2 <
      (∑ k : Fin 4, A_C4_int i k * A_C4_int i k) * (∑ k : Fin 4, A_C4_int j k * A_C4_int j k) := by decide
  have hsupp : ∀ i j : Fin 4, i ≠ j →
      ((∑ k : Fin 4, A_C4_int i k * A_C4_int j k) = 0 ↔ (SimpleGraph.cycleGraph 4).Adj i j) := by decide
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i k => (A_C4_int i k : ℝ)
  refine ⟨M, {
    row_norm_pos := fun i => by
      simp only [M, dotProduct, Matrix.of_apply]
      exact_mod_cast hnorm i
    nonpar := fun i j hij => by
      simp only [M, dotProduct, Matrix.of_apply]
      exact_mod_cast hnonpar i j hij
    support := fun i j hij => by
      simp only [M, dotProduct, Matrix.of_apply]
      rw [show (∑ k : Fin 4, (A_C4_int i k : ℝ) * (A_C4_int j k : ℝ) = 0) ↔
          (∑ k : Fin 4, A_C4_int i k * A_C4_int j k = 0) by exact_mod_cast Iff.rfl]
      exact hsupp i j hij
  }⟩

lemma core_gram_cycleGraph_ge_five (k : ℕ) :
    ∃ M : Matrix (Fin (k + 5)) (Fin 4) ℝ, IsCoreGram (SimpleGraph.cycleGraph (k + 5)) M := by
  classical
  -- Step 1: pathGraph (k + 3) in ℝ^3
  obtain ⟨V, hV⟩ := core_gram_pathGraph (k + 2)
  let r := k + 3
  let p_last : Fin r := Fin.last (k + 2)
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hi0_ne_last : i₀ ≠ p_last := by simp [i₀, p_last, Fin.ext_iff]
  have hnadj_0_last : ¬ (SimpleGraph.pathGraph r).Adj i₀ p_last := by
    simp [SimpleGraph.pathGraph_adj, i₀, p_last, r]
  have hdot_0_last : dotProduct (V i₀) (V p_last) ≠ 0 := fun h0 =>
    hnadj_0_last ((hV.support i₀ p_last hi0_ne_last).mp h0)
  have hadj_0_1 : (SimpleGraph.pathGraph r).Adj i₀ i₁ := by
    rw [SimpleGraph.pathGraph_adj]; left; rfl
  have hdot_0_1 : dotProduct (V i₀) (V i₁) = 0 :=
    (hV.support i₀ i₁ (by simp [i₀, i₁])).mpr hadj_0_1
  -- Subspace S = (V p_last)^⊥ ⊆ ℝ^3
  let S : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := {w | dotProduct (V p_last) w = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by change dotProduct (V p_last) (x + y) = 0; rw [dotProduct_add, hx, hy, add_zero]
      smul_mem' := fun c {x} hx => by change dotProduct (V p_last) (c • x) = 0; rw [dotProduct_smul, hx, smul_zero] }
  -- Two linearly independent vectors in S: u₁ = cross3 (V p_last) (V i₀) (nonzero since nonpar!)
  -- and u₂ = cross3 (V p_last) u₁ (nonzero since u₁ ⊥ V p_last and V p_last ≠ 0!)
  let u₁_vec : Fin 3 → ℝ := cross3 (V p_last) (V i₀)
  have hu₁_mem : u₁_vec ∈ S := dotProduct_self_cross3_left (V p_last) (V i₀)
  have hu₁_pos : 0 < dotProduct u₁_vec u₁_vec := by
    rw [dotProduct_cross3_self]
    linarith [hV.nonpar p_last i₀ hi0_ne_last.symm]
  let u₂_vec : Fin 3 → ℝ := cross3 (V p_last) u₁_vec
  have hu₂_mem : u₂_vec ∈ S := dotProduct_self_cross3_left (V p_last) u₁_vec
  have hu₂_pos : 0 < dotProduct u₂_vec u₂_vec := by
    rw [dotProduct_cross3_self, hu₁_mem]
    have hp_pos := hV.row_norm_pos p_last
    nlinarith
  have hu12_orth : dotProduct u₁_vec u₂_vec = 0 := dotProduct_self_cross3_right (V p_last) u₁_vec
  let u₁ : ↥S := ⟨u₁_vec, hu₁_mem⟩
  let u₂ : ↥S := ⟨u₂_vec, hu₂_mem⟩
  have hindep : ∀ c₁ c₂ : ℝ, c₁ • u₁.1 + c₂ • u₂.1 = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hc
    have d1 := congrArg (dotProduct u₁_vec) hc
    have d2 := congrArg (dotProduct u₂_vec) hc
    simp only [u₁, u₂, dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul,
      hu12_orth, dotProduct_comm u₂_vec u₁_vec] at d1 d2
    exact ⟨by nlinarith, by nlinarith⟩
  -- Constraints on w ∈ S:
  -- 1) inl i (i : Fin r): ‖V i‖² ‖w‖² - (V i ⬝ w)² ≠ 0
  -- 2) inr (inl ⟨i, hi⟩) (i ≠ p_last): V i ⬝ w ≠ 0
  -- 3) inr (inr ⟨i, hi⟩) (i ≠ i₀): (cross3 (V i) (V i₀)) ⬝ w ≠ 0
  let Idx := Fin r ⊕ ({i : Fin r // i ≠ p_last} ⊕ {i : Fin r // i ≠ i₀})
  let f : Idx → ↥S → ℝ := fun idx w =>
    match idx with
    | Sum.inl i => dotProduct (V i) (V i) * dotProduct w.1 w.1 - (dotProduct (V i) w.1) ^ 2
    | Sum.inr (Sum.inl ⟨i, _⟩) => dotProduct (V i) w.1
    | Sum.inr (Sum.inr ⟨i, _⟩) => dotProduct (cross3 (V i) (V i₀)) w.1
  have coord_poly : ∀ a : Fin 3, IsLinePoly (fun w : ↥S => w.1 a) := fun a =>
    isLinePoly_linear { toFun := fun w : ↥S => w.1 a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have dot_poly : ∀ v : Fin 3 → ℝ, IsLinePoly (fun w : ↥S => dotProduct v w.1) := fun v =>
    isLinePoly_finset_sum Finset.univ fun a _ => (isLinePoly_const (v a)).mul (coord_poly a)
  have norm_poly : IsLinePoly (fun w : ↥S => dotProduct w.1 w.1) :=
    isLinePoly_finset_sum Finset.univ fun a _ => (coord_poly a).mul (coord_poly a)
  have hpoly : ∀ idx ∈ (Finset.univ : Finset Idx), IsLinePoly (f idx) := by
    rintro (i | (⟨i, _⟩ | ⟨i, _⟩)) _
    · dsimp [f]; simp_rw [sq]
      exact ((isLinePoly_const (dotProduct (V i) (V i))).mul norm_poly).sub
        ((dot_poly (V i)).mul (dot_poly (V i)))
    · exact dot_poly (V i)
    · exact dot_poly (cross3 (V i) (V i₀))
  have hCS_vec : ∀ (a b : Fin 3 → ℝ),
      let q := (dotProduct a a) • b - (dotProduct a b) • a
      dotProduct q q = dotProduct a a * (dotProduct a a * dotProduct b b - (dotProduct a b) ^ 2) := by
    intro a b q; dsimp [q]
    have hba : dotProduct b a = dotProduct a b := dotProduct_comm b a
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, hba, smul_eq_mul]; ring
  -- Helper: any vector v ∈ ℝ^3 not parallel to V p_last has nonvanishing dotProduct on S
  have hnot_orth_S : ∀ v : Fin 3 → ℝ,
      0 < dotProduct (V p_last) (V p_last) * dotProduct v v - (dotProduct (V p_last) v) ^ 2 →
      ∃ w : ↥S, dotProduct v w.1 ≠ 0 := by
    intro v hnp
    let q : Fin 3 → ℝ := (dotProduct (V p_last) (V p_last)) • v - (dotProduct (V p_last) v) • (V p_last)
    have hq_mem : q ∈ S := by
      change dotProduct (V p_last) q = 0
      simp only [q, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    refine ⟨⟨q, hq_mem⟩, ?_⟩
    have hid : dotProduct v q =
        dotProduct (V p_last) (V p_last) * dotProduct v v - (dotProduct (V p_last) v) ^ 2 := by
      simp only [q, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm v (V p_last)]; ring
    rw [hid]; exact hnp.ne'
  have hne : ∀ idx ∈ (Finset.univ : Finset Idx), ∃ w : ↥S, f idx w ≠ 0 := by
    rintro (i | (⟨i, hip⟩ | ⟨i, hi0⟩)) _
    · by_contra hall0
      push Not at hall0
      have h10 := hall0 u₁; have h20 := hall0 u₂
      dsimp [f] at h10 h20
      have hVi_pos := hV.row_norm_pos i
      have hz1 : (dotProduct (V i) (V i)) • u₁.1 - (dotProduct (V i) u₁.1) • (V i) = 0 := by
        have hid := hCS_vec (V i) u₁.1; rw [h10, mul_zero] at hid
        ext a
        have hle : (((dotProduct (V i) (V i)) • u₁.1 - (dotProduct (V i) u₁.1) • (V i)) a) ^ 2 ≤
            dotProduct ((dotProduct (V i) (V i)) • u₁.1 - (dotProduct (V i) u₁.1) • (V i))
              ((dotProduct (V i) (V i)) • u₁.1 - (dotProduct (V i) u₁.1) • (V i)) := by
          simp only [dotProduct, sq]
          exact Finset.single_le_sum (fun b _ => mul_self_nonneg _) (Finset.mem_univ a)
        exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hid) (sq_nonneg _))
      have hz2 : (dotProduct (V i) (V i)) • u₂.1 - (dotProduct (V i) u₂.1) • (V i) = 0 := by
        have hid := hCS_vec (V i) u₂.1; rw [h20, mul_zero] at hid
        ext a
        have hle : (((dotProduct (V i) (V i)) • u₂.1 - (dotProduct (V i) u₂.1) • (V i)) a) ^ 2 ≤
            dotProduct ((dotProduct (V i) (V i)) • u₂.1 - (dotProduct (V i) u₂.1) • (V i))
              ((dotProduct (V i) (V i)) • u₂.1 - (dotProduct (V i) u₂.1) • (V i)) := by
          simp only [dotProduct, sq]
          exact Finset.single_le_sum (fun b _ => mul_self_nonneg _) (Finset.mem_univ a)
        exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hid) (sq_nonneg _))
      have hu1_ne : dotProduct (V i) u₁.1 ≠ 0 := by
        intro hd0; rw [hd0, zero_smul, sub_zero] at hz1
        have hu0 : u₁.1 = 0 := (smul_eq_zero.mp hz1).resolve_left hVi_pos.ne'
        have := (hindep 1 0 (by simp [hu0])).1; norm_num at this
      have hcomb : (dotProduct (V i) u₂.1) • u₁.1 + (- dotProduct (V i) u₁.1) • u₂.1 = 0 := by
        have hsc : (dotProduct (V i) (V i)) •
            ((dotProduct (V i) u₂.1) • u₁.1 + (- dotProduct (V i) u₁.1) • u₂.1) = 0 := by
          ext a; have e1 := congrFun hz1 a; have e2 := congrFun hz2 a
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at e1 e2 ⊢
          linear_combination (dotProduct (V i) u₂.1) * e1 - (dotProduct (V i) u₁.1) * e2
        exact (smul_eq_zero.mp hsc).resolve_left hVi_pos.ne'
      exact hu1_ne (neg_eq_zero.mp (hindep _ _ hcomb).2)
    · exact hnot_orth_S (V i) (by linarith [hV.nonpar p_last i hip.symm])
    · let cvec := cross3 (V i) (V i₀)
      have hc_pos : 0 < dotProduct cvec cvec := by
        rw [dotProduct_cross3_self]; linarith [hV.nonpar i i₀ hi0]
      have hc_orth0 : dotProduct (V i₀) cvec = 0 := dotProduct_self_cross3_right (V i) (V i₀)
      -- cvec cannot be parallel to V p_last because V i₀ ⬝ cvec = 0 while V i₀ ⬝ V p_last ≠ 0!
      have hc_np : 0 < dotProduct (V p_last) (V p_last) * dotProduct cvec cvec -
          (dotProduct (V p_last) cvec) ^ 2 := by
        have hid := hCS_vec (V p_last) cvec
        have hnn : 0 ≤ dotProduct ((dotProduct (V p_last) (V p_last)) • cvec - (dotProduct (V p_last) cvec) • (V p_last))
            ((dotProduct (V p_last) (V p_last)) • cvec - (dotProduct (V p_last) cvec) • (V p_last)) :=
          Finset.sum_nonneg fun a _ => mul_self_nonneg _
        have hge : 0 ≤ dotProduct (V p_last) (V p_last) * dotProduct cvec cvec -
            (dotProduct (V p_last) cvec) ^ 2 := by
          have hp_pos := hV.row_norm_pos p_last; nlinarith
        refine lt_of_le_of_ne hge fun heq0 => ?_
        rw [← heq0, mul_zero] at hid
        have hq0 : (dotProduct (V p_last) (V p_last)) • cvec - (dotProduct (V p_last) cvec) • (V p_last) = 0 := by
          ext a
          have hle : (((dotProduct (V p_last) (V p_last)) • cvec - (dotProduct (V p_last) cvec) • (V p_last)) a) ^ 2 ≤
              dotProduct ((dotProduct (V p_last) (V p_last)) • cvec - (dotProduct (V p_last) cvec) • (V p_last))
                ((dotProduct (V p_last) (V p_last)) • cvec - (dotProduct (V p_last) cvec) • (V p_last)) := by
            simp only [dotProduct, sq]
            exact Finset.single_le_sum (fun b _ => mul_self_nonneg _) (Finset.mem_univ a)
          exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hid) (sq_nonneg _))
        have hd0 := congrArg (dotProduct (V i₀)) hq0
        simp only [dotProduct_sub, dotProduct_smul, dotProduct_zero, hc_orth0, mul_zero,
          zero_sub, smul_eq_mul, neg_eq_zero, mul_eq_zero] at hd0
        rcases hd0 with hdp0 | h0l
        · rw [hdp0, zero_smul, sub_zero] at hq0
          have hc0 : cvec = 0 := (smul_eq_zero.mp hq0).resolve_left (hV.row_norm_pos p_last).ne'
          simp [hc0] at hc_pos
        · exact hdot_0_last h0l
      exact hnot_orth_S cvec hc_np
  obtain ⟨w, hw⟩ := exists_forall_ne_zero_of_isLinePoly Finset.univ f hpoly hne
  have hw_nonpar : ∀ i : Fin r, (dotProduct (V i) w.1) ^ 2 < dotProduct (V i) (V i) * dotProduct w.1 w.1 := by
    intro i
    have hne_i := hw (Sum.inl i) (Finset.mem_univ _)
    dsimp [f] at hne_i
    have hid := hCS_vec (V i) w.1
    have hnn : 0 ≤ dotProduct ((dotProduct (V i) (V i)) • w.1 - (dotProduct (V i) w.1) • (V i))
        ((dotProduct (V i) (V i)) • w.1 - (dotProduct (V i) w.1) • (V i)) :=
      Finset.sum_nonneg fun a _ => mul_self_nonneg _
    have hVi_pos := hV.row_norm_pos i
    have hge : 0 ≤ dotProduct (V i) (V i) * dotProduct w.1 w.1 - (dotProduct (V i) w.1) ^ 2 := by nlinarith
    linarith [lt_of_le_of_ne hge (Ne.symm hne_i)]
  have hw_norm_pos : 0 < dotProduct w.1 w.1 := by
    have hp := hw_nonpar p_last
    have h0 : dotProduct (V p_last) w.1 = 0 := w.2
    have hVp := hV.row_norm_pos p_last
    rw [h0] at hp; nlinarith
  -- Final vertex z = cross3 (V i₀) w.1
  let z : Fin 3 → ℝ := cross3 (V i₀) w.1
  have hz_pos : 0 < dotProduct z z := by
    rw [dotProduct_cross3_self]; linarith [hw_nonpar i₀]
  have hz_orth_0 : dotProduct (V i₀) z = 0 := dotProduct_self_cross3_left (V i₀) w.1
  have hz_orth_w : dotProduct w.1 z = 0 := dotProduct_self_cross3_right (V i₀) w.1
  have hz_nz : ∀ i : Fin r, i ≠ i₀ → dotProduct (V i) z ≠ 0 := by
    intro i hi0
    have h1 := hw (Sum.inr (Sum.inr ⟨i, hi0⟩)) (Finset.mem_univ _)
    dsimp [f] at h1
    rw [show z = cross3 (V i₀) w.1 from rfl, dotProduct_cross3_assoc]
    exact h1
  have hz_nonpar_V : ∀ i : Fin r, (dotProduct (V i) z) ^ 2 < dotProduct (V i) (V i) * dotProduct z z := by
    intro i
    by_cases hi0 : i = i₀
    · subst hi0; rw [hz_orth_0]; nlinarith [hV.row_norm_pos i₀, hz_pos]
    · by_cases hi1 : i = i₁
      · subst hi1
        have hlag : dotProduct (V i₁) (V i₁) * dotProduct z z - (dotProduct (V i₁) z) ^ 2 =
            (dotProduct (V i₁) w.1) ^ 2 * dotProduct (V i₀) (V i₀) :=
          cross3_cross3_norm_orth (dotProduct_comm (V i₀) (V i₁) ▸ hdot_0_1)
        have hi1_ne_last : i₁ ≠ p_last := by
          simp [i₁, p_last, Fin.ext_iff]
        have hw1_ne : dotProduct (V i₁) w.1 ≠ 0 :=
          hw (Sum.inr (Sum.inl ⟨i₁, hi1_ne_last⟩)) (Finset.mem_univ _)
        have hpos1 : 0 < (dotProduct (V i₁) w.1) ^ 2 * dotProduct (V i₀) (V i₀) :=
          mul_pos (sq_pos_of_ne_zero hw1_ne) (hV.row_norm_pos i₀)
        linarith
      · -- For i ∉ {i₀, i₁}, ¬ (pathGraph r).Adj i₀ i, so V i₀ ⬝ V i ≠ 0 while V i₀ ⬝ z = 0!
        have hnadj : ¬ (SimpleGraph.pathGraph r).Adj i₀ i := by
          simp only [SimpleGraph.pathGraph_adj, i₀]
          intro hor
          rcases hor with hL | hR
          · exact hi1 (Fin.ext (by simp [i₁]; omega))
          · omega
        have hdot0i : dotProduct (V i₀) (V i) ≠ 0 := fun h0 =>
          hnadj ((hV.support i₀ i (Ne.symm hi0)).mp h0)
        have hid := hCS_vec z (V i)
        have hnn : 0 ≤ dotProduct ((dotProduct z z) • (V i) - (dotProduct z (V i)) • z)
            ((dotProduct z z) • (V i) - (dotProduct z (V i)) • z) :=
          Finset.sum_nonneg fun a _ => mul_self_nonneg _
        have hge : 0 ≤ dotProduct z z * dotProduct (V i) (V i) - (dotProduct z (V i)) ^ 2 := by nlinarith
        have hgt : 0 < dotProduct z z * dotProduct (V i) (V i) - (dotProduct z (V i)) ^ 2 := by
          refine lt_of_le_of_ne hge fun heq0 => ?_
          rw [← heq0, mul_zero] at hid
          have hq0 : (dotProduct z z) • (V i) - (dotProduct z (V i)) • z = 0 := by
            ext a
            have hle : (((dotProduct z z) • (V i) - (dotProduct z (V i)) • z) a) ^ 2 ≤
                dotProduct ((dotProduct z z) • (V i) - (dotProduct z (V i)) • z)
                  ((dotProduct z z) • (V i) - (dotProduct z (V i)) • z) := by
              simp only [dotProduct, sq]
              exact Finset.single_le_sum (fun b _ => mul_self_nonneg _) (Finset.mem_univ a)
            exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hid) (sq_nonneg _))
          have hd0 := congrArg (dotProduct (V i₀)) hq0
          simp only [dotProduct_sub, dotProduct_smul, dotProduct_zero, hz_orth_0, mul_zero,
            sub_zero, smul_eq_mul, mul_eq_zero] at hd0
          exact hdot0i (hd0.resolve_left hz_pos.ne')
        rw [dotProduct_comm (V i) z, mul_comm (dotProduct (V i) (V i))]
        linarith
  -- Assemble (k + 5) × 3 matrix M₃: 0..k+2 -> V, k+3 -> w.1, k+4 -> z
  let rowFn : Fin (k + 5) → (Fin 3 → ℝ) := fun a =>
    if hlt : a.1 < k + 3 then V ⟨a.1, hlt⟩
    else if a.1 = k + 3 then w.1
    else z
  let M₃ : Matrix (Fin (k + 5)) (Fin 3) ℝ := Matrix.of rowFn
  have hcyc_adj : ∀ a b : Fin (k + 5), a < b →
      ((SimpleGraph.cycleGraph (k + 5)).Adj a b ↔ (a.1 + 1 = b.1 ∨ (a.1 = 0 ∧ b.1 = k + 4))) := by
    intro a b hab
    rw [SimpleGraph.cycleGraph_adj']
    have ha_lt : a.1 < b.1 := hab
    have hb_bound : b.1 < k + 5 := b.2
    have hsub1 : (b - a).1 = b.1 - a.1 := Fin.coe_sub_iff_le.mpr ha_lt.le
    have hsub2 : (a - b).1 = k + 5 + a.1 - b.1 := Fin.coe_sub_iff_lt.mpr hab
    rw [hsub1, hsub2]
    omega
  have hM₃_lt : ∀ (a : Fin (k + 5)) (ha : a.1 < k + 3), M₃ a = V ⟨a.1, ha⟩ := fun a ha => by
    ext c; simp [M₃, rowFn, ha]
  have hM₃_eq : ∀ (a : Fin (k + 5)), a.1 = k + 3 → M₃ a = w.1 := fun a ha => by
    ext c; simp [M₃, rowFn, ha]
  have hM₃_gt : ∀ (a : Fin (k + 5)), a.1 = k + 4 → M₃ a = z := fun a ha => by
    have h1 : ¬ a.1 < k + 3 := by omega
    have h2 : ¬ a.1 = k + 3 := by omega
    ext c; simp [M₃, rowFn, h1, h2]
  have hcore3 : IsCoreGram (SimpleGraph.cycleGraph (k + 5)) M₃ := by
    have hsym_supp : ∀ a b : Fin (k + 5), a < b →
        (dotProduct (M₃ a) (M₃ b) = 0 ↔ (SimpleGraph.cycleGraph (k + 5)).Adj a b) ∧
        (dotProduct (M₃ a) (M₃ b)) ^ 2 < dotProduct (M₃ a) (M₃ a) * dotProduct (M₃ b) (M₃ b) := by
      intro a b hab
      rw [hcyc_adj a b hab]
      by_cases hb1 : b.1 < k + 3
      · have ha1 : a.1 < k + 3 := Nat.lt_trans hab hb1
        have hne_ab : (⟨a.1, ha1⟩ : Fin r) ≠ ⟨b.1, hb1⟩ := fun h =>
          hab.ne (Fin.ext (congrArg (@Fin.val r) h))
        rw [hM₃_lt a ha1, hM₃_lt b hb1]
        refine ⟨?_, hV.nonpar _ _ hne_ab⟩
        rw [hV.support _ _ hne_ab, SimpleGraph.pathGraph_adj]
        simp only
        omega
      · by_cases hb2 : b.1 = k + 3
        · have ha1 : a.1 < k + 3 := by omega
          rw [hM₃_lt a ha1, hM₃_eq b hb2]
          refine ⟨?_, hw_nonpar ⟨a.1, ha1⟩⟩
          by_cases ha_last : a.1 = k + 2
          · have hidx : (⟨a.1, ha1⟩ : Fin r) = p_last := Fin.ext ha_last
            rw [hidx]
            exact ⟨fun _ => Or.inl (by omega), fun _ => w.2⟩
          · have hne_last : (⟨a.1, ha1⟩ : Fin r) ≠ p_last := fun h =>
              ha_last (congrArg (@Fin.val r) h)
            have hnz : dotProduct (V ⟨a.1, ha1⟩) w.1 ≠ 0 :=
              hw (Sum.inr (Sum.inl ⟨⟨a.1, ha1⟩, hne_last⟩)) (Finset.mem_univ _)
            exact ⟨fun h0 => False.elim (hnz h0), fun hor => by omega⟩
        · have hb3 : b.1 = k + 4 := by omega
          rw [hM₃_gt b hb3]
          by_cases ha1 : a.1 < k + 3
          · rw [hM₃_lt a ha1]
            refine ⟨?_, hz_nonpar_V ⟨a.1, ha1⟩⟩
            by_cases ha0 : a.1 = 0
            · have hidx : (⟨a.1, ha1⟩ : Fin r) = i₀ := Fin.ext ha0
              rw [hidx]
              exact ⟨fun _ => Or.inr ⟨ha0, hb3⟩, fun _ => hz_orth_0⟩
            · have hne0 : (⟨a.1, ha1⟩ : Fin r) ≠ i₀ := fun h => ha0 (congrArg (@Fin.val r) h)
              have hnz := hz_nz ⟨a.1, ha1⟩ hne0
              exact ⟨fun h0 => False.elim (hnz h0), fun hor => by omega⟩
          · have ha2 : a.1 = k + 3 := by omega
            rw [hM₃_eq a ha2]
            refine ⟨⟨fun _ => Or.inl (by omega), fun _ => hz_orth_w⟩, ?_⟩
            rw [hz_orth_w]; nlinarith [hw_norm_pos, hz_pos]
    refine {
      row_norm_pos := fun a => by
        by_cases ha1 : a.1 < k + 3
        · rw [hM₃_lt a ha1]; exact hV.row_norm_pos _
        · by_cases ha2 : a.1 = k + 3
          · rw [hM₃_eq a ha2]; exact hw_norm_pos
          · have ha3 : a.1 = k + 4 := by omega
            rw [hM₃_gt a ha3]; exact hz_pos
      nonpar := fun a b hab => by
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact (hsym_supp a b hlt).2
        · exact False.elim (hab rfl)
        · rw [dotProduct_comm (M₃ a) (M₃ b), mul_comm (dotProduct (M₃ a) (M₃ a))]
          exact (hsym_supp b a hgt).2
      support := fun a b hab => by
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact (hsym_supp a b hlt).1
        · exact False.elim (hab rfl)
        · rw [dotProduct_comm (M₃ a) (M₃ b), (SimpleGraph.cycleGraph (k + 5)).adj_comm]
          exact (hsym_supp b a hgt).1
    }
  exact ⟨_, hcore3.padColZero⟩

lemma stressFree_of_cycleGraph {m r : ℕ} (hm : 3 ≤ m) {M : Matrix (Fin m) (Fin r) ℝ}
    (hM : IsCoreGram (SimpleGraph.cycleGraph m) M) :
    IsStressFree (SimpleGraph.cycleGraph m) M := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 3 := ⟨m - 3, by omega⟩
  intro X hXsymm hXdiag hXsupp hXM
  ext i j
  simp only [Matrix.zero_apply]
  have hdeg2 : ((SimpleGraph.cycleGraph (d + 3)).neighborFinset i).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact SimpleGraph.cycleGraph_degree_three_le
  rw [SimpleGraph.cycleGraph_neighborFinset] at hdeg2
  have hne_pm : (i - 1 : Fin (d + 3)) ≠ i + 1 := by
    intro heq
    rw [heq, Finset.pair_eq_singleton, Finset.card_singleton] at hdeg2
    omega
  have hzero_out : ∀ k : Fin (d + 3), k ∉ ({i - 1, i + 1} : Finset (Fin (d + 3))) → X i k = 0 := by
    intro k hk
    apply hXsupp i k
    rw [← SimpleGraph.mem_neighborFinset, SimpleGraph.cycleGraph_neighborFinset]
    exact hk
  have hcomb : X i (i - 1) • M (i - 1) + X i (i + 1) • M (i + 1) = 0 := by
    ext a
    have hrow := congrArg (fun Z => Z i a) hXM
    simp only [Matrix.mul_apply, Matrix.zero_apply] at hrow
    have hsub : ∑ k : Fin (d + 3), X i k * M k a =
        ∑ k ∈ ({i - 1, i + 1} : Finset (Fin (d + 3))), X i k * M k a :=
      (Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by rw [hzero_out k hk, zero_mul])).symm
    rw [hsub, Finset.sum_pair hne_pm] at hrow
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hrow
  have eq1 := congrArg (dotProduct (M (i - 1))) hcomb
  have eq2 := congrArg (dotProduct (M (i + 1))) hcomb
  simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul,
    dotProduct_comm (M (i + 1)) (M (i - 1))] at eq1 eq2
  have hnp := hM.nonpar (i - 1) (i + 1) hne_pm
  have hdet_pos : 0 < dotProduct (M (i - 1)) (M (i - 1)) * dotProduct (M (i + 1)) (M (i + 1)) -
      (dotProduct (M (i - 1)) (M (i + 1))) ^ 2 := by linarith
  have hx1_mul : (dotProduct (M (i - 1)) (M (i - 1)) * dotProduct (M (i + 1)) (M (i + 1)) -
      (dotProduct (M (i - 1)) (M (i + 1))) ^ 2) * X i (i - 1) = 0 := by
    linear_combination (dotProduct (M (i + 1)) (M (i + 1))) * eq1 -
      (dotProduct (M (i - 1)) (M (i + 1))) * eq2
  have hx2_mul : (dotProduct (M (i - 1)) (M (i - 1)) * dotProduct (M (i + 1)) (M (i + 1)) -
      (dotProduct (M (i - 1)) (M (i + 1))) ^ 2) * X i (i + 1) = 0 := by
    linear_combination (dotProduct (M (i - 1)) (M (i - 1))) * eq2 -
      (dotProduct (M (i - 1)) (M (i + 1))) * eq1
  have hx1 : X i (i - 1) = 0 := (mul_eq_zero.mp hx1_mul).resolve_left hdet_pos.ne'
  have hx2 : X i (i + 1) = 0 := (mul_eq_zero.mp hx2_mul).resolve_left hdet_pos.ne'
  by_cases hj : j ∈ ({i - 1, i + 1} : Finset (Fin (d + 3)))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact hx1
    · exact hx2
  · exact hzero_out j hj

lemma core_gram_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    ∃ M : Matrix (Fin m) (Fin 4) ℝ,
      IsCoreGram (SimpleGraph.cycleGraph m) M ∧ IsStressFree (SimpleGraph.cycleGraph m) M := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin m) (Fin 4) ℝ, IsCoreGram (SimpleGraph.cycleGraph m) M := by
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 3 := ⟨m - 3, by omega⟩
    rcases d with _ | _ | k
    · exact core_gram_cycleGraph_three
    · exact core_gram_cycleGraph_four
    · exact core_gram_cycleGraph_ge_five k
  exact ⟨M, hM, stressFree_of_cycleGraph hm hM⟩

/-! ### Unicyclic Connected Graphs (`core_gram_of_unicyclic_connected`) -/

lemma unicyclic_leaf_free_iso_cycleGraph {m : ℕ} (hm_pos : 0 < m) (U : SimpleGraph (Fin m))
    [DecidableRel U.Adj]
    (hconn : U.Connected) (hedges : U.edgeFinset.card = m) (hno1 : ∀ v : Fin m, U.degree v ≠ 1) :
    3 ≤ m ∧ ∃ σ : Fin m ≃ Fin m, ∀ i j : Fin m, U.Adj i j ↔ (SimpleGraph.cycleGraph m).Adj (σ i) (σ j) := by
  have hm3 : 3 ≤ m := by
    by_contra hlt
    have hsum := U.sum_degrees_eq_twice_card_edges
    rw [hedges] at hsum
    have hdeg_lt : ∀ v : Fin m, U.degree v < m := fun v => by simpa using U.degree_lt_card_verts v
    interval_cases m
    · simp at hsum
    · have h0 := hdeg_lt 0; have h1 := hdeg_lt 1
      simp [Fin.sum_univ_two] at hsum; omega
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hdeg_ge2 : ∀ v : Fin m, 2 ≤ U.degree v := by
    intro v
    have hpos : 0 < U.degree v := hconn.preconnected.degree_pos_of_nontrivial v
    have hne1 := hno1 v
    omega
  have hdeg2 : ∀ v : Fin m, U.degree v = 2 := by
    have hsum := U.sum_degrees_eq_twice_card_edges
    rw [hedges] at hsum
    have hsum2 : ∑ _v : Fin m, (2 : ℕ) = 2 * m := by simp [mul_comm]
    have hall := (Finset.sum_eq_sum_iff_of_le (fun v _ => hdeg_ge2 v)).mp (hsum.trans hsum2.symm).symm
    exact fun v => (hall v (Finset.mem_univ v)).symm
  have hnot_acyc : ¬ U.IsAcyclic := by
    intro hacyc
    have htree : U.IsTree := ⟨hconn, hacyc⟩
    have hcard := htree.card_edgeFinset
    rw [Fintype.card_fin, hedges] at hcard
    omega
  unfold SimpleGraph.IsAcyclic at hnot_acyc
  push Not at hnot_acyc
  obtain ⟨v₀, p, hp⟩ := hnot_acyc
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  obtain ⟨k, hk⟩ : ∃ k, p.length = k + 3 := ⟨p.length - 3, by omega⟩
  have hcont : (SimpleGraph.cycleGraph (k + 3)).IsContained U :=
    (SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < k + 3)).mpr ⟨v₀, p, hp, hk⟩
  rcases hcont with ⟨c⟩
  let f : Fin (k + 3) → Fin m := c.toHom
  have hf_inj : Function.Injective f := c.injective
  have hf_adj : ∀ a b : Fin (k + 3), (SimpleGraph.cycleGraph (k + 3)).Adj a b → U.Adj (f a) (f b) :=
    fun a b h => c.toHom.map_rel h
  -- Exact neighborhood of every f a in U
  have hnbhd : ∀ a : Fin (k + 3),
      U.neighborFinset (f a) = Finset.image f ((SimpleGraph.cycleGraph (k + 3)).neighborFinset a) := by
    intro a
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      rw [SimpleGraph.mem_neighborFinset] at hb ⊢
      exact hf_adj a b hb
    · rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 (f a),
          Finset.card_image_of_injective _ hf_inj,
          SimpleGraph.card_neighborFinset_eq_degree,
          SimpleGraph.cycleGraph_degree_three_le]
  -- Image of f is closed under U.Adj, hence equals Finset.univ by connectedness!
  have himg_closed : ∀ u w : Fin m, u ∈ Finset.univ.image f → U.Adj u w → w ∈ Finset.univ.image f := by
    intro u w hu hadj
    rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
    have hw_nb : w ∈ U.neighborFinset (f a) := (SimpleGraph.mem_neighborFinset U (f a) w).mpr hadj
    rw [hnbhd a] at hw_nb
    rcases Finset.mem_image.mp hw_nb with ⟨b, _, rfl⟩
    exact Finset.mem_image_of_mem f (Finset.mem_univ b)
  have hf_surj : Function.Surjective f := by
    intro w
    obtain ⟨walk⟩ := hconn (f 0) w
    have hmem : ∀ {x y : Fin m} (q : U.Walk x y), x ∈ Finset.univ.image f → y ∈ Finset.univ.image f := by
      intro x y q hx
      induction q with
      | nil => exact hx
      | @cons u₁ u₂ u₃ hadj tail ih => exact ih (himg_closed u₁ u₂ hx hadj)
    have hw_img := hmem walk (Finset.mem_image_of_mem f (Finset.mem_univ 0))
    rcases Finset.mem_image.mp hw_img with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  have hbij : Function.Bijective f := ⟨hf_inj, hf_surj⟩
  have hcard_eq : k + 3 = m := by
    have := Fintype.card_of_bijective hbij
    simpa using this
  subst hcard_eq
  let e : Fin (k + 3) ≃ Fin (k + 3) := Equiv.ofBijective f hbij
  refine ⟨hm3, e.symm, fun i j => ?_⟩
  have hi : f (e.symm i) = i := e.apply_symm_apply i
  have hj : f (e.symm j) = j := e.apply_symm_apply j
  conv_lhs => rw [← hi, ← hj]
  rw [← SimpleGraph.mem_neighborFinset, hnbhd (e.symm i), Finset.mem_image]
  constructor
  · rintro ⟨b, hb, hfb⟩
    have hb_eq : b = e.symm j := hf_inj hfb
    rw [← hb_eq]
    exact (SimpleGraph.mem_neighborFinset _ _ _).mp hb
  · intro hadj_c
    exact ⟨e.symm j, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_c, rfl⟩

lemma core_gram_of_unicyclic_connected :
    ∀ (m : ℕ), 0 < m → ∀ (U : SimpleGraph (Fin m)),
      U.Connected → Nat.card U.edgeSet = m →
      ∃ M : Matrix (Fin m) (Fin 4) ℝ, IsCoreGram U M ∧ IsStressFree U M := by
  intro m hm_pos
  induction m with
  | zero => omega
  | succ m' ih =>
    intro U hconn hedges_nat
    classical
    have hedges : U.edgeFinset.card = m' + 1 := by
      simpa [SimpleGraph.edgeFinset_card] using hedges_nat
    by_cases hex1 : ∃ z : Fin (m' + 1), U.degree z = 1
    · obtain ⟨z, hz_deg⟩ := hex1
      have hm'_pos : 0 < m' := by
        by_contra h0
        have hm0 : m' = 0 := by omega
        subst hm0
        have hlt := U.degree_lt_card_verts z
        rw [Fintype.card_fin] at hlt
        omega
      let σ : Equiv.Perm (Fin (m' + 1)) := Equiv.swap z (Fin.last m')
      let U₁ : SimpleGraph (Fin (m' + 1)) := SimpleGraph.comap σ.symm U
      let hU₁_iso : U₁ ≃g U :=
        { toEquiv := σ.symm
          map_rel_iff' := Iff.rfl }
      have hU₁_conn : U₁.Connected := hU₁_iso.symm.connected_iff.mp hconn
      have hlast_symm : σ.symm (Fin.last m') = z := by simp [σ]
      have hU₁_deg_last : U₁.degree (Fin.last m') = 1 := by
        have hd := hU₁_iso.degree_eq (Fin.last m')
        have hd' : U.degree (σ.symm (Fin.last m')) = U₁.degree (Fin.last m') := hd
        rw [← hd', hlast_symm, hz_deg]
      obtain ⟨p_full, hp_adj, hp_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hU₁_deg_last
      have hp_ne_last : p_full ≠ Fin.last m' := (U₁.ne_of_adj hp_adj).symm
      obtain ⟨p, rfl⟩ : ∃ p : Fin m', Fin.castSucc p = p_full :=
        Fin.exists_castSucc_eq.mpr hp_ne_last
      let U' : SimpleGraph (Fin m') := U₁.comap Fin.castSucc
      have hind_conn : (U₁.induce ({Fin.last m'}ᶜ : Set (Fin (m' + 1)))).Connected :=
        hU₁_conn.induce_compl_singleton_of_degree_eq_one hU₁_deg_last
      let eqv_sub : Fin m' ≃ ({Fin.last m'}ᶜ : Set (Fin (m' + 1))) :=
        { toFun := fun i => ⟨Fin.castSucc i, Set.mem_compl_singleton_iff.mpr (Fin.castSucc_ne_last i)⟩
          invFun := fun x =>
            have hx : x.1 ≠ Fin.last m' := Set.mem_compl_singleton_iff.mp x.2
            ⟨x.1.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.1.2) (fun h => hx (Fin.ext h))⟩
          left_inv := fun i => by ext; rfl
          right_inv := fun x => by ext; rfl }
      let iso_sub : U' ≃g U₁.induce ({Fin.last m'}ᶜ : Set (Fin (m' + 1))) :=
        { toEquiv := eqv_sub
          map_rel_iff' := Iff.rfl }
      have hU'_conn : U'.Connected := iso_sub.symm.connected_iff.mp hind_conn
      have hU₁_edges : U₁.edgeFinset.card = m' + 1 := by
        refine Eq.trans ?_ hedges
        exact Finset.card_bij (fun e _ => Sym2.map σ.symm e)
          (fun e he => by
            refine Sym2.ind (fun a b he' => ?_) e he
            simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he' ⊢
            exact he')
          (fun e₁ _ e₂ _ h => Sym2.map.injective σ.symm.injective h)
          (fun e he => ⟨Sym2.map σ e, by
            refine Sym2.ind (fun a b he' => ?_) e he
            simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.map_mk] at he' ⊢
            change U.Adj (σ.symm (σ a)) (σ.symm (σ b))
            simpa using he', by simp [Sym2.map_map]⟩)
      have hH_new : ∀ i : Fin m', U₁.Adj (Fin.castSucc i) (Fin.last m') ↔ i = p := by
        intro i
        constructor
        · intro hadj
          exact Fin.castSucc_injective m' (hp_uniq (Fin.castSucc i) hadj.symm)
        · rintro rfl; exact hp_adj.symm
      have hdeg_split : ∀ i : Fin m',
          U₁.degree (Fin.castSucc i) = U'.degree i + (if i = p then 1 else 0) := by
        intro i
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hnb : U₁.neighborFinset (Fin.castSucc i) =
            (U'.neighborFinset i).map ⟨Fin.castSucc, Fin.castSucc_injective m'⟩ ∪
            (if i = p then {Fin.last m'} else ∅) := by
          ext a
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          rcases fin_eq_castSucc_or_last a with ⟨j, rfl⟩ | rfl
          · have hnot_mem : Fin.castSucc j ∉
                (if i = p then ({Fin.last m'} : Finset (Fin (m' + 1))) else ∅) := by
              by_cases hip : i = p <;> simp [hip, Fin.castSucc_ne_last]
            simp [U', (Fin.castSucc_injective m').eq_iff, hnot_mem]
          · have hnot_ex : ¬ ∃ k : Fin m', U'.Adj i k ∧ Fin.castSucc k = Fin.last m' := by
              rintro ⟨k, _, hk⟩; exact Fin.castSucc_ne_last k hk
            simp only [hnot_ex, false_or, hH_new]
            by_cases hip : i = p <;> simp [hip]
        rw [hnb, Finset.card_union_of_disjoint]
        · simp only [Finset.card_map]
          by_cases hip : i = p <;> simp [hip]
        · rw [Finset.disjoint_left]
          intro a ha1 ha2
          rcases Finset.mem_map.mp ha1 with ⟨j, _, rfl⟩
          by_cases hip : i = p <;> simp [hip, Fin.castSucc_ne_last] at ha2
      have hU'_edges : Nat.card U'.edgeSet = m' := by
        rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
        have hs1 := U₁.sum_degrees_eq_twice_card_edges
        have hs2 := U'.sum_degrees_eq_twice_card_edges
        rw [hU₁_edges, Fin.sum_univ_castSucc, hU₁_deg_last] at hs1
        have hsum_deg : ∑ i : Fin m', U₁.degree (Fin.castSucc i) = (∑ i : Fin m', U'.degree i) + 1 := by
          simp_rw [hdeg_split]
          rw [Finset.sum_add_distrib]
          simp
        omega
      obtain ⟨M_old, hM_old, hsf_old⟩ := ih hm'_pos U' hU'_conn hU'_edges
      obtain ⟨M_new, hM_new, hsf_step⟩ := pendant_gram_step hM_old p (by omega : 3 ≤ 4)
        (fun i j => Iff.rfl) hH_new
      have hadj_iff : ∀ i j, U.Adj i j ↔ U₁.Adj (σ i) (σ j) := fun i j => by
        change U.Adj i j ↔ U.Adj (σ.symm (σ i)) (σ.symm (σ j)); simp
      exact ⟨_, hM_new.reindex σ hadj_iff, (hsf_step hsf_old).reindex σ hadj_iff⟩
    · push Not at hex1
      obtain ⟨hm3, τ, hτ⟩ := unicyclic_leaf_free_iso_cycleGraph (Nat.succ_pos m') U hconn hedges hex1
      obtain ⟨M_cyc, hM_cyc, hsf_cyc⟩ := core_gram_cycleGraph hm3
      exact ⟨_, hM_cyc.reindex τ hτ, hsf_cyc.reindex τ hτ⟩

/-! ### Disjoint Union of Core Gram Matrices (`disjoint_union_gram`) -/

lemma disjoint_union_gram {s₁ s₂ : ℕ} {H₁ : SimpleGraph (Fin s₁)} {H₂ : SimpleGraph (Fin s₂)}
    {H : SimpleGraph (Fin (s₁ + s₂))}
    {M₁ : Matrix (Fin s₁) (Fin 4) ℝ} {M₂ : Matrix (Fin s₂) (Fin 4) ℝ}
    (hM₁ : IsCoreGram H₁ M₁) (hM₂ : IsCoreGram H₂ M₂)
    (hsf₁ : IsStressFree H₁ M₁) (hsf₂ : IsStressFree H₂ M₂)
    (hH_11 : ∀ i j : Fin s₁, H.Adj (Fin.castAdd s₂ i) (Fin.castAdd s₂ j) ↔ H₁.Adj i j)
    (hH_22 : ∀ i j : Fin s₂, H.Adj (Fin.natAdd s₁ i) (Fin.natAdd s₁ j) ↔ H₂.Adj i j)
    (hH_12 : ∀ (i : Fin s₁) (j : Fin s₂), ¬ H.Adj (Fin.castAdd s₂ i) (Fin.natAdd s₁ j)) :
    ∃ M : Matrix (Fin (s₁ + s₂)) (Fin 4) ℝ, IsCoreGram H M ∧ IsStressFree H M := by
  classical
  -- Constraints on K ∈ skewSubmodule 4 using cayleyNum K.1:
  -- For each (i, j) ∈ Fin s₁ × Fin s₂:
  --   inl (i, j): dotProduct (M₁ i) (cayleyNum K.1 *ᵥ M₂ j) ≠ 0
  --   inr (i, j): ‖M₁ i‖² ‖cayleyNum K.1 *ᵥ M₂ j‖² - (M₁ i ⬝ (cayleyNum K.1 *ᵥ M₂ j))² ≠ 0
  let Idx := (Fin s₁ × Fin s₂) ⊕ (Fin s₁ × Fin s₂)
  let rotNum : ↥(skewSubmodule 4) → Fin s₂ → Fin 4 → ℝ := fun K j => cayleyNum K.1 *ᵥ M₂ j
  let f : Idx → ↥(skewSubmodule 4) → ℝ := fun idx K =>
    match idx with
    | Sum.inl (i, j) => dotProduct (M₁ i) (rotNum K j)
    | Sum.inr (i, j) =>
        dotProduct (M₁ i) (M₁ i) * dotProduct (rotNum K j) (rotNum K j) -
        (dotProduct (M₁ i) (rotNum K j)) ^ 2
  have rot_poly : ∀ (j : Fin s₂) (a : Fin 4), IsLinePoly (fun K : ↥(skewSubmodule 4) => rotNum K j a) := by
    intro j a
    simp only [rotNum, Matrix.mulVec, dotProduct]
    exact isLinePoly_finset_sum Finset.univ fun b _ =>
      (isLinePoly_cayleyNum_entry a b).mul (isLinePoly_const (M₂ j b))
  have dot_poly : ∀ (i : Fin s₁) (j : Fin s₂),
      IsLinePoly (fun K : ↥(skewSubmodule 4) => dotProduct (M₁ i) (rotNum K j)) := fun i j =>
    isLinePoly_finset_sum Finset.univ fun a _ =>
      (isLinePoly_const (M₁ i a)).mul (rot_poly j a)
  have hpoly : ∀ idx ∈ (Finset.univ : Finset Idx), IsLinePoly (f idx) := by
    rintro (⟨i, j⟩ | ⟨i, j⟩) _
    · exact dot_poly i j
    · dsimp [f]; simp_rw [sq]
      have hnorm : IsLinePoly (fun K : ↥(skewSubmodule 4) => dotProduct (rotNum K j) (rotNum K j)) :=
        isLinePoly_finset_sum Finset.univ fun a _ => (rot_poly j a).mul (rot_poly j a)
      exact ((isLinePoly_const (dotProduct (M₁ i) (M₁ i))).mul hnorm).sub
        ((dot_poly i j).mul (dot_poly i j))
  -- Relation between rotNum K j and cayley K.1 *ᵥ M₂ j
  have hrot_eq : ∀ (K : ↥(skewSubmodule 4)) (j : Fin s₂),
      cayley K.1 *ᵥ M₂ j = ((1 + K.1).det)⁻¹ • rotNum K j := fun K j => by
    simp [cayley_eq_cayleyNum, rotNum, Matrix.smul_mulVec]
  have hne : ∀ idx ∈ (Finset.univ : Finset Idx), ∃ K : ↥(skewSubmodule 4), f idx K ≠ 0 := by
    rintro (⟨i, j⟩ | ⟨i, j⟩) _
    · -- Map unit(M₂ j) to ± unit(M₁ i)
      let n₁ := Real.sqrt (dotProduct (M₁ i) (M₁ i))
      let n₂ := Real.sqrt (dotProduct (M₂ j) (M₂ j))
      have hn₁_pos : 0 < n₁ := Real.sqrt_pos.mpr (hM₁.row_norm_pos i)
      have hn₂_pos : 0 < n₂ := Real.sqrt_pos.mpr (hM₂.row_norm_pos j)
      let x : Fin 4 → ℝ := n₁⁻¹ • M₁ i
      let u : Fin 4 → ℝ := n₂⁻¹ • M₂ j
      have hx_unit : dotProduct x x = 1 := by
        simp only [x, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq : n₁ ^ 2 = dotProduct (M₁ i) (M₁ i) := Real.sq_sqrt (hM₁.row_norm_pos i).le
        rw [← hsq]; field_simp [hn₁_pos.ne']
      have hu_unit : dotProduct u u = 1 := by
        simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq : n₂ ^ 2 = dotProduct (M₂ j) (M₂ j) := Real.sq_sqrt (hM₂.row_norm_pos j).le
        rw [← hsq]; field_simp [hn₂_pos.ne']
      obtain ⟨K, s, hs, hKu, _⟩ := exists_cayley_pm_unit hu_unit hx_unit
      refine ⟨K, ?_⟩
      dsimp [f]
      intro h0
      have hcay_dot : dotProduct (M₁ i) (cayley K.1 *ᵥ M₂ j) = 0 := by
        rw [hrot_eq K j, dotProduct_smul, h0, smul_zero]
      have hMu : M₂ j = n₂ • u := by simp [u, smul_smul, mul_inv_cancel₀ hn₂_pos.ne']
      have hMx : M₁ i = n₁ • x := by simp [x, smul_smul, mul_inv_cancel₀ hn₁_pos.ne']
      rw [hMu, Matrix.mulVec_smul, hKu, hMx, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        hx_unit, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one] at hcay_dot
      rcases hs with rfl | rfl <;> nlinarith [mul_pos hn₁_pos hn₂_pos]
    · -- Map unit(M₂ j) to ± z where z ⊥ M₁ i is a unit vector in ℝ^4
      let v := M₁ i
      let e₀ : Fin 4 → ℝ := Pi.single 0 1
      let e₁ : Fin 4 → ℝ := Pi.single 1 1
      have he00 : dotProduct e₀ e₀ = 1 := by simp [e₀]
      have he11 : dotProduct e₁ e₁ = 1 := by simp [e₁]
      have he01 : dotProduct e₀ e₁ = 0 := by simp [e₀, e₁]
      have he10 : dotProduct e₁ e₀ = 0 := by simp [e₀, e₁]
      let z_raw : Fin 4 → ℝ :=
        if v 0 = 0 ∧ v 1 = 0 then e₀ else (- v 1) • e₀ + (v 0) • e₁
      have hz_orth : dotProduct v z_raw = 0 := by
        by_cases h01 : v 0 = 0 ∧ v 1 = 0
        · simp [z_raw, h01, e₀]
        · simp only [z_raw, h01, ↓reduceIte, e₀, e₁, dotProduct_add, dotProduct_smul,
            dotProduct_single, mul_one, smul_eq_mul]
          ring
      have hz_pos : 0 < dotProduct z_raw z_raw := by
        by_cases h01 : v 0 = 0 ∧ v 1 = 0
        · simp [z_raw, h01, he00]
        · simp only [z_raw, h01, ↓reduceIte, dotProduct_add, add_dotProduct,
            dotProduct_smul, smul_dotProduct, he00, he11, he01, he10, smul_eq_mul, mul_zero,
            add_zero, zero_add, mul_one]
          have hnot : ¬ (v 0 = 0 ∧ v 1 = 0) := h01
          by_cases hv0 : v 0 = 0
          · have hv1 : v 1 ≠ 0 := fun h1 => hnot ⟨hv0, h1⟩
            nlinarith [sq_pos_of_ne_zero hv1]
          · nlinarith [sq_pos_of_ne_zero hv0]
      let nz := Real.sqrt (dotProduct z_raw z_raw)
      have hnz_pos : 0 < nz := Real.sqrt_pos.mpr hz_pos
      let z : Fin 4 → ℝ := nz⁻¹ • z_raw
      have hz_unit : dotProduct z z = 1 := by
        simp only [z, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq : nz ^ 2 = dotProduct z_raw z_raw := Real.sq_sqrt hz_pos.le
        rw [← hsq]; field_simp [hnz_pos.ne']
      let n₂ := Real.sqrt (dotProduct (M₂ j) (M₂ j))
      have hn₂_pos : 0 < n₂ := Real.sqrt_pos.mpr (hM₂.row_norm_pos j)
      let u : Fin 4 → ℝ := n₂⁻¹ • M₂ j
      have hu_unit : dotProduct u u = 1 := by
        simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq : n₂ ^ 2 = dotProduct (M₂ j) (M₂ j) := Real.sq_sqrt (hM₂.row_norm_pos j).le
        rw [← hsq]; field_simp [hn₂_pos.ne']
      obtain ⟨K, s, _, hKu, _⟩ := exists_cayley_pm_unit hu_unit hz_unit
      refine ⟨K, ?_⟩
      dsimp [f]
      intro h0
      have hdet_ne : (1 + K.1).det ≠ 0 := det_one_add_skew_ne_zero K.2
      have hcay_orth : dotProduct v (cayley K.1 *ᵥ M₂ j) = 0 := by
        have hMu : M₂ j = n₂ • u := by simp [u, smul_smul, mul_inv_cancel₀ hn₂_pos.ne']
        rw [hMu, Matrix.mulVec_smul, hKu, dotProduct_smul, dotProduct_smul,
            show z = nz⁻¹ • z_raw from rfl, dotProduct_smul, hz_orth,
            smul_zero, smul_zero, smul_zero]
      have hrot_orth : dotProduct v (rotNum K j) = 0 := by
        rw [hrot_eq K j, dotProduct_smul, smul_eq_mul] at hcay_orth
        exact (mul_eq_zero.mp hcay_orth).resolve_left (inv_ne_zero hdet_ne)
      have hrot_pos : 0 < dotProduct (rotNum K j) (rotNum K j) := by
        have h1 : dotProduct (cayley K.1 *ᵥ M₂ j) (cayley K.1 *ᵥ M₂ j) = dotProduct (M₂ j) (M₂ j) :=
          dotProduct_cayley_mulVec K.2 (M₂ j) (M₂ j)
        rw [hrot_eq K j, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
        have hM2_pos := hM₂.row_norm_pos j
        have hdet2_pos : 0 < ((1 + K.1).det)⁻¹ * ((1 + K.1).det)⁻¹ :=
          mul_self_pos.mpr (inv_ne_zero hdet_ne)
        nlinarith
      rw [hrot_orth] at h0
      nlinarith [hM₁.row_norm_pos i, hrot_pos]
  obtain ⟨K, hK⟩ := exists_forall_ne_zero_of_isLinePoly Finset.univ f hpoly hne
  have hdet_ne : (1 + K.1).det ≠ 0 := det_one_add_skew_ne_zero K.2
  let R := cayley K.1
  let M : Matrix (Fin (s₁ + s₂)) (Fin 4) ℝ :=
    Matrix.of (Fin.addCases (fun i => M₁ i) (fun j => R *ᵥ M₂ j))
  have hM_1 : ∀ i : Fin s₁, M (Fin.castAdd s₂ i) = M₁ i := fun i => by ext a; simp [M]
  have hM_2 : ∀ j : Fin s₂, M (Fin.natAdd s₁ j) = R *ᵥ M₂ j := fun j => by ext a; simp [M]
  have hcross_nz : ∀ (i : Fin s₁) (j : Fin s₂), dotProduct (M₁ i) (R *ᵥ M₂ j) ≠ 0 := by
    intro i j
    have h1 := hK (Sum.inl (i, j)) (Finset.mem_univ _)
    dsimp [f] at h1
    rw [show R *ᵥ M₂ j = ((1 + K.1).det)⁻¹ • rotNum K j from hrot_eq K j,
        dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hdet_ne) h1
  have hcross_np : ∀ (i : Fin s₁) (j : Fin s₂),
      (dotProduct (M₁ i) (R *ᵥ M₂ j)) ^ 2 <
      dotProduct (M₁ i) (M₁ i) * dotProduct (R *ᵥ M₂ j) (R *ᵥ M₂ j) := by
    intro i j
    have h1 := hK (Sum.inr (i, j)) (Finset.mem_univ _)
    dsimp [f] at h1
    have hCS_vec : ∀ (a b : Fin 4 → ℝ),
        let q := (dotProduct a a) • b - (dotProduct a b) • a
        dotProduct q q = dotProduct a a * (dotProduct a a * dotProduct b b - (dotProduct a b) ^ 2) := by
      intro a b q; dsimp [q]
      have hba : dotProduct b a = dotProduct a b := dotProduct_comm b a
      simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, hba, smul_eq_mul]; ring
    have hid := hCS_vec (M₁ i) (rotNum K j)
    have hnn : 0 ≤ dotProduct ((dotProduct (M₁ i) (M₁ i)) • rotNum K j - (dotProduct (M₁ i) (rotNum K j)) • M₁ i)
        ((dotProduct (M₁ i) (M₁ i)) • rotNum K j - (dotProduct (M₁ i) (rotNum K j)) • M₁ i) :=
      Finset.sum_nonneg fun a _ => mul_self_nonneg _
    have hM1_pos := hM₁.row_norm_pos i
    have hge : 0 ≤ dotProduct (M₁ i) (M₁ i) * dotProduct (rotNum K j) (rotNum K j) -
        (dotProduct (M₁ i) (rotNum K j)) ^ 2 := by nlinarith
    have hgt : 0 < dotProduct (M₁ i) (M₁ i) * dotProduct (rotNum K j) (rotNum K j) -
        (dotProduct (M₁ i) (rotNum K j)) ^ 2 := lt_of_le_of_ne hge (Ne.symm h1)
    have hscale : dotProduct (M₁ i) (M₁ i) * dotProduct (R *ᵥ M₂ j) (R *ᵥ M₂ j) -
        (dotProduct (M₁ i) (R *ᵥ M₂ j)) ^ 2 =
        (((1 + K.1).det)⁻¹) ^ 2 *
          (dotProduct (M₁ i) (M₁ i) * dotProduct (rotNum K j) (rotNum K j) -
            (dotProduct (M₁ i) (rotNum K j)) ^ 2) := by
      rw [show R *ᵥ M₂ j = ((1 + K.1).det)⁻¹ • rotNum K j from hrot_eq K j,
          dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    have hpos_sc : 0 < (((1 + K.1).det)⁻¹) ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hdet_ne)
    nlinarith
  refine ⟨M, {
    row_norm_pos := fun a => by
      rcases fin_eq_castAdd_or_natAdd a with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [hM_1]; exact hM₁.row_norm_pos i
      · rw [hM_2, dotProduct_cayley_mulVec K.2]; exact hM₂.row_norm_pos j
    nonpar := fun a b hab => by
      rcases fin_eq_castAdd_or_natAdd a with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases fin_eq_castAdd_or_natAdd b with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [hM_1, hM_1]; exact hM₁.nonpar i j (fun h => hab (congrArg (Fin.castAdd s₂) h))
      · rw [hM_1, hM_2]; exact hcross_np i j
      · rw [hM_2, hM_1, dotProduct_comm (R *ᵥ M₂ i) (M₁ j), mul_comm (dotProduct (R *ᵥ M₂ i) _)]
        exact hcross_np j i
      · rw [hM_2, hM_2, dotProduct_cayley_mulVec K.2, dotProduct_cayley_mulVec K.2,
            dotProduct_cayley_mulVec K.2]
        exact hM₂.nonpar i j (fun h => hab (congrArg (Fin.natAdd s₁) h))
    support := fun a b hab => by
      rcases fin_eq_castAdd_or_natAdd a with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases fin_eq_castAdd_or_natAdd b with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [hM_1, hM_1, hH_11]; exact hM₁.support i j (fun h => hab (congrArg (Fin.castAdd s₂) h))
      · rw [hM_1, hM_2]
        exact ⟨fun h0 => False.elim (hcross_nz i j h0), fun hadj => False.elim (hH_12 i j hadj)⟩
      · rw [hM_2, hM_1, dotProduct_comm (R *ᵥ M₂ i) (M₁ j), H.adj_comm]
        exact ⟨fun h0 => False.elim (hcross_nz j i h0), fun hadj => False.elim (hH_12 j i hadj)⟩
      · rw [hM_2, hM_2, dotProduct_cayley_mulVec K.2, hH_22]
        exact hM₂.support i j (fun h => hab (congrArg (Fin.natAdd s₁) h))
  }, ?_⟩
  -- Stress-freeness of disjoint union!
  intro X hXsymm hXdiag hXsupp hXM
  have hX_12 : ∀ (i : Fin s₁) (j : Fin s₂), X (Fin.castAdd s₂ i) (Fin.natAdd s₁ j) = 0 :=
    fun i j => hXsupp _ _ (hH_12 i j)
  have hX_21 : ∀ (j : Fin s₂) (i : Fin s₁), X (Fin.natAdd s₁ j) (Fin.castAdd s₂ i) = 0 :=
    fun j i => hXsupp _ _ (fun h => hH_12 i j h.symm)
  let X₁ : Matrix (Fin s₁) (Fin s₁) ℝ := Matrix.of fun i i' => X (Fin.castAdd s₂ i) (Fin.castAdd s₂ i')
  let X₂ : Matrix (Fin s₂) (Fin s₂) ℝ := Matrix.of fun j j' => X (Fin.natAdd s₁ j) (Fin.natAdd s₁ j')
  have hX₁_0 : X₁ = 0 := by
    refine hsf₁ X₁
      (by ext i i'; exact congrArg (fun Z => Z (Fin.castAdd s₂ i) (Fin.castAdd s₂ i')) hXsymm)
      (fun i => hXdiag (Fin.castAdd s₂ i))
      (fun i i' hn => hXsupp _ _ (by rwa [hH_11])) ?_
    ext i a
    have heq := congrArg (fun Z => Z (Fin.castAdd s₂ i) a) hXM
    simp only [Matrix.mul_apply, Fin.sum_univ_add, hX_12 i, zero_mul, Finset.sum_const_zero,
      add_zero, Matrix.zero_apply] at heq
    have h1 : ∑ k : Fin s₁, X (Fin.castAdd s₂ i) (Fin.castAdd s₂ k) * M₁ k a = 0 := by
      simpa [hM_1] using heq
    exact h1
  have hX₂_0 : X₂ = 0 := by
    refine hsf₂ X₂
      (by ext j j'; exact congrArg (fun Z => Z (Fin.natAdd s₁ j) (Fin.natAdd s₁ j')) hXsymm)
      (fun j => hXdiag (Fin.natAdd s₁ j))
      (fun j j' hn => hXsupp _ _ (by rwa [hH_22])) ?_
    have hX₂_rot : X₂ * (M₂ * Rᵀ) = 0 := by
      ext j a
      have heq := congrArg (fun Z => Z (Fin.natAdd s₁ j) a) hXM
      simp only [Matrix.mul_apply, Fin.sum_univ_add, hX_21 j, zero_mul, Finset.sum_const_zero,
        zero_add, Matrix.zero_apply] at heq
      have h2_row : ∀ k : Fin s₂, M (Fin.natAdd s₁ k) a = (M₂ * Rᵀ) k a := fun k => by
        rw [hM_2 k]
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
      simpa [X₂, Matrix.mul_apply, h2_row] using heq
    have hmul_R := congrArg (· * R) hX₂_rot
    rw [Matrix.zero_mul, Matrix.mul_assoc, Matrix.mul_assoc, (cayley_orthogonal K.2).1, Matrix.mul_one] at hmul_R
    exact hmul_R
  ext a b
  rcases fin_eq_castAdd_or_natAdd a with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
  rcases fin_eq_castAdd_or_natAdd b with ⟨i', rfl⟩ | ⟨j', rfl⟩
  · exact congrArg (fun Z => Z i i') hX₁_0
  · simp [hX_12 i j']
  · simp [hX_21 j i']
  · exact congrArg (fun Z => Z j j') hX₂_0

/-! ### One-Edge Column Lift & Multi-Edge Lift -/

lemma IsStressFree.scaleRows {s r : ℕ} {F : SimpleGraph (Fin s)} {M : Matrix (Fin s) (Fin r) ℝ}
    (hsf : IsStressFree F M) {c : Fin s → ℝ} (hc : ∀ i, c i ≠ 0) :
    IsStressFree F (Matrix.of fun i a => c i * M i a) := by
  intro X hXsymm hXdiag hXsupp hXM'
  let Y : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i j => c i * X i j * c j
  have hYsymm : Y.IsSymm := by
    ext i j
    have hs : X j i = X i j := congrArg (fun Z => Z i j) hXsymm
    simp only [Y, Matrix.transpose_apply, Matrix.of_apply, hs]; ring
  have hYdiag : ∀ i, Y i i = 0 := fun i => by simp [Y, hXdiag i]
  have hYsupp : ∀ i j, ¬ F.Adj i j → Y i j = 0 := fun i j hn => by simp [Y, hXsupp i j hn]
  have hYM : Y * M = 0 := by
    ext i a
    have heq := congrArg (fun Z => Z i a) hXM'
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply] at heq ⊢
    calc ∑ j : Fin s, Y i j * M j a
        = c i * ∑ j : Fin s, X i j * (c j * M j a) := by
            simp only [Y, Matrix.of_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [heq, mul_zero]
  have hY0 := hsf Y hYsymm hYdiag hYsupp hYM
  ext i j
  have hij := congrArg (fun Z => Z i j) hY0
  simp only [Y, Matrix.of_apply, Matrix.zero_apply] at hij
  have h1 : c i * X i j = 0 := (mul_eq_zero.mp hij).resolve_right (hc j)
  exact (mul_eq_zero.mp h1).resolve_left (hc i)

lemma IsCoreGram.normalizeRows {s r : ℕ} {F : SimpleGraph (Fin s)} {M : Matrix (Fin s) (Fin r) ℝ}
    (hM : IsCoreGram F M) :
    ∃ M' : Matrix (Fin s) (Fin r) ℝ,
      IsCoreGram F M' ∧ (∀ i : Fin s, dotProduct (M' i) (M' i) = 1) ∧
      (IsStressFree F M → IsStressFree F M') := by
  let c : Fin s → ℝ := fun i => (Real.sqrt (dotProduct (M i) (M i)))⁻¹
  have hc_pos : ∀ i : Fin s, 0 < c i := fun i =>
    inv_pos.mpr (Real.sqrt_pos.mpr (hM.row_norm_pos i))
  let M' : Matrix (Fin s) (Fin r) ℝ := Matrix.of fun i a => c i * M i a
  have hdot : ∀ i j : Fin s, dotProduct (M' i) (M' j) = c i * c j * dotProduct (M i) (M j) := by
    intro i j
    simp only [M', dotProduct, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hunit : ∀ i : Fin s, dotProduct (M' i) (M' i) = 1 := by
    intro i
    rw [hdot i i]
    have hsq : Real.sqrt (dotProduct (M i) (M i)) ^ 2 = dotProduct (M i) (M i) :=
      Real.sq_sqrt (hM.row_norm_pos i).le
    dsimp [c]
    have hne : Real.sqrt (dotProduct (M i) (M i)) ≠ 0 := (Real.sqrt_pos.mpr (hM.row_norm_pos i)).ne'
    field_simp [hne]
    linarith
  refine ⟨M', {
    row_norm_pos := fun i => by rw [hunit i]; exact zero_lt_one
    nonpar := fun i j hij => by
      rw [hdot i j, hunit i, hunit j, mul_one]
      have hsq_ij : (c i * c j * dotProduct (M i) (M j)) ^ 2 =
          (c i) ^ 2 * (c j) ^ 2 * (dotProduct (M i) (M j)) ^ 2 := by ring
      have hci2 : (c i) ^ 2 * dotProduct (M i) (M i) = 1 := by
        have hu := hunit i; rw [hdot i i] at hu; linarith
      have hcj2 : (c j) ^ 2 * dotProduct (M j) (M j) = 1 := by
        have hu := hunit j; rw [hdot j j] at hu; linarith
      have hprod1 : (c i) ^ 2 * (c j) ^ 2 * (dotProduct (M i) (M i) * dotProduct (M j) (M j)) = 1 := by
        calc (c i) ^ 2 * (c j) ^ 2 * (dotProduct (M i) (M i) * dotProduct (M j) (M j))
            = ((c i) ^ 2 * dotProduct (M i) (M i)) * ((c j) ^ 2 * dotProduct (M j) (M j)) := by ring
          _ = 1 := by rw [hci2, hcj2, mul_one]
      have hc2_pos : 0 < (c i) ^ 2 * (c j) ^ 2 :=
        mul_pos (sq_pos_of_pos (hc_pos i)) (sq_pos_of_pos (hc_pos j))
      nlinarith [hM.nonpar i j hij]
    support := fun i j hij => by
      rw [hdot i j, mul_eq_zero, mul_eq_zero]
      simp [(hc_pos i).ne', (hc_pos j).ne', hM.support i j hij]
  }, hunit, fun hsf => hsf.scaleRows fun i => (hc_pos i).ne'⟩

lemma one_edge_lift_gram {s r : ℕ} {H : SimpleGraph (Fin s)} {M : Matrix (Fin s) (Fin r) ℝ}
    (hM : IsCoreGram H M) (hsf : IsStressFree H M) {u v : Fin s} (huv : u ≠ v) (hnadj : ¬ H.Adj u v) :
    ∃ B : Matrix (Fin s) (Fin (r + 1)) ℝ,
      IsCoreGram (H ⊔ SimpleGraph.edge u v) B ∧ IsStressFree (H ⊔ SimpleGraph.edge u v) B := by
  classical
  obtain ⟨M', hM', hunit, hsf_imp⟩ := hM.normalizeRows
  have hsf' : IsStressFree H M' := hsf_imp hsf
  let γ : ℝ := dotProduct (M' u) (M' v)
  have hγ_ne : γ ≠ 0 := fun h0 => hnadj ((hM'.support u v huv).mp h0)
  have hγ_lt1 : γ ^ 2 < 1 := by
    have hnp := hM'.nonpar u v huv
    rw [hunit u, hunit v, mul_one] at hnp
    exact hnp
  let extra : Fin s → ℝ := fun i => if i = u then 1 else if i = v then -γ else 0
  let B : Matrix (Fin s) (Fin (r + 1)) ℝ :=
    Matrix.of fun i => Fin.lastCases (extra i) (M' i)
  have hdot : ∀ i j : Fin s,
      dotProduct (B i) (B j) = dotProduct (M' i) (M' j) + extra i * extra j := fun i j => by
    simp [B, dotProduct, Fin.sum_univ_castSucc]
  have hextra_u : extra u = 1 := by simp [extra]
  have hextra_v : extra v = -γ := by simp [extra, huv.symm]
  have hextra_o : ∀ w : Fin s, w ≠ u → w ≠ v → extra w = 0 := fun w hwu hwv => by
    simp [extra, hwu, hwv]
  refine ⟨B, {
    row_norm_pos := fun i => by
      rw [hdot i i, hunit i]
      nlinarith [mul_self_nonneg (extra i)]
    nonpar := fun i j hij => by
      rw [hdot i j, hdot i i, hdot j j, hunit i, hunit j]
      by_cases hiu : i = u
      · subst hiu
        by_cases hjv : j = v
        · subst hjv
          rw [hextra_u, hextra_v]
          change (γ + 1 * -γ) ^ 2 < (1 + 1 * 1) * (1 + -γ * -γ)
          nlinarith [sq_nonneg γ]
        · rw [hextra_u, hextra_o j hij.symm hjv]
          have hnp := hM'.nonpar i j hij
          rw [hunit i, hunit j] at hnp
          nlinarith
      · by_cases hiv : i = v
        · subst hiv
          by_cases hju : j = u
          · subst hju
            rw [hextra_v, hextra_u, dotProduct_comm (M' i) (M' j)]
            change (γ + -γ * 1) ^ 2 < (1 + -γ * -γ) * (1 + 1 * 1)
            nlinarith [sq_nonneg γ]
          · rw [hextra_v, hextra_o j hju hij.symm]
            have hnp := hM'.nonpar i j hij
            rw [hunit i, hunit j] at hnp
            nlinarith
        · rw [hextra_o i hiu hiv]
          have hnp := hM'.nonpar i j hij
          rw [hunit i, hunit j] at hnp
          nlinarith [mul_self_nonneg (extra j)]
    support := fun i j hij => by
      rw [hdot i j, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      by_cases hpair : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
      · rcases hpair with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · rw [hi, hj, hextra_u, hextra_v]
          change γ + 1 * -γ = 0 ↔ _
          exact ⟨fun _ => Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩, fun _ => by ring⟩
        · rw [hi, hj, hextra_v, hextra_u, dotProduct_comm (M' v) (M' u)]
          change γ + -γ * 1 = 0 ↔ _
          exact ⟨fun _ => Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩, fun _ => by ring⟩
      · have hex0 : extra i * extra j = 0 := by
          by_cases hiu : i = u
          · subst hiu
            have hjv : j ≠ v := fun h => hpair (Or.inl ⟨rfl, h⟩)
            rw [hextra_o j hij.symm hjv, mul_zero]
          · by_cases hiv : i = v
            · subst hiv
              have hju : j ≠ u := fun h => hpair (Or.inr ⟨rfl, h⟩)
              rw [hextra_o j hju hij.symm, mul_zero]
            · rw [hextra_o i hiu hiv, zero_mul]
        rw [hex0, add_zero, hM'.support i j hij]
        exact ⟨fun h => Or.inl h, fun h => h.resolve_right fun hr => hpair hr.1⟩
  }, ?_⟩
  -- Stress-freeness of one-edge lift!
  intro X hXsymm hXdiag hXsupp hXB
  have hlast_eq : (X * B) u (Fin.last r) = 0 := by rw [hXB]; rfl
  simp only [Matrix.mul_apply, B, Matrix.of_apply, Fin.lastCases_last] at hlast_eq
  have hsum_uv : ∑ k : Fin s, X u k * extra k = X u u * extra u + X u v * extra v := by
    have hsub : ∑ k : Fin s, X u k * extra k = ∑ k ∈ ({u, v} : Finset (Fin s)), X u k * extra k := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hextra_o k hk.1 hk.2, mul_zero]
    rw [hsub, Finset.sum_pair huv]
  rw [hsum_uv, hXdiag u, zero_mul, zero_add, hextra_v] at hlast_eq
  have hXuv : X u v = 0 := by
    have : X u v * γ = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hγ_ne
  have hXvu : X v u = 0 := by
    have hsym : X v u = X u v := congrArg (fun Z => Z u v) hXsymm
    rw [hsym, hXuv]
  have hX_suppH : ∀ i j : Fin s, ¬ H.Adj i j → X i j = 0 := by
    intro i j hnH
    by_cases hpair : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hXuv
      · exact hXvu
    · exact hXsupp i j (by simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hnH, hpair])
  have hXM' : X * M' = 0 := by
    ext i a
    have heq := congrArg (fun Z => Z i (Fin.castSucc a)) hXB
    simpa [Matrix.mul_apply, B] using heq
  exact hsf' X hXsymm hXdiag hX_suppH hXM'

lemma edge_le_of_adj {V : Type*} {F : SimpleGraph V} {u v : V} (h : F.Adj u v) :
    SimpleGraph.edge u v ≤ F := by
  intro a b hab
  rw [SimpleGraph.edge_adj] at hab
  rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.symm

lemma lift_many_edges {s : ℕ} :
    ∀ (k : ℕ) {U F : SimpleGraph (Fin s)}
      {r : ℕ} {M : Matrix (Fin s) (Fin r) ℝ},
      U ≤ F → Nat.card U.edgeSet + k = Nat.card F.edgeSet → IsCoreGram U M → IsStressFree U M →
      ∃ B : Matrix (Fin s) (Fin (r + k)) ℝ, IsCoreGram F B ∧ IsStressFree F B := by
  intro k
  induction k with
  | zero =>
    intro U F r M hle hcard hM hsf
    classical
    have hcard_fin : U.edgeFinset.card = F.edgeFinset.card := by
      have h1 : Nat.card U.edgeSet = U.edgeFinset.card := by simp [SimpleGraph.edgeFinset_card]
      have h2 : Nat.card F.edgeSet = F.edgeFinset.card := by simp [SimpleGraph.edgeFinset_card]
      omega
    have heq_edges : U.edgeFinset = F.edgeFinset :=
      Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hle) (by omega)
    have hUF : U = F := by
      ext i j
      rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeSet,
          ← SimpleGraph.mem_edgeFinset, ← SimpleGraph.mem_edgeFinset, heq_edges]
    subst hUF
    exact ⟨M, hM, hsf⟩
  | succ k ih =>
    intro U F r M hle hcard hM hsf
    classical
    have hU_c : Nat.card U.edgeSet = U.edgeFinset.card := by simp [SimpleGraph.edgeFinset_card]
    have hF_c : Nat.card F.edgeSet = F.edgeFinset.card := by simp [SimpleGraph.edgeFinset_card]
    have hssub : U.edgeFinset ⊂ F.edgeFinset :=
      Finset.ssubset_iff_subset_ne.mpr ⟨SimpleGraph.edgeFinset_mono hle,
        fun heq => by rw [hU_c, hF_c, heq] at hcard; omega⟩
    obtain ⟨e, heF, heU⟩ := Finset.exists_of_ssubset hssub
    refine Sym2.ind (fun u v heF heU => ?_) e heF heU
    have hadjF : F.Adj u v := SimpleGraph.mem_edgeFinset.mp heF
    have hnadjU : ¬ U.Adj u v := fun h => heU (SimpleGraph.mem_edgeFinset.mpr h)
    have huv : u ≠ v := F.ne_of_adj hadjF
    obtain ⟨M₁, hM₁, hsf₁⟩ := one_edge_lift_gram hM hsf huv hnadjU
    let U₁ := U ⊔ SimpleGraph.edge u v
    have hle₁ : U₁ ≤ F := sup_le hle (edge_le_of_adj hadjF)
    have hU₁_edges : U₁.edgeFinset = insert s(u, v) U.edgeFinset := by
      ext x
      refine Sym2.ind (fun a b => ?_) x
      simp only [U₁, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj,
        SimpleGraph.edge_adj, Finset.mem_insert, Sym2.eq_iff]
      constructor
      · rintro (hU | ⟨hpair, _⟩)
        · exact Or.inr hU
        · exact Or.inl hpair
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hU)
        · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
        · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩
        · exact Or.inl hU
    have hcard₁ : Nat.card U₁.edgeSet + k = Nat.card F.edgeSet := by
      have hU₁_c : Nat.card U₁.edgeSet = U₁.edgeFinset.card := by simp [SimpleGraph.edgeFinset_card]
      rw [hU₁_c, hU₁_edges, Finset.card_insert_of_notMem heU]
      omega
    obtain ⟨B, hB, hsfB⟩ := ih hle₁ hcard₁ hM₁ hsf₁
    have hrk : r + 1 + k = r + (k + 1) := by omega
    exact ⟨B.submatrix id (finCongr hrk).symm, hB.castCols hrk, hsfB.castCols hrk⟩

/-! ### Spanning Unicyclic Forest & Column Compression -/

lemma exists_spanning_unicyclic_forest :
    ∀ (s : ℕ), 0 < s → ∀ (F : SimpleGraph (Fin s)) [DecidableRel F.Adj],
      (∀ v : Fin s, 2 ≤ F.degree v) →
      ∃ (U : SimpleGraph (Fin s)) (M₀ : Matrix (Fin s) (Fin 4) ℝ),
        U ≤ F ∧ Nat.card U.edgeSet = s ∧ IsCoreGram U M₀ ∧ IsStressFree U M₀ := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro hs_pos F _ hdeg
    classical
    by_cases hconn : F.Connected
    · obtain ⟨T, hTF, hT_tree⟩ := hconn.exists_isTree_le
      have hT_card : T.edgeFinset.card + 1 = s := by
        simpa using hT_tree.card_edgeFinset
      have hF_ge_s : s ≤ F.edgeFinset.card := by
        have hsum := F.sum_degrees_eq_twice_card_edges
        have hle : 2 * s ≤ ∑ v : Fin s, F.degree v := by
          calc 2 * s = ∑ _v : Fin s, 2 := by simp [mul_comm]
            _ ≤ ∑ v : Fin s, F.degree v := Finset.sum_le_sum fun v _ => hdeg v
        omega
      have hssub : T.edgeFinset ⊂ F.edgeFinset :=
        Finset.ssubset_iff_subset_ne.mpr ⟨SimpleGraph.edgeFinset_mono hTF,
          fun heq => by rw [heq] at hT_card; omega⟩
      obtain ⟨e, heF, heT⟩ := Finset.exists_of_ssubset hssub
      refine Sym2.ind (fun x₀ y₀ heF heT => ?_) e heF heT
      have hadjF : F.Adj x₀ y₀ := SimpleGraph.mem_edgeFinset.mp heF
      have hxy : x₀ ≠ y₀ := F.ne_of_adj hadjF
      let U := T ⊔ SimpleGraph.edge x₀ y₀
      have hUF : U ≤ F := sup_le hTF (edge_le_of_adj hadjF)
      have hU_conn : U.Connected := hT_tree.connected.mono le_sup_left
      have hU_edges_fin : U.edgeFinset = insert s(x₀, y₀) T.edgeFinset := by
        ext x
        refine Sym2.ind (fun a b => ?_) x
        simp only [U, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj,
          SimpleGraph.edge_adj, Finset.mem_insert, Sym2.eq_iff]
        constructor
        · rintro (hT | ⟨hpair, _⟩)
          · exact Or.inr hT
          · exact Or.inl hpair
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hT)
          · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩
          · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hxy.symm⟩
          · exact Or.inl hT
      have hU_card : Nat.card U.edgeSet = s := by
        rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
            hU_edges_fin, Finset.card_insert_of_notMem heT, hT_card]
      obtain ⟨M₀, hM₀, hsf₀⟩ := core_gram_of_unicyclic_connected s hs_pos U hU_conn hU_card
      exact ⟨U, M₀, hUF, hU_card, hM₀, hsf₀⟩
    · let v₀ : Fin s := ⟨0, hs_pos⟩
      let S₁ : Finset (Fin s) := Finset.univ.filter fun w => F.Reachable v₀ w
      let S₂ : Finset (Fin s) := S₁ᶜ
      have hv₀_mem : v₀ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.rfl⟩
      let s₁ := S₁.card
      let s₂ := S₂.card
      have hs₁_pos : 0 < s₁ := Finset.card_pos.mpr ⟨v₀, hv₀_mem⟩
      have hsum_s : s₁ + s₂ = s := by
        dsimp [s₁, s₂, S₂]
        rw [Finset.card_add_card_compl, Fintype.card_fin]
      have hs₂_pos : 0 < s₂ := by
        by_contra h0
        have heq0 : S₂.card = 0 := by omega
        have hS₂_empty : S₂ = ∅ := Finset.card_eq_zero.mp heq0
        apply hconn
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        refine ⟨v₀, fun w => ?_⟩
        by_contra hnr
        have hw_c : w ∈ S₂ := Finset.mem_compl.mpr (by simp [S₁, hnr])
        rw [hS₂_empty] at hw_c
        exact Finset.notMem_empty w hw_c
      have hno_cross : ∀ u ∈ S₁, ∀ w ∈ S₂, ¬ F.Adj u w := by
        intro u hu w hw hadj
        have hr_u : F.Reachable v₀ u := (Finset.mem_filter.mp hu).2
        have hr_w : F.Reachable v₀ w := hr_u.trans hadj.reachable
        exact (Finset.mem_compl.mp hw) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_w⟩)
      let e₁ : Fin s₁ ≃ ↥S₁ := (Fintype.equivFinOfCardEq (by simp [s₁])).symm
      let e₂ : Fin s₂ ≃ ↥S₂ := (Fintype.equivFinOfCardEq (by simp [s₂])).symm
      let f_map : Fin (s₁ + s₂) → Fin s := Fin.addCases (fun i => (e₁ i).1) (fun j => (e₂ j).1)
      have hf_inj : Function.Injective f_map := by
        intro a b hab
        rcases fin_eq_castAdd_or_natAdd a with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases fin_eq_castAdd_or_natAdd b with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · simp only [f_map, Fin.addCases_left] at hab
          exact congrArg (Fin.castAdd s₂) (e₁.injective (Subtype.ext hab))
        · simp only [f_map, Fin.addCases_left, Fin.addCases_right] at hab
          have hm1 : (e₁ i).1 ∈ S₁ := (e₁ i).2
          have hm2 : (e₂ j).1 ∈ S₂ := (e₂ j).2
          rw [← hab] at hm2
          exact False.elim ((Finset.mem_compl.mp hm2) hm1)
        · simp only [f_map, Fin.addCases_left, Fin.addCases_right] at hab
          have hm1 : (e₁ j).1 ∈ S₁ := (e₁ j).2
          have hm2 : (e₂ i).1 ∈ S₂ := (e₂ i).2
          rw [hab] at hm2
          exact False.elim ((Finset.mem_compl.mp hm2) hm1)
        · simp only [f_map, Fin.addCases_right] at hab
          exact congrArg (Fin.natAdd s₁) (e₂.injective (Subtype.ext hab))
      have hf_bij : Function.Bijective f_map := by
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨hf_inj, by simp [hsum_s]⟩
      let τ : Fin (s₁ + s₂) ≃ Fin s := Equiv.ofBijective f_map hf_bij
      have hτ_1 : ∀ i : Fin s₁, τ (Fin.castAdd s₂ i) = (e₁ i).1 := fun i => by simp [τ, f_map]
      have hτ_2 : ∀ j : Fin s₂, τ (Fin.natAdd s₁ j) = (e₂ j).1 := fun j => by simp [τ, f_map]
      let F₁ : SimpleGraph (Fin s₁) := F.comap (fun i => (e₁ i).1)
      let F₂ : SimpleGraph (Fin s₂) := F.comap (fun j => (e₂ j).1)
      have hdeg₁ : ∀ i : Fin s₁, 2 ≤ F₁.degree i := by
        intro i
        suffices h : F₁.degree i = F.degree (e₁ i).1 by rw [h]; exact hdeg _
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        symm
        refine Finset.card_bij (fun x hx => e₁.symm ⟨x, ?_⟩)
          (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_) (fun k hk => ?_)
        · have hadj : F.Adj (e₁ i).1 x := (SimpleGraph.mem_neighborFinset F _ _).mp hx
          by_contra hnx
          exact hno_cross (e₁ i).1 (e₁ i).2 x (Finset.mem_compl.mpr hnx) hadj
        · simp only [SimpleGraph.mem_neighborFinset, F₁, SimpleGraph.comap_adj, Equiv.apply_symm_apply]
          exact (SimpleGraph.mem_neighborFinset F _ _).mp hx
        · have hsub := congrArg e₁ heq
          simp only [Equiv.apply_symm_apply] at hsub
          exact congrArg Subtype.val hsub
        · refine ⟨(e₁ k).1, ?_, by simp⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact (SimpleGraph.mem_neighborFinset F₁ i k).mp hk
      have hdeg₂ : ∀ j : Fin s₂, 2 ≤ F₂.degree j := by
        intro j
        suffices h : F₂.degree j = F.degree (e₂ j).1 by rw [h]; exact hdeg _
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        symm
        refine Finset.card_bij (fun x hx => e₂.symm ⟨x, ?_⟩)
          (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_) (fun k hk => ?_)
        · have hadj : F.Adj (e₂ j).1 x := (SimpleGraph.mem_neighborFinset F _ _).mp hx
          rw [Finset.mem_compl]
          intro hx1
          exact hno_cross x hx1 (e₂ j).1 (e₂ j).2 hadj.symm
        · simp only [SimpleGraph.mem_neighborFinset, F₂, SimpleGraph.comap_adj, Equiv.apply_symm_apply]
          exact (SimpleGraph.mem_neighborFinset F _ _).mp hx
        · have hsub := congrArg e₂ heq
          simp only [Equiv.apply_symm_apply] at hsub
          exact congrArg Subtype.val hsub
        · refine ⟨(e₂ k).1, ?_, by simp⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact (SimpleGraph.mem_neighborFinset F₂ j k).mp hk
      obtain ⟨U₁, M₁, hU₁F₁, hU₁_card, hM₁, hsf₁⟩ := ih s₁ (by omega) hs₁_pos F₁ hdeg₁
      obtain ⟨U₂, M₂, hU₂F₂, hU₂_card, hM₂, hsf₂⟩ := ih s₂ (by omega) hs₂_pos F₂ hdeg₂
      let adj_sum : Fin (s₁ + s₂) → Fin (s₁ + s₂) → Prop := fun a b =>
        Fin.addCases (motive := fun _ => Prop)
          (fun i => Fin.addCases (motive := fun _ => Prop) (fun i' => U₁.Adj i i') (fun _ => False) b)
          (fun j => Fin.addCases (motive := fun _ => Prop) (fun _ => False) (fun j' => U₂.Adj j j') b)
          a
      let U_sum : SimpleGraph (Fin (s₁ + s₂)) := {
        Adj := adj_sum
        symm := ⟨fun a b hab => by
          rcases fin_eq_castAdd_or_natAdd a with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
          rcases fin_eq_castAdd_or_natAdd b with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · simp only [adj_sum, Fin.addCases_left] at hab ⊢; exact hab.symm
          · simp only [adj_sum, Fin.addCases_left, Fin.addCases_right] at hab
          · simp only [adj_sum, Fin.addCases_left, Fin.addCases_right] at hab
          · simp only [adj_sum, Fin.addCases_right] at hab ⊢; exact hab.symm⟩
        loopless := ⟨fun a => by
          rcases fin_eq_castAdd_or_natAdd a with ⟨i, rfl⟩ | ⟨j, rfl⟩
          · simp [adj_sum]
          · simp [adj_sum]⟩ }
      obtain ⟨M_sum, hM_sum, hsf_sum⟩ := disjoint_union_gram (H := U_sum) hM₁ hM₂ hsf₁ hsf₂
        (fun i j => by simp [U_sum, adj_sum])
        (fun i j => by simp [U_sum, adj_sum])
        (fun i j => by simp [U_sum, adj_sum])
      let U : SimpleGraph (Fin s) := U_sum.comap τ.symm
      have hUF : U ≤ F := by
        intro x y hadj
        change U_sum.Adj (τ.symm x) (τ.symm y) at hadj
        rcases fin_eq_castAdd_or_natAdd (τ.symm x) with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
        rcases fin_eq_castAdd_or_natAdd (τ.symm y) with ⟨j, hj⟩ | ⟨j, hj⟩
        · rw [hi, hj] at hadj; simp only [U_sum, adj_sum, Fin.addCases_left] at hadj
          have hx : x = (e₁ i).1 := by rw [← hτ_1, ← hi, τ.apply_symm_apply]
          have hy : y = (e₁ j).1 := by rw [← hτ_1, ← hj, τ.apply_symm_apply]
          rw [hx, hy]; exact hU₁F₁ hadj
        · rw [hi, hj] at hadj; simp [U_sum, adj_sum] at hadj
        · rw [hi, hj] at hadj; simp [U_sum, adj_sum] at hadj
        · rw [hi, hj] at hadj; simp only [U_sum, adj_sum, Fin.addCases_right] at hadj
          have hx : x = (e₂ i).1 := by rw [← hτ_2, ← hi, τ.apply_symm_apply]
          have hy : y = (e₂ j).1 := by rw [← hτ_2, ← hj, τ.apply_symm_apply]
          rw [hx, hy]; exact hU₂F₂ hadj
      have hU_card : Nat.card U.edgeSet = s := by
        rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
        have hU1_e : U₁.edgeFinset.card = s₁ := by
          simpa [SimpleGraph.edgeFinset_card] using hU₁_card
        have hU2_e : U₂.edgeFinset.card = s₂ := by
          simpa [SimpleGraph.edgeFinset_card] using hU₂_card
        let isoU : U_sum ≃g U := { toEquiv := τ, map_rel_iff' := by simp [U] }
        have hsum_U : ∑ x : Fin s, U.degree x = ∑ a : Fin (s₁ + s₂), U_sum.degree a := by
          rw [← Equiv.sum_comp τ]
          exact Finset.sum_congr rfl fun a _ => isoU.degree_eq a
        have hdeg_U1 : ∀ i : Fin s₁, U_sum.degree (Fin.castAdd s₂ i) = U₁.degree i := by
          intro i
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          have hnb : U_sum.neighborFinset (Fin.castAdd s₂ i) =
              (U₁.neighborFinset i).map ⟨Fin.castAdd s₂, Fin.castAdd_injective s₁ s₂⟩ := by
            ext a
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
            rcases fin_eq_castAdd_or_natAdd a with ⟨i', rfl⟩ | ⟨j', rfl⟩
            · simp [U_sum, adj_sum, (Fin.castAdd_injective s₁ s₂).eq_iff]
            · simp only [U_sum, adj_sum, Fin.addCases_left, Fin.addCases_right, false_iff, not_exists, not_and]
              intro i' _ heq
              have := congrArg Fin.val heq
              simp at this
              omega
          rw [hnb, Finset.card_map]
        have hdeg_U2 : ∀ j : Fin s₂, U_sum.degree (Fin.natAdd s₁ j) = U₂.degree j := by
          intro j
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          have hnb : U_sum.neighborFinset (Fin.natAdd s₁ j) =
              (U₂.neighborFinset j).map ⟨Fin.natAdd s₁, Fin.natAdd_injective s₂ s₁⟩ := by
            ext a
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
            rcases fin_eq_castAdd_or_natAdd a with ⟨i', rfl⟩ | ⟨j', rfl⟩
            · simp only [U_sum, adj_sum, Fin.addCases_left, Fin.addCases_right, false_iff, not_exists, not_and]
              intro j' _ heq
              have := congrArg Fin.val heq
              simp at this
              omega
            · simp [U_sum, adj_sum, (Fin.natAdd_injective s₂ s₁).eq_iff]
          rw [hnb, Finset.card_map]
        have hsum_split : ∑ a : Fin (s₁ + s₂), U_sum.degree a =
            (∑ i : Fin s₁, U₁.degree i) + (∑ j : Fin s₂, U₂.degree j) := by
          rw [Fin.sum_univ_add]
          congr 1
          · exact Finset.sum_congr rfl fun i _ => hdeg_U1 i
          · exact Finset.sum_congr rfl fun j _ => hdeg_U2 j
        have hsU := U.sum_degrees_eq_twice_card_edges
        have hs1 := U₁.sum_degrees_eq_twice_card_edges
        have hs2 := U₂.sum_degrees_eq_twice_card_edges
        omega
      exact ⟨U, _, hUF, hU_card, hM_sum.reindex τ.symm fun _ _ => Iff.rfl,
        hsf_sum.reindex (F' := U) τ.symm fun _ _ => Iff.rfl⟩

/-- Column compression: replace `B : Fin s × Fin d` by `M : Fin s × Fin r` with the exact same Gram matrix
`M Mᵀ = B Bᵀ`, positive diagonal `Mᵀ M`, full column rank, stress-freeness, and `r ≤ d`, `r ≤ s`. -/
lemma compress_columns_gram {s d : ℕ} {F : SimpleGraph (Fin s)} {B : Matrix (Fin s) (Fin d) ℝ}
    (hB : IsCoreGram F B) (hsfB : IsStressFree F B) :
    ∃ (r : ℕ) (M : Matrix (Fin s) (Fin r) ℝ),
      r ≤ d ∧ r ≤ s ∧
      IsCoreGram F M ∧
      IsStressFree F M ∧
      (∀ x : Fin r → ℝ, M *ᵥ x = 0 → x = 0) := by
  classical
  let Q : Matrix (Fin d) (Fin d) ℝ := Bᵀ * B
  have hQ_symm : Q.IsSymm := by
    ext a₁ a₂
    simp [Q, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  have hQ_herm : Q.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hQ_symm
  let ev : Fin d → ℝ := hQ_herm.eigenvalues
  let b : Fin d → (Fin d → ℝ) := fun k => ⇑(hQ_herm.eigenvectorBasis k)
  have hb_mul : ∀ k, Q *ᵥ b k = ev k • b k := fun k => hQ_herm.mulVec_eigenvectorBasis k
  have hb_orth : ∀ k₁ k₂, dotProduct (b k₁) (b k₂) = if k₁ = k₂ then 1 else 0 := by
    intro k₁ k₂
    have ho := orthonormal_iff_ite.mp hQ_herm.eigenvectorBasis.orthonormal k₁ k₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at ho
    exact ho
  -- B *ᵥ b k = 0 whenever ev k = 0
  have hB_zero_of_ev0 : ∀ k : Fin d, ev k = 0 → B *ᵥ b k = 0 := by
    intro k hk0
    have hnorm : dotProduct (B *ᵥ b k) (B *ᵥ b k) = ev k := by
      calc dotProduct (B *ᵥ b k) (B *ᵥ b k)
          = dotProduct (b k) ((Bᵀ * B) *ᵥ b k) := by
              have h1 : Bᵀ *ᵥ (B *ᵥ b k) = (Bᵀ * B) *ᵥ b k := Matrix.mulVec_mulVec (b k) Bᵀ B
              rw [← h1]
              simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun x _ => by ring
        _ = dotProduct (b k) (ev k • b k) := by rw [hb_mul k]
        _ = ev k := by rw [dotProduct_smul, hb_orth k k, if_pos rfl, smul_eq_mul, mul_one]
    rw [hk0] at hnorm
    ext i
    have hle : ((B *ᵥ b k) i) ^ 2 ≤ dotProduct (B *ᵥ b k) (B *ᵥ b k) := by
      simp only [dotProduct, sq]
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hnorm) (sq_nonneg _))
  -- Completeness of eigenvectorBasis: ∑ k, (b k a₁) * (b k a₂) = if a₁ = a₂ then 1 else 0
  let U_all : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a k => b k a
  have hU_left : U_allᵀ * U_all = 1 := by
    ext k₁ k₂
    simp only [U_all, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    exact hb_orth k₁ k₂
  have hU_right : U_all * U_allᵀ = 1 := mul_eq_one_comm.mp hU_left
  let S_nz : Finset (Fin d) := Finset.univ.filter fun k => ev k ≠ 0
  let r := S_nz.card
  have hr_le_d : r ≤ d := by
    have := Finset.card_le_univ S_nz
    simpa [r] using this
  let e : Fin r ≃ ↥S_nz := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let V : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun a m => b (e m).1 a
  let M : Matrix (Fin s) (Fin r) ℝ := B * V
  -- Gram preservation: dotProduct (M i) (M j) = dotProduct (B i) (B j)
  have hgram : ∀ i j : Fin s, dotProduct (M i) (M j) = dotProduct (B i) (B j) := by
    intro i j
    have hM_row : ∀ x : Fin s, ∀ m : Fin r, M x m = (B *ᵥ b (e m).1) x := fun x m => by
      simp [M, V, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    calc dotProduct (M i) (M j)
        = ∑ m : Fin r, (B *ᵥ b (e m).1) i * (B *ᵥ b (e m).1) j := by
            simp only [dotProduct, hM_row]
      _ = ∑ k ∈ S_nz.attach, (B *ᵥ b k.1) i * (B *ᵥ b k.1) j := by
            simpa using Equiv.sum_comp e (fun k : ↥S_nz => (B *ᵥ b k.1) i * (B *ᵥ b k.1) j)
      _ = ∑ k ∈ S_nz, (B *ᵥ b k) i * (B *ᵥ b k) j :=
            Finset.sum_attach S_nz (fun k => (B *ᵥ b k) i * (B *ᵥ b k) j)
      _ = ∑ k : Fin d, (B *ᵥ b k) i * (B *ᵥ b k) j := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => ev k ≠ 0)]
            have h0 : ∑ k ∈ Finset.univ.filter (fun k => ¬ ev k ≠ 0),
                (B *ᵥ b k) i * (B *ᵥ b k) j = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              have hk0 : ev k = 0 := not_not.mp (Finset.mem_filter.mp hk).2
              rw [hB_zero_of_ev0 k hk0]; simp
            change ∑ k ∈ S_nz, _ = ∑ k ∈ S_nz, _ + _
            rw [h0, add_zero]
      _ = ((B * U_all) * (B * U_all)ᵀ) i j := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [U_all, Matrix.mulVec, dotProduct]
      _ = (B * (U_all * U_allᵀ) * Bᵀ) i j := by
            rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = dotProduct (B i) (B j) := by
            rw [hU_right, Matrix.mul_one]
            simp [Matrix.mul_apply, dotProduct]
  have hM_core : IsCoreGram F M := {
    row_norm_pos := fun i => by rw [hgram]; exact hB.row_norm_pos i
    nonpar := fun i j hij => by rw [hgram, hgram, hgram]; exact hB.nonpar i j hij
    support := fun i j hij => by rw [hgram]; exact hB.support i j hij
  }
  -- Full column rank: Mᵀ * M = diagonal (fun m => ev (e m).1) with nonzero diagonal entries!
  have hMtM : ∀ m₁ m₂ : Fin r, (Mᵀ * M) m₁ m₂ = if m₁ = m₂ then ev (e m₁).1 else 0 := by
    intro m₁ m₂
    have hassoc : Mᵀ * M = Vᵀ * (Q * V) := by
      simp only [M, Q, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_apply]
    have hQV : ∀ a : Fin d, (Q * V) a m₂ = ev (e m₂).1 * b (e m₂).1 a := fun a => by
      have hm := congrFun (hb_mul (e m₂).1) a
      simpa [V, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hm
    simp_rw [hQV, Matrix.transpose_apply, V, Matrix.of_apply]
    calc ∑ a : Fin d, b (e m₁).1 a * (ev (e m₂).1 * b (e m₂).1 a)
        = ev (e m₂).1 * dotProduct (b (e m₁).1) (b (e m₂).1) := by
            simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      _ = if m₁ = m₂ then ev (e m₁).1 else 0 := by
            rw [hb_orth]
            by_cases hm : m₁ = m₂
            · subst hm; simp
            · have hne : (e m₁).1 ≠ (e m₂).1 := fun h => hm (e.injective (Subtype.ext h))
              simp [hm, hne]
  have hfull : ∀ x : Fin r → ℝ, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    have h1 : (Mᵀ * M) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    ext m
    have hm := congrFun h1 m
    simp only [Matrix.mulVec, dotProduct, hMtM, Pi.zero_apply] at hm
    rw [Finset.sum_eq_single m] at hm
    · simp only [↓reduceIte] at hm
      have hnz : ev (e m).1 ≠ 0 := (Finset.mem_filter.mp (e m).2).2
      exact (mul_eq_zero.mp hm).resolve_left hnz
    · intro k _ hkm; simp [Ne.symm hkm]
    · intro h; exact False.elim (h (Finset.mem_univ m))
  have hr_le_s : r ≤ s := by
    have hlin : LinearIndependent ℝ (fun m : Fin r => fun i : Fin s => M i m) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hMg : M *ᵥ g = 0 := by
        ext i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hg i
      exact fun m => congrFun (hfull g hMg) m
    have hcard := hlin.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using hcard
  have hsfM : IsStressFree F M := by
    intro X hXsymm hXdiag hXsupp hXM
    have hMMt_eq : M * Mᵀ = B * Bᵀ := by
      ext i j
      simpa [Matrix.mul_apply, dotProduct] using hgram i j
    have hXBBtX : (X * B) * (X * B)ᵀ = 0 := by
      calc (X * B) * (X * B)ᵀ
          = X * (B * Bᵀ) * Xᵀ := by
              rw [Matrix.transpose_mul, Matrix.mul_assoc X B (Bᵀ * Xᵀ),
                  ← Matrix.mul_assoc B Bᵀ Xᵀ, ← Matrix.mul_assoc X (B * Bᵀ) Xᵀ]
        _ = X * (M * Mᵀ) * Xᵀ := by rw [← hMMt_eq]
        _ = (X * M) * (X * M)ᵀ := by
              rw [Matrix.transpose_mul X M, Matrix.mul_assoc X M (Mᵀ * Xᵀ),
                  ← Matrix.mul_assoc M Mᵀ Xᵀ, ← Matrix.mul_assoc X (M * Mᵀ) Xᵀ]
        _ = 0 := by rw [hXM, Matrix.zero_mul]
    have hXB : X * B = 0 := by
      ext i a
      have hii := congrArg (fun Z => Z i i) hXBBtX
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hii
      have hle : ((X * B) i a) ^ 2 ≤ ∑ c : Fin d, (X * B) i c * (X * B) i c := by
        rw [sq]
        exact Finset.single_le_sum (fun c _ => mul_self_nonneg _) (Finset.mem_univ a)
      exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hii) (sq_nonneg _))
    exact hsfB X hXsymm hXdiag hXsupp hXB
  exact ⟨r, M, hr_le_d, hr_le_s, hM_core, hsfM, hfull⟩

/-- Any graph `F` with at least one vertex of degree `≥ 2` requires at least `3` columns in `IsCoreGram`. -/
lemma rank_ge_three_of_deg_two {s r : ℕ} {F : SimpleGraph (Fin s)} [DecidableRel F.Adj]
    {M : Matrix (Fin s) (Fin r) ℝ} (hM : IsCoreGram F M)
    (v₀ : Fin s) (hdeg : 2 ≤ F.degree v₀) : 3 ≤ r := by
  by_contra hlt
  have hcard_nb : 1 < (F.neighborFinset v₀).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard_nb
  rw [SimpleGraph.mem_neighborFinset] at hx hy
  have hvx : v₀ ≠ x := F.ne_of_adj hx
  have hvy : v₀ ≠ y := F.ne_of_adj hy
  have h0x : dotProduct (M v₀) (M x) = 0 := (hM.support v₀ x hvx).mpr hx
  have h0y : dotProduct (M v₀) (M y) = 0 := (hM.support v₀ y hvy).mpr hy
  have hpos_v : 0 < dotProduct (M v₀) (M v₀) := hM.row_norm_pos v₀
  have hpos_x : 0 < dotProduct (M x) (M x) := hM.row_norm_pos x
  have hnp_xy : (dotProduct (M x) (M y)) ^ 2 < dotProduct (M x) (M x) * dotProduct (M y) (M y) :=
    hM.nonpar x y hxy
  interval_cases r
  · simp [dotProduct] at hpos_v
  · simp only [dotProduct, Fin.sum_univ_one] at h0x hpos_v hpos_x
    rcases mul_eq_zero.mp h0x with hv0 | hx0
    · nlinarith
    · nlinarith
  · simp only [dotProduct, Fin.sum_univ_two] at h0x h0y hpos_v hnp_xy
    have hdet : (M x 0 * M y 1 - M x 1 * M y 0) * (M v₀ 0 * M v₀ 0 + M v₀ 1 * M v₀ 1) =
        (M v₀ 0 * M x 0 + M v₀ 1 * M x 1) * (M v₀ 0 * M y 1 - M v₀ 1 * M y 0) -
        (M v₀ 0 * M y 0 + M v₀ 1 * M y 1) * (M v₀ 0 * M x 1 - M v₀ 1 * M x 0) := by ring
    rw [h0x, h0y, zero_mul, zero_mul, sub_self] at hdet
    have hpar0 : M x 0 * M y 1 - M x 1 * M y 0 = 0 :=
      (mul_eq_zero.mp hdet).resolve_right hpos_v.ne'
    have hlag : (M x 0 * M x 0 + M x 1 * M x 1) * (M y 0 * M y 0 + M y 1 * M y 1) -
        (M x 0 * M y 0 + M x 1 * M y 1) ^ 2 = (M x 0 * M y 1 - M x 1 * M y 0) ^ 2 := by ring
    rw [hpar0] at hlag
    nlinarith

/-- Clique bound: if `#F.edgeFinset = s + k` and `r = k + 4` with `r ≤ s`, then `F` is NOT complete! -/
lemma exists_nonedge_of_tight_rank {s k r : ℕ} (F : SimpleGraph (Fin s)) [DecidableRel F.Adj]
    (hedges : F.edgeFinset.card = s + k) (hrs : r ≤ s) (hr_tight : r = k + 4) :
    ∃ u v : Fin s, u ≠ v ∧ ¬ F.Adj u v := by
  by_contra hall
  push Not at hall
  have hdeg_all : ∀ v : Fin s, F.degree v = s - 1 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : F.neighborFinset v = ({v} : Finset (Fin s))ᶜ := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_compl, Finset.mem_singleton]
      exact ⟨fun h => (F.ne_of_adj h).symm, fun h => hall v w (Ne.symm h)⟩
    rw [hnb, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  have hsum := F.sum_degrees_eq_twice_card_edges
  have hsum_val : ∑ v : Fin s, F.degree v = s * (s - 1) := by
    simp [hdeg_all]
  rw [hsum_val, hedges] at hsum
  -- Now s * (s - 1) = 2 * (s + k) and k + 4 ≤ s!
  -- Notice s ≥ k + 4 ≥ 4, so in ℤ: s*(s-1) - 2*(s + (s - 4)) = s^2 - 5*s + 8 = (s-2)*(s-3) + 2 > 0!
  have hs4 : 4 ≤ s := by omega
  have h_int : (s : ℤ) * ((s : ℤ) - 1) = 2 * ((s : ℤ) + (k : ℤ)) := by
    have : (s * (s - 1) : ℕ) = 2 * (s + k) := hsum
    zify [ (by omega : 1 ≤ s) ] at this
    exact this
  have hk_le : (k : ℤ) + 4 ≤ (s : ℤ) := by exact_mod_cast (hr_tight ▸ hrs)
  have hsq : ((s : ℤ) - 2) * ((s : ℤ) - 3) ≥ 0 := by nlinarith
  linarith

/-- Master Core Construction Theorem (`lem:core` + `lem:clique`):
For any `F : SimpleGraph (Fin s)` (`0 < s`) with minimum degree `≥ 2`, writing `k = |E(F)| - s`,
there exists `r` and `M : Matrix (Fin s) (Fin r) ℝ` with:
- `3 ≤ r` and `r ≤ k + 4`
- `IsCoreGram F M`
- full column rank (`M *ᵥ x = 0 → x = 0`)
- if `r = k + 4`, `F` has a nonedge `u ≠ v`, `¬ F.Adj u v`. -/
lemma exists_full_rank_core_gram {s : ℕ} (hs_pos : 0 < s) (F : SimpleGraph (Fin s))
    [DecidableRel F.Adj] (hdeg : ∀ v : Fin s, 2 ≤ F.degree v) :
    let k := F.edgeFinset.card - s
    ∃ (r : ℕ) (M : Matrix (Fin s) (Fin r) ℝ),
      3 ≤ r ∧ r ≤ s ∧ r ≤ k + 4 ∧
      IsCoreGram F M ∧
      IsStressFree F M ∧
      (∀ x : Fin r → ℝ, M *ᵥ x = 0 → x = 0) ∧
      (r = k + 4 → ∃ u v : Fin s, u ≠ v ∧ ¬ F.Adj u v) := by
  classical
  intro k
  obtain ⟨U, M₀, hUF, hU_card_nat, hM₀, hsf₀⟩ := exists_spanning_unicyclic_forest s hs_pos F hdeg
  have hU_card : U.edgeFinset.card = s := by
    simpa [SimpleGraph.edgeFinset_card] using hU_card_nat
  have hF_card_nat : Nat.card F.edgeSet = F.edgeFinset.card := by
    simp [SimpleGraph.edgeFinset_card]
  have hs_le_edges : s ≤ F.edgeFinset.card :=
    calc s = U.edgeFinset.card := hU_card.symm
      _ ≤ F.edgeFinset.card := Finset.card_le_card (SimpleGraph.edgeFinset_mono hUF)
  have hcard_k : Nat.card U.edgeSet + k = Nat.card F.edgeSet := by omega
  obtain ⟨B, hB, hsfB⟩ := lift_many_edges k hUF hcard_k hM₀ hsf₀
  obtain ⟨r, M, hr_le_dk, hr_le_s, hM, hsfM, hfull⟩ := compress_columns_gram hB hsfB
  have hr_ge3 : 3 ≤ r := rank_ge_three_of_deg_two hM ⟨0, hs_pos⟩ (hdeg ⟨0, hs_pos⟩)
  refine ⟨r, M, hr_ge3, hr_le_s, by omega, hM, hsfM, hfull, fun hr_tight => ?_⟩
  exact exists_nonedge_of_tight_rank F (by omega) hr_le_s hr_tight


lemma cs_vec_identity {d : ℕ} (a b : Fin d → ℝ) :
    let q := (dotProduct a a) • b - (dotProduct a b) • a
    dotProduct q q = dotProduct a a * (dotProduct a a * dotProduct b b - (dotProduct a b) ^ 2) := by
  intro q; dsimp [q]
  have hba : dotProduct b a = dotProduct a b := dotProduct_comm b a
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, hba, smul_eq_mul]
  ring

lemma cs_nonneg {d : ℕ} (a b : Fin d → ℝ) :
    0 ≤ dotProduct a a * dotProduct b b - (dotProduct a b) ^ 2 := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have ha_pos : 0 < dotProduct a a := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp ha0
      have hle : a k * a k ≤ dotProduct a a :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ k)
      linarith [mul_self_pos.mpr hk]
    have hid := cs_vec_identity a b
    have hnn : 0 ≤ dotProduct ((dotProduct a a) • b - (dotProduct a b) • a)
        ((dotProduct a a) • b - (dotProduct a b) • a) :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg _
    nlinarith

/-! ### Generic Orthogonal Mixing (`lem:mix`) -/

lemma IsLinePoly.comp_linear {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] {f : V → ℝ} (hf : IsLinePoly f) (L : U →ₗ[ℝ] V) :
    IsLinePoly (fun u => f (L u)) := by
  intro x y
  obtain ⟨p, hp⟩ := hf (L x) (L y)
  exact ⟨p, fun t => by dsimp only; rw [map_add, map_smul, hp t]⟩

lemma isLinePoly_twoCayleyNum_entry {T : ℕ} (a b : Fin T) :
    IsLinePoly (fun p : ↥(skewSubmodule T) × ↥(skewSubmodule T) =>
      (cayleyNum p.2.1 * cayleyNum p.1.1) a b) := by
  let fstL : (↥(skewSubmodule T) × ↥(skewSubmodule T)) →ₗ[ℝ] ↥(skewSubmodule T) :=
    LinearMap.fst ℝ _ _
  let sndL : (↥(skewSubmodule T) × ↥(skewSubmodule T)) →ₗ[ℝ] ↥(skewSubmodule T) :=
    LinearMap.snd ℝ _ _
  simp_rw [Matrix.mul_apply]
  exact isLinePoly_finset_sum Finset.univ fun k _ =>
    ((isLinePoly_cayleyNum_entry a k).comp_linear sndL).mul
      ((isLinePoly_cayleyNum_entry k b).comp_linear fstL)

lemma orthogonal_mix_rows {s r T : ℕ} (hs_pos : 0 < s)
    {M : Matrix (Fin s) (Fin r) ℝ} (hM_pos : ∀ i : Fin s, 0 < dotProduct (M i) (M i))
    (W₀ : Matrix (Fin T) (Fin r) ℝ)
    (hW₀_rank2 : ∃ x y : Fin T → ℝ,
      dotProduct x x = 1 ∧ dotProduct y y = 1 ∧ dotProduct x y = 0 ∧
      0 < dotProduct (W₀ᵀ *ᵥ x) (W₀ᵀ *ᵥ x) * dotProduct (W₀ᵀ *ᵥ y) (W₀ᵀ *ᵥ y) -
          (dotProduct (W₀ᵀ *ᵥ x) (W₀ᵀ *ᵥ y)) ^ 2)
    (hW₀_nonscalar : ∃ x y : Fin T → ℝ,
      dotProduct x x = 1 ∧ dotProduct y y = 1 ∧ dotProduct x y = 0 ∧
      dotProduct (W₀ᵀ *ᵥ x) (W₀ᵀ *ᵥ y) ≠ 0)
    (hW₀_M_nz : ∀ i : Fin s, W₀ *ᵥ (M i) ≠ 0) :
    ∃ R : Matrix (Fin T) (Fin T) ℝ,
      Rᵀ * R = 1 ∧ R * Rᵀ = 1 ∧
      let W := Rᵀ * W₀
      (∀ a : Fin T, 0 < dotProduct (W a) (W a)) ∧
      (∀ (a : Fin T) (i : Fin s), dotProduct (W a) (M i) ≠ 0) ∧
      (∀ (a : Fin T) (i : Fin s),
        (dotProduct (W a) (M i)) ^ 2 < dotProduct (W a) (W a) * dotProduct (M i) (M i)) ∧
      (∀ a b : Fin T, a ≠ b → dotProduct (W a) (W b) ≠ 0) ∧
      (∀ a b : Fin T, a ≠ b →
        (dotProduct (W a) (W b)) ^ 2 < dotProduct (W a) (W a) * dotProduct (W b) (W b)) := by
  classical
  let V := ↥(skewSubmodule T) × ↥(skewSubmodule T)
  let qNum : V → Fin T → (Fin T → ℝ) := fun p a =>
    (cayleyNum p.2.1 * cayleyNum p.1.1) *ᵥ (Pi.single a 1)
  let wNum : V → Fin T → (Fin r → ℝ) := fun p a => W₀ᵀ *ᵥ (qNum p a)
  let PairsT := {ab : Fin T × Fin T // ab.1 < ab.2}
  let Idx := ((Fin T × Fin s) ⊕ (Fin T × Fin s)) ⊕ (PairsT ⊕ PairsT)
  let f : Idx → V → ℝ := fun idx p =>
    match idx with
    | Sum.inl (Sum.inl (a, i)) => dotProduct (wNum p a) (M i)
    | Sum.inl (Sum.inr (a, i)) =>
        dotProduct (M i) (M i) * dotProduct (wNum p a) (wNum p a) -
        (dotProduct (M i) (wNum p a)) ^ 2
    | Sum.inr (Sum.inl ⟨(a, b), _⟩) => dotProduct (wNum p a) (wNum p b)
    | Sum.inr (Sum.inr ⟨(a, b), _⟩) =>
        dotProduct (wNum p a) (wNum p a) * dotProduct (wNum p b) (wNum p b) -
        (dotProduct (wNum p a) (wNum p b)) ^ 2
  have wNum_poly : ∀ (a : Fin T) (m : Fin r), IsLinePoly (fun p : V => wNum p a m) := by
    intro a m
    have hq_poly : ∀ t : Fin T, IsLinePoly (fun p : V => qNum p a t) := fun t => by
      have heq : ∀ p : V, qNum p a t = (cayleyNum p.2.1 * cayleyNum p.1.1) t a := fun p => by
        simp [qNum]
      simp_rw [heq]
      exact isLinePoly_twoCayleyNum_entry t a
    simp only [wNum, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact isLinePoly_finset_sum Finset.univ fun t _ =>
      (isLinePoly_const (W₀ t m)).mul (hq_poly t)
  have hpoly : ∀ idx ∈ (Finset.univ : Finset Idx), IsLinePoly (f idx) := by
    rintro ((⟨a, i⟩ | ⟨a, i⟩) | (⟨⟨a, b⟩, _⟩ | ⟨⟨a, b⟩, _⟩)) _
    · dsimp [f]
      exact isLinePoly_finset_sum Finset.univ fun m _ =>
        (wNum_poly a m).mul (isLinePoly_const (M i m))
    · dsimp [f]; simp_rw [sq]
      have hn : IsLinePoly (fun p : V => dotProduct (wNum p a) (wNum p a)) :=
        isLinePoly_finset_sum Finset.univ fun m _ => (wNum_poly a m).mul (wNum_poly a m)
      have hd : IsLinePoly (fun p : V => dotProduct (M i) (wNum p a)) :=
        isLinePoly_finset_sum Finset.univ fun m _ =>
          (isLinePoly_const (M i m)).mul (wNum_poly a m)
      exact ((isLinePoly_const (dotProduct (M i) (M i))).mul hn).sub (hd.mul hd)
    · dsimp [f]
      exact isLinePoly_finset_sum Finset.univ fun m _ => (wNum_poly a m).mul (wNum_poly b m)
    · dsimp [f]; simp_rw [sq]
      have hna : IsLinePoly (fun p : V => dotProduct (wNum p a) (wNum p a)) :=
        isLinePoly_finset_sum Finset.univ fun m _ => (wNum_poly a m).mul (wNum_poly a m)
      have hnb : IsLinePoly (fun p : V => dotProduct (wNum p b) (wNum p b)) :=
        isLinePoly_finset_sum Finset.univ fun m _ => (wNum_poly b m).mul (wNum_poly b m)
      have hd : IsLinePoly (fun p : V => dotProduct (wNum p a) (wNum p b)) :=
        isLinePoly_finset_sum Finset.univ fun m _ => (wNum_poly a m).mul (wNum_poly b m)
      exact (hna.mul hnb).sub (hd.mul hd)
  -- Scaling relation between actual rotated row and wNum
  have hw_scale : ∀ (p : V) (a : Fin T),
      W₀ᵀ *ᵥ ((cayley p.2.1 * cayley p.1.1) *ᵥ (Pi.single a 1)) =
      (((1 + p.2.1).det * (1 + p.1.1).det)⁻¹) • wNum p a := by
    intro p a
    have hmul : cayley p.2.1 * cayley p.1.1 =
        (((1 + p.2.1).det * (1 + p.1.1).det)⁻¹) • (cayleyNum p.2.1 * cayleyNum p.1.1) := by
      simp [cayley_eq_cayleyNum, smul_smul]
    rw [hmul, Matrix.smul_mulVec, Matrix.mulVec_smul]
  have hdet_prod_ne : ∀ p : V, ((1 + p.2.1).det * (1 + p.1.1).det)⁻¹ ≠ 0 := fun p =>
    inv_ne_zero (mul_ne_zero (det_one_add_skew_ne_zero p.2.2) (det_one_add_skew_ne_zero p.1.2))
  obtain ⟨rx, ry, hrx_u, hry_u, hrxy_0, hr_np⟩ := hW₀_rank2
  have hne : ∀ idx ∈ (Finset.univ : Finset Idx), ∃ p : V, f idx p ≠ 0 := by
    rintro ((⟨a, i⟩ | ⟨a, i⟩) | (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩)) _
    · -- Witness dotProduct (wNum p a) (M i) ≠ 0
      let v := W₀ *ᵥ (M i)
      have hv_ne : v ≠ 0 := hW₀_M_nz i
      have hv_pos : 0 < dotProduct v v := by
        obtain ⟨t, ht⟩ := Function.ne_iff.mp hv_ne
        have hle : v t * v t ≤ dotProduct v v :=
          Finset.single_le_sum (fun k _ => mul_self_nonneg _) (Finset.mem_univ t)
        linarith [mul_self_pos.mpr ht]
      let nv := Real.sqrt (dotProduct v v)
      have hnv_pos : 0 < nv := Real.sqrt_pos.mpr hv_pos
      let x : Fin T → ℝ := nv⁻¹ • v
      have hx_u : dotProduct x x = 1 := by
        simp only [x, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq : nv ^ 2 = dotProduct v v := Real.sq_sqrt hv_pos.le
        rw [← hsq]; field_simp [hnv_pos.ne']
      have hea_u : dotProduct (Pi.single a (1 : ℝ)) (Pi.single a 1) = 1 := by simp
      obtain ⟨K₁, s, hs, hK1, _⟩ := exists_cayley_pm_unit hea_u hx_u
      let p : V := (K₁, 0)
      refine ⟨p, ?_⟩
      dsimp [f]; intro h0
      have hw_eq := hw_scale p a
      have hp2 : cayley p.2.1 = 1 := cayley_zero T
      rw [hp2, Matrix.one_mul, hK1, Matrix.mulVec_smul] at hw_eq
      have hd := congrArg (fun u => dotProduct u (M i)) hw_eq
      rw [smul_dotProduct, smul_dotProduct, h0, smul_zero, smul_eq_mul] at hd
      have hadj : dotProduct (W₀ᵀ *ᵥ x) (M i) = nv := by
        have h1 : dotProduct (W₀ᵀ *ᵥ x) (M i) = dotProduct x v := by
          simp only [v, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ => by ring
        rw [h1]
        have hv_eq : v = nv • x := by simp [x, smul_smul, mul_inv_cancel₀ hnv_pos.ne']
        conv_rhs => rw [← mul_one nv]
        rw [hv_eq, dotProduct_smul, hx_u, smul_eq_mul]
      rw [hadj] at hd
      rcases hs with rfl | rfl <;> linarith
    · -- Witness M i not parallel to wNum p a using rx, ry from hW₀_rank2!
      -- At least one of W₀ᵀ *ᵥ rx, W₀ᵀ *ᵥ ry is nonparallel to M i:
      have hex_z : ∃ z : Fin T → ℝ, dotProduct z z = 1 ∧
          0 < dotProduct (M i) (M i) * dotProduct (W₀ᵀ *ᵥ z) (W₀ᵀ *ᵥ z) -
              (dotProduct (M i) (W₀ᵀ *ᵥ z)) ^ 2 := by
        by_contra hboth
        push Not at hboth
        have hle_x := hboth rx hrx_u
        have hle_y := hboth ry hry_u
        have heq_x : dotProduct (M i) (M i) * dotProduct (W₀ᵀ *ᵥ rx) (W₀ᵀ *ᵥ rx) -
            (dotProduct (M i) (W₀ᵀ *ᵥ rx)) ^ 2 = 0 :=
          le_antisymm hle_x (cs_nonneg (M i) (W₀ᵀ *ᵥ rx))
        have heq_y : dotProduct (M i) (M i) * dotProduct (W₀ᵀ *ᵥ ry) (W₀ᵀ *ᵥ ry) -
            (dotProduct (M i) (W₀ᵀ *ᵥ ry)) ^ 2 = 0 :=
          le_antisymm hle_y (cs_nonneg (M i) (W₀ᵀ *ᵥ ry))
        have hqx : (dotProduct (M i) (M i)) • (W₀ᵀ *ᵥ rx) - (dotProduct (M i) (W₀ᵀ *ᵥ rx)) • (M i) = 0 := by
          have hid := cs_vec_identity (M i) (W₀ᵀ *ᵥ rx)
          rw [heq_x, mul_zero] at hid
          ext m
          have hle : (((dotProduct (M i) (M i)) • (W₀ᵀ *ᵥ rx) - (dotProduct (M i) (W₀ᵀ *ᵥ rx)) • (M i)) m) ^ 2 ≤
              dotProduct ((dotProduct (M i) (M i)) • (W₀ᵀ *ᵥ rx) - (dotProduct (M i) (W₀ᵀ *ᵥ rx)) • (M i))
                ((dotProduct (M i) (M i)) • (W₀ᵀ *ᵥ rx) - (dotProduct (M i) (W₀ᵀ *ᵥ rx)) • (M i)) := by
            simp only [dotProduct, sq]
            exact Finset.single_le_sum (fun k _ => mul_self_nonneg _) (Finset.mem_univ m)
          exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hid) (sq_nonneg _))
        have hqy : (dotProduct (M i) (M i)) • (W₀ᵀ *ᵥ ry) - (dotProduct (M i) (W₀ᵀ *ᵥ ry)) • (M i) = 0 := by
          have hid := cs_vec_identity (M i) (W₀ᵀ *ᵥ ry)
          rw [heq_y, mul_zero] at hid
          ext m
          have hle : (((dotProduct (M i) (M i)) • (W₀ᵀ *ᵥ ry) - (dotProduct (M i) (W₀ᵀ *ᵥ ry)) • (M i)) m) ^ 2 ≤
              dotProduct ((dotProduct (M i) (M i)) • (W₀ᵀ *ᵥ ry) - (dotProduct (M i) (W₀ᵀ *ᵥ ry)) • (M i))
                ((dotProduct (M i) (M i)) • (W₀ᵀ *ᵥ ry) - (dotProduct (M i) (W₀ᵀ *ᵥ ry)) • (M i)) := by
            simp only [dotProduct, sq]
            exact Finset.single_le_sum (fun k _ => mul_self_nonneg _) (Finset.mem_univ m)
          exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hid) (sq_nonneg _))
        -- Hence (M i ⬝ W₀ᵀ ry) • W₀ᵀ rx - (M i ⬝ W₀ᵀ rx) • W₀ᵀ ry = 0!
        have hMi_ne : dotProduct (M i) (M i) ≠ 0 := (hM_pos i).ne'
        have hdx_ne : dotProduct (M i) (W₀ᵀ *ᵥ rx) ≠ 0 := by
          intro hdx0
          rw [hdx0, zero_smul, sub_zero] at hqx
          have hrx0 : W₀ᵀ *ᵥ rx = 0 := (smul_eq_zero.mp hqx).resolve_left hMi_ne
          rw [hrx0] at hr_np
          simp at hr_np
        have hdep : (dotProduct (M i) (W₀ᵀ *ᵥ ry)) • (W₀ᵀ *ᵥ rx) -
            (dotProduct (M i) (W₀ᵀ *ᵥ rx)) • (W₀ᵀ *ᵥ ry) = 0 := by
          have hsc : (dotProduct (M i) (M i)) •
              ((dotProduct (M i) (W₀ᵀ *ᵥ ry)) • (W₀ᵀ *ᵥ rx) -
                (dotProduct (M i) (W₀ᵀ *ᵥ rx)) • (W₀ᵀ *ᵥ ry)) = 0 := by
            ext m
            have e1 := congrFun hqx m; have e2 := congrFun hqy m
            simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at e1 e2 ⊢
            linear_combination (dotProduct (M i) (W₀ᵀ *ᵥ ry)) * e1 - (dotProduct (M i) (W₀ᵀ *ᵥ rx)) * e2
          exact (smul_eq_zero.mp hsc).resolve_left hMi_ne
        have hd1 := congrArg (dotProduct (W₀ᵀ *ᵥ rx)) hdep
        have hd2 := congrArg (dotProduct (W₀ᵀ *ᵥ ry)) hdep
        simp only [dotProduct_sub, dotProduct_smul, dotProduct_zero, smul_eq_mul,
          dotProduct_comm (W₀ᵀ *ᵥ ry) (W₀ᵀ *ᵥ rx)] at hd1 hd2
        have hkill : (dotProduct (W₀ᵀ *ᵥ rx) (W₀ᵀ *ᵥ rx) * dotProduct (W₀ᵀ *ᵥ ry) (W₀ᵀ *ᵥ ry) -
            (dotProduct (W₀ᵀ *ᵥ rx) (W₀ᵀ *ᵥ ry)) ^ 2) * dotProduct (M i) (W₀ᵀ *ᵥ rx) = 0 := by
          linear_combination (dotProduct (W₀ᵀ *ᵥ rx) (W₀ᵀ *ᵥ ry)) * hd1 -
            (dotProduct (W₀ᵀ *ᵥ rx) (W₀ᵀ *ᵥ rx)) * hd2
        exact hdx_ne ((mul_eq_zero.mp hkill).resolve_left hr_np.ne')
      obtain ⟨z, hz_u, hz_np⟩ := hex_z
      have hea_u : dotProduct (Pi.single a (1 : ℝ)) (Pi.single a 1) = 1 := by simp
      obtain ⟨K₁, s, hs, hK1, _⟩ := exists_cayley_pm_unit hea_u hz_u
      let p : V := (K₁, 0)
      refine ⟨p, ?_⟩
      dsimp [f]; intro h0
      have hw_eq := hw_scale p a
      rw [show cayley p.2.1 = 1 from cayley_zero T, Matrix.one_mul, hK1, Matrix.mulVec_smul] at hw_eq
      have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hsc_np : dotProduct (M i) (M i) * dotProduct (s • (W₀ᵀ *ᵥ z)) (s • (W₀ᵀ *ᵥ z)) -
          (dotProduct (M i) (s • (W₀ᵀ *ᵥ z))) ^ 2 =
          dotProduct (M i) (M i) * dotProduct (W₀ᵀ *ᵥ z) (W₀ᵀ *ᵥ z) -
            (dotProduct (M i) (W₀ᵀ *ᵥ z)) ^ 2 := by
        simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
        calc dotProduct (M i) (M i) * (s * (s * dotProduct (W₀ᵀ *ᵥ z) (W₀ᵀ *ᵥ z))) -
              (s * dotProduct (M i) (W₀ᵀ *ᵥ z)) ^ 2
            = s ^ 2 * (dotProduct (M i) (M i) * dotProduct (W₀ᵀ *ᵥ z) (W₀ᵀ *ᵥ z) -
                (dotProduct (M i) (W₀ᵀ *ᵥ z)) ^ 2) := by ring
          _ = _ := by rw [hs2, one_mul]
      rw [hw_eq] at hsc_np
      simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul] at hsc_np
      have hzero_rhs : dotProduct (M i) (M i) *
          (((1 + p.2.1).det * (1 + p.1.1).det)⁻¹ *
            (((1 + p.2.1).det * (1 + p.1.1).det)⁻¹ * dotProduct (wNum p a) (wNum p a))) -
          (((1 + p.2.1).det * (1 + p.1.1).det)⁻¹ * dotProduct (M i) (wNum p a)) ^ 2 = 0 := by
        linear_combination (((1 + p.2.1).det * (1 + p.1.1).det)⁻¹) ^ 2 * h0
      linarith
    · -- Witness dotProduct (wNum p a) (wNum p b) ≠ 0 for a < b using hW₀_nonscalar!
      obtain ⟨sx, sy, hsx_u, hsy_u, hsxy_0, hs_nz⟩ := hW₀_nonscalar
      have hea_u : dotProduct (Pi.single a (1 : ℝ)) (Pi.single a 1) = 1 := by simp
      have heb_u : dotProduct (Pi.single b (1 : ℝ)) (Pi.single b 1) = 1 := by simp
      have heab_0 : dotProduct (Pi.single a (1 : ℝ)) (Pi.single b 1) = 0 := by simp [hab.ne]
      obtain ⟨K₁, K₂, s₁, s₂, hs₁, hs₂, hKa, hKb⟩ :=
        exists_two_cayley_pm_orthonormal hea_u heb_u heab_0 hsx_u hsy_u hsxy_0
      let p : V := (K₁, K₂)
      refine ⟨p, ?_⟩
      dsimp [f]; intro h0
      have hwa := hw_scale p a
      have hwb := hw_scale p b
      rw [hKa, Matrix.mulVec_smul] at hwa
      rw [hKb, Matrix.mulVec_smul] at hwb
      have hd : dotProduct (s₁ • (W₀ᵀ *ᵥ sx)) (s₂ • (W₀ᵀ *ᵥ sy)) = 0 := by
        rw [hwa, hwb, dotProduct_smul, smul_dotProduct, h0, smul_zero, smul_zero]
      simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul] at hd
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> exact hs_nz (by linarith)
    · -- Witness wNum p a, wNum p b nonparallel for a < b using rx, ry from hW₀_rank2!
      have hea_u : dotProduct (Pi.single a (1 : ℝ)) (Pi.single a 1) = 1 := by simp
      have heb_u : dotProduct (Pi.single b (1 : ℝ)) (Pi.single b 1) = 1 := by simp
      have heab_0 : dotProduct (Pi.single a (1 : ℝ)) (Pi.single b 1) = 0 := by simp [hab.ne]
      obtain ⟨K₁, K₂, s₁, s₂, hs₁, hs₂, hKa, hKb⟩ :=
        exists_two_cayley_pm_orthonormal hea_u heb_u heab_0 hrx_u hry_u hrxy_0
      let p : V := (K₁, K₂)
      refine ⟨p, ?_⟩
      dsimp [f]; intro h0
      have hwa := hw_scale p a
      have hwb := hw_scale p b
      rw [hKa, Matrix.mulVec_smul] at hwa
      rw [hKb, Matrix.mulVec_smul] at hwb
      have hs1_2 : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
      have hs2_2 : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
      have hnp_pm : dotProduct (s₁ • (W₀ᵀ *ᵥ rx)) (s₁ • (W₀ᵀ *ᵥ rx)) *
          dotProduct (s₂ • (W₀ᵀ *ᵥ ry)) (s₂ • (W₀ᵀ *ᵥ ry)) -
          (dotProduct (s₁ • (W₀ᵀ *ᵥ rx)) (s₂ • (W₀ᵀ *ᵥ ry))) ^ 2 =
          dotProduct (W₀ᵀ *ᵥ rx) (W₀ᵀ *ᵥ rx) * dotProduct (W₀ᵀ *ᵥ ry) (W₀ᵀ *ᵥ ry) -
          (dotProduct (W₀ᵀ *ᵥ rx) (W₀ᵀ *ᵥ ry)) ^ 2 := by
        simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> ring
      rw [hwa, hwb] at hnp_pm
      simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul] at hnp_pm
      have hzero_lhs : (((1 + p.2.1).det * (1 + p.1.1).det)⁻¹ *
            (((1 + p.2.1).det * (1 + p.1.1).det)⁻¹ * dotProduct (wNum p a) (wNum p a))) *
          (((1 + p.2.1).det * (1 + p.1.1).det)⁻¹ *
            (((1 + p.2.1).det * (1 + p.1.1).det)⁻¹ * dotProduct (wNum p b) (wNum p b))) -
          (((1 + p.2.1).det * (1 + p.1.1).det)⁻¹ *
            (((1 + p.2.1).det * (1 + p.1.1).det)⁻¹ * dotProduct (wNum p a) (wNum p b))) ^ 2 = 0 := by
        linear_combination (((1 + p.2.1).det * (1 + p.1.1).det)⁻¹) ^ 4 * h0
      linarith
  obtain ⟨p, hp⟩ := exists_forall_ne_zero_of_isLinePoly Finset.univ f hpoly hne
  let R : Matrix (Fin T) (Fin T) ℝ := cayley p.2.1 * cayley p.1.1
  have hR1 := cayley_orthogonal p.1.2
  have hR2 := cayley_orthogonal p.2.2
  have hRtR : Rᵀ * R = 1 := by
    calc Rᵀ * R = (cayley p.1.1)ᵀ * ((cayley p.2.1)ᵀ * cayley p.2.1) * cayley p.1.1 := by
            simp only [R, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hR2.1, Matrix.mul_one, hR1.1]
  have hRRt : R * Rᵀ = 1 := mul_eq_one_comm.mp hRtR
  let W : Matrix (Fin T) (Fin r) ℝ := Rᵀ * W₀
  let c : ℝ := ((1 + p.2.1).det * (1 + p.1.1).det)⁻¹
  have hc_ne : c ≠ 0 := hdet_prod_ne p
  have hW_row : ∀ a : Fin T, W a = c • wNum p a := by
    intro a
    have hrow : W a = W₀ᵀ *ᵥ (R *ᵥ (Pi.single a 1)) := by
      ext m
      simp [W, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_comm]
    rw [hrow]
    exact hw_scale p a
  have hWM_nz : ∀ (a : Fin T) (i : Fin s), dotProduct (W a) (M i) ≠ 0 := by
    intro a i
    rw [hW_row a, smul_dotProduct, smul_eq_mul]
    exact mul_ne_zero hc_ne (hp (Sum.inl (Sum.inl (a, i))) (Finset.mem_univ _))
  have hW_pos : ∀ a : Fin T, 0 < dotProduct (W a) (W a) := by
    intro a
    let i₀ : Fin s := ⟨0, hs_pos⟩
    have hnz : W a ≠ 0 := fun h0 => hWM_nz a i₀ (by rw [h0, zero_dotProduct])
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hnz
    have hle : W a m * W a m ≤ dotProduct (W a) (W a) :=
      Finset.single_le_sum (fun k _ => mul_self_nonneg _) (Finset.mem_univ m)
    linarith [mul_self_pos.mpr hm]
  have hWM_np : ∀ (a : Fin T) (i : Fin s),
      (dotProduct (W a) (M i)) ^ 2 < dotProduct (W a) (W a) * dotProduct (M i) (M i) := by
    intro a i
    have hne_ai := hp (Sum.inl (Sum.inr (a, i))) (Finset.mem_univ _)
    dsimp [f] at hne_ai
    have hgt : 0 < dotProduct (M i) (M i) * dotProduct (wNum p a) (wNum p a) -
        (dotProduct (M i) (wNum p a)) ^ 2 :=
      lt_of_le_of_ne (cs_nonneg (M i) (wNum p a)) (Ne.symm hne_ai)
    have hsc : dotProduct (W a) (W a) * dotProduct (M i) (M i) - (dotProduct (W a) (M i)) ^ 2 =
        c ^ 2 * (dotProduct (M i) (M i) * dotProduct (wNum p a) (wNum p a) -
          (dotProduct (M i) (wNum p a)) ^ 2) := by
      rw [hW_row a, dotProduct_smul, smul_dotProduct, smul_dotProduct,
          dotProduct_comm (wNum p a) (M i), smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    nlinarith [sq_pos_of_ne_zero hc_ne]
  have hWW_lt : ∀ a b : Fin T, a < b →
      dotProduct (W a) (W b) ≠ 0 ∧
      (dotProduct (W a) (W b)) ^ 2 < dotProduct (W a) (W a) * dotProduct (W b) (W b) := by
    intro a b hab
    refine ⟨?_, ?_⟩
    · rw [hW_row a, hW_row b, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      exact mul_ne_zero hc_ne (mul_ne_zero hc_ne
        (hp (Sum.inr (Sum.inl ⟨(a, b), hab⟩)) (Finset.mem_univ _)))
    · have hne_ab := hp (Sum.inr (Sum.inr ⟨(a, b), hab⟩)) (Finset.mem_univ _)
      dsimp [f] at hne_ab
      have hgt : 0 < dotProduct (wNum p a) (wNum p a) * dotProduct (wNum p b) (wNum p b) -
          (dotProduct (wNum p a) (wNum p b)) ^ 2 :=
        lt_of_le_of_ne (cs_nonneg (wNum p a) (wNum p b)) (Ne.symm hne_ab)
      have hsc : dotProduct (W a) (W a) * dotProduct (W b) (W b) - (dotProduct (W a) (W b)) ^ 2 =
          c ^ 4 * (dotProduct (wNum p a) (wNum p a) * dotProduct (wNum p b) (wNum p b) -
            (dotProduct (wNum p a) (wNum p b)) ^ 2) := by
        rw [hW_row a, hW_row b]
        simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      have hc4_pos : 0 < c ^ 4 := by
        have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
        nlinarith
      nlinarith
  refine ⟨R, hRtR, hRRt, hW_pos, hWM_nz, hWM_np, ?_, ?_⟩
  · intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact (hWW_lt a b hlt).1
    · exact False.elim (hab rfl)
    · rw [dotProduct_comm]; exact (hWW_lt b a hgt).1
  · intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact (hWW_lt a b hlt).2
    · exact False.elim (hab rfl)
    · rw [dotProduct_comm (W a) (W b), mul_comm (dotProduct (W a) (W a))]
      exact (hWW_lt b a hgt).2

/-! ### Assembling `IsGoodProj` from Weighted Core + Completion Frame `W` -/

lemma goodProj_of_completion_frame {s r T : ℕ} (hr3 : 3 ≤ r) (hrs : r ≤ s) (hT3 : 3 ≤ T)
    {F : SimpleGraph (Fin s)} {H₀ : SimpleGraph (Fin (s + T))}
    (hH₀_11 : ∀ i j : Fin s, H₀.Adj (Fin.castAdd T i) (Fin.castAdd T j) ↔ F.Adj i j)
    (hH₀_12 : ∀ (i : Fin s) (a : Fin T), ¬ H₀.Adj (Fin.castAdd T i) (Fin.natAdd s a))
    (hH₀_22 : ∀ a b : Fin T, ¬ H₀.Adj (Fin.natAdd s a) (Fin.natAdd s b))
    {M : Matrix (Fin s) (Fin r) ℝ} (hM : IsCoreGram F M) (hsf : IsStressFree F M)
    {w : Fin s → ℝ} (hw_pos : ∀ i : Fin s, 0 < w i)
    {α : ℝ} (hα_pos : 0 < α)
    {W : Matrix (Fin T) (Fin r) ℝ}
    (hWtW : Wᵀ * W = α • (1 : Matrix (Fin r) (Fin r) ℝ) -
      Mᵀ * Matrix.diagonal w * M)
    (hW_pos : ∀ a : Fin T, 0 < dotProduct (W a) (W a))
    (hWM_nz : ∀ (a : Fin T) (i : Fin s), dotProduct (W a) (M i) ≠ 0)
    (hWM_np : ∀ (a : Fin T) (i : Fin s),
      (dotProduct (W a) (M i)) ^ 2 < dotProduct (W a) (W a) * dotProduct (M i) (M i))
    (hWW_nz : ∀ a b : Fin T, a ≠ b → dotProduct (W a) (W b) ≠ 0)
    (hWW_np : ∀ a b : Fin T, a ≠ b →
      (dotProduct (W a) (W b)) ^ 2 < dotProduct (W a) (W a) * dotProduct (W b) (W b))
    (hker_W : (∀ x : Fin r → ℝ, W *ᵥ x = 0 → x = 0) ∨
      (∃ h : Fin r → ℝ, dotProduct h h = 1 ∧
        (Mᵀ * Matrix.diagonal w * M) *ᵥ h = α • h ∧
        ∀ x : Fin r → ℝ, W *ᵥ x = 0 → ∃ c : ℝ, x = c • h)) :
    ∃ P : Matrix (Fin (s + T)) (Fin (s + T)) ℝ, IsGoodProj H₀ P := by
  classical
  let c : Fin s → ℝ := fun i => Real.sqrt (w i)
  have hc_pos : ∀ i : Fin s, 0 < c i := fun i => Real.sqrt_pos.mpr (hw_pos i)
  have hc_sq : ∀ i : Fin s, c i * c i = w i := fun i => Real.mul_self_sqrt (hw_pos i).le
  let Mw : Matrix (Fin s) (Fin r) ℝ := Matrix.of fun i m => c i * M i m
  have hMw_sf : IsStressFree F Mw := hsf.scaleRows fun i => (hc_pos i).ne'
  have hMw_gram : Mwᵀ * Mw = Mᵀ * Matrix.diagonal w * M := by
    ext m₁ m₂
    simp only [Mw, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc (c i * M i m₁) * (c i * M i m₂) = (c i * c i) * M i m₁ * M i m₂ := by ring
      _ = M i m₁ * w i * M i m₂ := by rw [hc_sq i]; ring
  let sα_inv : ℝ := (Real.sqrt α)⁻¹
  have hsα_pos : 0 < sα_inv := inv_pos.mpr (Real.sqrt_pos.mpr hα_pos)
  have hsα_sq : sα_inv * sα_inv = α⁻¹ := by
    dsimp [sα_inv]; rw [← mul_inv, Real.mul_self_sqrt hα_pos.le]
  let U : Matrix (Fin (s + T)) (Fin r) ℝ :=
    Matrix.of (Fin.addCases (fun i => sα_inv • Mw i) (fun a => sα_inv • W a))
  have hU_1 : ∀ i : Fin s, U (Fin.castAdd T i) = sα_inv • Mw i := fun i => by ext m; simp [U]
  have hU_2 : ∀ a : Fin T, U (Fin.natAdd s a) = sα_inv • W a := fun a => by ext m; simp [U]
  have hUtU : Uᵀ * U = 1 := by
    ext m₁ m₂
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    have hs1 : ∑ i : Fin s, Uᵀ m₁ (Fin.castAdd T i) * U (Fin.castAdd T i) m₂ =
        α⁻¹ * (Mwᵀ * Mw) m₁ m₂ := by
      simp only [Matrix.transpose_apply, hU_1, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc (sα_inv * Mw i m₁) * (sα_inv * Mw i m₂) = (sα_inv * sα_inv) * (Mw i m₁ * Mw i m₂) := by ring
        _ = α⁻¹ * (Mw i m₁ * Mw i m₂) := by rw [hsα_sq]
    have hs2 : ∑ a : Fin T, Uᵀ m₁ (Fin.natAdd s a) * U (Fin.natAdd s a) m₂ =
        α⁻¹ * (Wᵀ * W) m₁ m₂ := by
      simp only [Matrix.transpose_apply, hU_2, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      calc (sα_inv * W a m₁) * (sα_inv * W a m₂) = (sα_inv * sα_inv) * (W a m₁ * W a m₂) := by ring
        _ = α⁻¹ * (W a m₁ * W a m₂) := by rw [hsα_sq]
    rw [hs1, hs2, hMw_gram, hWtW]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    calc α⁻¹ * (Mᵀ * Matrix.diagonal w * M) m₁ m₂ +
          α⁻¹ * (α * (1 : Matrix (Fin r) (Fin r) ℝ) m₁ m₂ - (Mᵀ * Matrix.diagonal w * M) m₁ m₂)
        = (α⁻¹ * α) * (1 : Matrix (Fin r) (Fin r) ℝ) m₁ m₂ := by ring
      _ = (1 : Matrix (Fin r) (Fin r) ℝ) m₁ m₂ := by rw [inv_mul_cancel₀ hα_pos.ne', one_mul]
  let P : Matrix (Fin (s + T)) (Fin (s + T)) ℝ := U * Uᵀ
  have hP_entry : ∀ p q : Fin (s + T), P p q = dotProduct (U p) (U q) := fun p q => by
    simp [P, Matrix.mul_apply, dotProduct]
  have hP_symm : P.IsSymm := by
    ext p q; simp [P, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  have hP_idem : P * P = P := by
    calc (U * Uᵀ) * (U * Uᵀ)
        = U * (Uᵀ * U) * Uᵀ := by
            rw [← Matrix.mul_assoc (U * Uᵀ) U Uᵀ, Matrix.mul_assoc U Uᵀ U]
      _ = U * Uᵀ := by rw [hUtU, Matrix.mul_one]
  have hP_trace : P.trace = (r : ℝ) := by
    calc (U * Uᵀ).trace = (Uᵀ * U).trace := Matrix.trace_mul_comm U Uᵀ
      _ = (1 : Matrix (Fin r) (Fin r) ℝ).trace := by rw [hUtU]
      _ = (r : ℝ) := by simp [Matrix.trace]
  have hMw_row : ∀ i : Fin s, Mw i = c i • M i := fun i => by ext m; rfl
  refine ⟨P, {
    symm := hP_symm
    idem := hP_idem
    trace_ge := by
      rw [hP_trace]; exact_mod_cast hr3
    trace_le := by
      rw [hP_trace]
      have hle_nat : r + 1 ≤ s + T := by omega
      have hle_real : (r : ℝ) + 1 ≤ ((s + T : ℕ) : ℝ) := by exact_mod_cast hle_nat
      linarith
    diag_pos := fun p => by
      rw [hP_entry]
      rcases fin_eq_castAdd_or_natAdd p with ⟨i, rfl⟩ | ⟨a, rfl⟩
      · rw [hU_1, hMw_row, smul_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        exact mul_pos (mul_pos hsα_pos (hc_pos i))
          (mul_pos (mul_pos hsα_pos (hc_pos i)) (hM.row_norm_pos i))
      · rw [hU_2, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        exact mul_pos hsα_pos (mul_pos hsα_pos (hW_pos a))
    nonpar := fun p q hpq => by
      rw [hP_entry, hP_entry, hP_entry]
      rcases fin_eq_castAdd_or_natAdd p with ⟨i, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases fin_eq_castAdd_or_natAdd q with ⟨j, rfl⟩ | ⟨b, rfl⟩
      · have hij : i ≠ j := fun h => hpq (congrArg (Fin.castAdd T) h)
        rw [hU_1, hU_1, hMw_row, hMw_row]
        simp only [smul_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hpos_f : 0 < (sα_inv * c i) ^ 2 * (sα_inv * c j) ^ 2 :=
          mul_pos (sq_pos_of_pos (mul_pos hsα_pos (hc_pos i)))
            (sq_pos_of_pos (mul_pos hsα_pos (hc_pos j)))
        have hid : (sα_inv * c i * (sα_inv * c i * dotProduct (M i) (M i))) *
            (sα_inv * c j * (sα_inv * c j * dotProduct (M j) (M j))) -
            (sα_inv * c j * (sα_inv * c i * dotProduct (M i) (M j))) ^ 2 =
            ((sα_inv * c i) ^ 2 * (sα_inv * c j) ^ 2) *
              (dotProduct (M i) (M i) * dotProduct (M j) (M j) - (dotProduct (M i) (M j)) ^ 2) := by ring
        nlinarith [hM.nonpar i j hij]
      · rw [hU_1, hU_2, hMw_row]
        simp only [smul_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          dotProduct_comm (M i) (W b)]
        have hpos_f : 0 < (sα_inv * c i) ^ 2 * sα_inv ^ 2 :=
          mul_pos (sq_pos_of_pos (mul_pos hsα_pos (hc_pos i))) (sq_pos_of_pos hsα_pos)
        have hid : (sα_inv * c i * (sα_inv * c i * dotProduct (M i) (M i))) *
            (sα_inv * (sα_inv * dotProduct (W b) (W b))) -
            (sα_inv * (sα_inv * c i * dotProduct (W b) (M i))) ^ 2 =
            ((sα_inv * c i) ^ 2 * sα_inv ^ 2) *
              (dotProduct (W b) (W b) * dotProduct (M i) (M i) - (dotProduct (W b) (M i)) ^ 2) := by ring
        nlinarith [hWM_np b i]
      · rw [hU_2, hU_1, hMw_row]
        simp only [smul_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hpos_f : 0 < sα_inv ^ 2 * (sα_inv * c j) ^ 2 :=
          mul_pos (sq_pos_of_pos hsα_pos) (sq_pos_of_pos (mul_pos hsα_pos (hc_pos j)))
        have hid : (sα_inv * (sα_inv * dotProduct (W a) (W a))) *
            (sα_inv * c j * (sα_inv * c j * dotProduct (M j) (M j))) -
            (sα_inv * c j * (sα_inv * dotProduct (W a) (M j))) ^ 2 =
            (sα_inv ^ 2 * (sα_inv * c j) ^ 2) *
              (dotProduct (W a) (W a) * dotProduct (M j) (M j) - (dotProduct (W a) (M j)) ^ 2) := by ring
        nlinarith [hWM_np a j]
      · have hab : a ≠ b := fun h => hpq (congrArg (Fin.natAdd s) h)
        rw [hU_2, hU_2]
        simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hpos_f : 0 < sα_inv ^ 2 * sα_inv ^ 2 :=
          mul_pos (sq_pos_of_pos hsα_pos) (sq_pos_of_pos hsα_pos)
        have hid : (sα_inv * (sα_inv * dotProduct (W a) (W a))) *
            (sα_inv * (sα_inv * dotProduct (W b) (W b))) -
            (sα_inv * (sα_inv * dotProduct (W a) (W b))) ^ 2 =
            (sα_inv ^ 2 * sα_inv ^ 2) *
              (dotProduct (W a) (W a) * dotProduct (W b) (W b) - (dotProduct (W a) (W b)) ^ 2) := by ring
        nlinarith [hWW_np a b hab]
    support := fun p q hpq => by
      rw [hP_entry]
      rcases fin_eq_castAdd_or_natAdd p with ⟨i, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases fin_eq_castAdd_or_natAdd q with ⟨j, rfl⟩ | ⟨b, rfl⟩
      · have hij : i ≠ j := fun h => hpq (congrArg (Fin.castAdd T) h)
        rw [hU_1, hU_1, hMw_row, hMw_row, hH₀_11]
        simp only [smul_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_eq_zero,
          hsα_pos.ne', (hc_pos i).ne', (hc_pos j).ne', false_or]
        exact hM.support i j hij
      · rw [hU_1, hU_2, hMw_row]
        simp only [smul_smul, dotProduct_smul, smul_dotProduct, dotProduct_comm (M i) (W b),
          smul_eq_mul, mul_eq_zero, hsα_pos.ne', (hc_pos i).ne', false_or]
        exact ⟨fun h0 => False.elim (hWM_nz b i h0), fun hadj => False.elim (hH₀_12 i b hadj)⟩
      · rw [hU_2, hU_1, hMw_row, H₀.adj_comm]
        simp only [smul_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_eq_zero,
          hsα_pos.ne', (hc_pos j).ne', false_or]
        exact ⟨fun h0 => False.elim (hWM_nz a j h0), fun hadj => False.elim (hH₀_12 j a hadj)⟩
      · have hab : a ≠ b := fun h => hpq (congrArg (Fin.natAdd s) h)
        rw [hU_2, hU_2]
        simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_eq_zero, hsα_pos.ne', false_or]
        exact ⟨fun h0 => False.elim (hWW_nz a b hab h0), fun hadj => False.elim (hH₀_22 a b hadj)⟩
    ssp := by
      intro X hXsymm hXdiag hXsupp hXP
      have hX_12 : ∀ (i : Fin s) (a : Fin T), X (Fin.castAdd T i) (Fin.natAdd s a) = 0 :=
        fun i a => hXsupp _ _ (hH₀_12 i a)
      have hX_21 : ∀ (a : Fin T) (i : Fin s), X (Fin.natAdd s a) (Fin.castAdd T i) = 0 :=
        fun a i => hXsupp _ _ (fun h => hH₀_12 i a h.symm)
      have hX_22 : ∀ a b : Fin T, X (Fin.natAdd s a) (Fin.natAdd s b) = 0 :=
        fun a b => hXsupp _ _ (hH₀_22 a b)
      let X₀ : Matrix (Fin s) (Fin s) ℝ :=
        Matrix.of fun i j => X (Fin.castAdd T i) (Fin.castAdd T j)
      have hX₀_symm : X₀.IsSymm := by
        ext i j; exact congrArg (fun Z => Z (Fin.castAdd T i) (Fin.castAdd T j)) hXsymm
      have hX₀_diag : ∀ i, X₀ i i = 0 := fun i => hXdiag (Fin.castAdd T i)
      have hX₀_supp : ∀ i j, ¬ F.Adj i j → X₀ i j = 0 := fun i j hn =>
        hXsupp _ _ (by rwa [hH₀_11])
      -- From X * (U * Uᵀ) = (U * Uᵀ) * X and Uᵀ * U = 1, we get X * U = U * B where B = Uᵀ * X * U!
      let B : Matrix (Fin r) (Fin r) ℝ := Uᵀ * X * U
      have hB_symm : B.IsSymm := by
        dsimp [B]
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            hXsymm.eq, Matrix.mul_assoc]
      have hXU : X * U = U * B := by
        have hmul := congrArg (· * U) hXP
        dsimp [P, B] at hmul ⊢
        calc X * U = X * (U * (Uᵀ * U)) := by rw [hUtU, Matrix.mul_one]
          _ = (X * (U * Uᵀ)) * U := by
                rw [← Matrix.mul_assoc U Uᵀ U, ← Matrix.mul_assoc X (U * Uᵀ) U]
          _ = ((U * Uᵀ) * X) * U := hmul
          _ = U * (Uᵀ * X * U) := by
                rw [Matrix.mul_assoc U Uᵀ X, Matrix.mul_assoc U (Uᵀ * X) U]
      -- Top block of X * U = U * B gives X₀ * Mw = Mw * B; bottom block gives W * B = 0!
      have hX₀Mw : X₀ * Mw = Mw * B := by
        ext i m
        have heq := congrArg (fun Z => Z (Fin.castAdd T i) m) hXU
        simp only [Matrix.mul_apply, Fin.sum_univ_add, hX_12 i, zero_mul,
          Finset.sum_const_zero, add_zero] at heq
        have hL : ∑ j : Fin s, X (Fin.castAdd T i) (Fin.castAdd T j) * U (Fin.castAdd T j) m =
            sα_inv * (X₀ * Mw) i m := by
          simp only [hU_1, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, X₀, Matrix.of_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hR : ∑ k : Fin r, U (Fin.castAdd T i) k * B k m = sα_inv * (Mw * B) i m := by
          simp only [hU_1, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hL, hR] at heq
        exact mul_left_cancel₀ hsα_pos.ne' heq
      have hWB : W * B = 0 := by
        ext a m
        have heq := congrArg (fun Z => Z (Fin.natAdd s a) m) hXU
        simp only [Matrix.mul_apply, Fin.sum_univ_add, hX_21 a, hX_22 a, zero_mul,
          Finset.sum_const_zero, add_zero] at heq
        have hR : ∑ k : Fin r, U (Fin.natAdd s a) k * B k m = sα_inv * (W * B) a m := by
          simp only [hU_2, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hR] at heq
        exact (mul_eq_zero.mp heq.symm).resolve_left hsα_pos.ne'
      -- Deduce B = 0 in BOTH full-rank and rank-(r-1) cases!
      have hB0 : B = 0 := by
        rcases hker_W with hfullW | ⟨h, hh_u, hh_eig, hker1⟩
        · ext k m
          have hcol : W *ᵥ (fun k' => B k' m) = 0 := by
            ext a; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using
              congrArg (fun Z => Z a m) hWB
          exact congrFun (hfullW _ hcol) k
        · -- Every column of B lies in ker W = ℝ h; since B is symmetric, B = τ • (h hᵀ)!
          have hB_col : ∀ m : Fin r, ∃ τ_m : ℝ, (fun k => B k m) = τ_m • h := by
            intro m
            apply hker1
            ext a
            simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrArg (fun Z => Z a m) hWB
          choose τ_fn hτ_fn using hB_col
          let τ : ℝ := dotProduct h (B *ᵥ h)
          have hB_rank1 : ∀ k m : Fin r, B k m = τ * h k * h m := by
            intro k m
            have hm_eq : ∀ k', B k' m = τ_fn m * h k' := fun k' => by
              simpa using congrFun (hτ_fn m) k'
            -- Symmetry: B k m = B m k = τ_fn k * h m
            have hsym_km : ∀ a b, B a b = B b a := fun a b => congrArg (fun Z => Z b a) hB_symm
            have hBh_all : ∀ m' : Fin r, (B *ᵥ h) m' = τ_fn m' := fun m' => by
              have hm'_eq : ∀ k', B k' m' = τ_fn m' * h k' := fun k' => by
                simpa using congrFun (hτ_fn m') k'
              simp only [Matrix.mulVec, dotProduct]
              calc ∑ k' : Fin r, B m' k' * h k'
                  = ∑ k' : Fin r, (τ_fn m' * h k') * h k' :=
                      Finset.sum_congr rfl fun k' _ => by rw [hsym_km m' k', hm'_eq k']
                _ = τ_fn m' * dotProduct h h := by
                      simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ => by ring
                _ = τ_fn m' := by rw [hh_u, mul_one]
            have hτ_val : τ_fn m = τ * h m := by
              have hτ_def : τ = ∑ m' : Fin r, h m' * (τ_fn m') := by
                simp only [τ, dotProduct, hBh_all]
              -- Also τ_fn m' * h m'' = B m'' m' = B m' m'' = τ_fn m'' * h m'
              calc τ_fn m = τ_fn m * dotProduct h h := by rw [hh_u, mul_one]
                _ = ∑ m' : Fin r, τ_fn m * (h m' * h m') := by
                      simp only [dotProduct, Finset.mul_sum]
                _ = ∑ m' : Fin r, (τ_fn m' * h m) * h m' := by
                      refine Finset.sum_congr rfl fun m' _ => ?_
                      have e1 := hm_eq m'
                      have e2 : B m m' = τ_fn m' * h m := by simpa using congrFun (hτ_fn m') m
                      rw [hsym_km m' m] at e1
                      have : τ_fn m * h m' = τ_fn m' * h m := e1.symm.trans e2
                      linear_combination h m' * this
                _ = τ * h m := by
                      rw [hτ_def, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun m' _ => by ring
            rw [hm_eq k, hτ_val]
            ring
          -- Trace identity: 0 = tr(X₀ * Mw * Mwᵀ) = tr((Mwᵀ * Mw) * B) = τ * α!
          have htr_zero : ((X₀ * Mw) * Mwᵀ).trace = 0 := by
            rw [Matrix.mul_assoc]
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
            by_cases hij : i = j
            · subst hij; rw [hX₀_diag i, zero_mul]
            · by_cases hadj : F.Adj i j
              · have hm0 : dotProduct (M j) (M i) = 0 :=
                  (hM.support j i (Ne.symm hij)).mpr hadj.symm
                have hMw_ji : ∑ m : Fin r, Mw j m * Mwᵀ m i = c j * c i * dotProduct (M j) (M i) := by
                  simp only [Mw, Matrix.transpose_apply, Matrix.of_apply, dotProduct, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun m _ => by ring
                rw [hMw_ji, hm0, mul_zero, mul_zero]
              · rw [hX₀_supp i j hadj, zero_mul]
          have htr_val : ((X₀ * Mw) * Mwᵀ).trace = τ * α := by
            rw [hX₀Mw, Matrix.trace_mul_cycle Mw B Mwᵀ, hMw_gram]
            let Q := Mᵀ * Matrix.diagonal w * M
            change (Q * B).trace = τ * α
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hB_rank1]
            calc ∑ m : Fin r, ∑ k : Fin r, Q m k * (τ * h k * h m)
                = τ * ∑ m : Fin r, h m * (∑ k : Fin r, Q m k * h k) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun m _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => by ring
              _ = τ * dotProduct h (Q *ᵥ h) := rfl
              _ = τ * dotProduct h (α • h) := by rw [hh_eig]
              _ = τ * α := by rw [dotProduct_smul, hh_u, smul_eq_mul, mul_one]
          have hτ0 : τ = 0 := by
            have : τ * α = 0 := htr_val.symm.trans htr_zero
            exact (mul_eq_zero.mp this).resolve_right hα_pos.ne'
          ext k m
          rw [hB_rank1 k m, hτ0, zero_mul, zero_mul, Matrix.zero_apply]
      rw [hB0, Matrix.mul_zero] at hX₀Mw
      have hX₀_0 := hMw_sf X₀ hX₀_symm hX₀_diag hX₀_supp hX₀Mw
      ext p q
      rcases fin_eq_castAdd_or_natAdd p with ⟨i, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases fin_eq_castAdd_or_natAdd q with ⟨j, rfl⟩ | ⟨b, rfl⟩
      · exact congrArg (fun Z => Z i j) hX₀_0
      · simp [hX_12 i b]
      · simp [hX_21 a j]
      · simp [hX_22 a b]
  }⟩

/-! ### Regime 1 (`r ≤ T`) and Regime 2 (`T + 1 = r`) Construction of `(w, α, W₀)` -/

lemma quad_of_rank1_sum {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} {b : Fin r → Fin r → ℝ} {f : Fin r → ℝ}
    (hA : ∀ m₁ m₂ : Fin r, A m₁ m₂ = ∑ k : Fin r, f k * b k m₁ * b k m₂) (v : Fin r → ℝ) :
    dotProduct v (A *ᵥ v) = ∑ k : Fin r, f k * (dotProduct (b k) v) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, hA, sq]
  have hL : ∑ m₁ : Fin r, v m₁ * ∑ m₂ : Fin r, (∑ k : Fin r, f k * b k m₁ * b k m₂) * v m₂ =
      ∑ m₁ : Fin r, ∑ k : Fin r, f k * (b k m₁ * v m₁) * (∑ m₂ : Fin r, b k m₂ * v m₂) := by
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m₂ _ => by ring
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∑ x : Fin r, f k * (b k x * v x) * ∑ m₂ : Fin r, b k m₂ * v m₂ =
      ∑ x : Fin r, ∑ m₂ : Fin r, f k * (b k x * v x) * (b k m₂ * v m₂) :=
    Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  have h2 : f k * ((∑ i : Fin r, b k i * v i) * ∑ m₂ : Fin r, b k m₂ * v m₂) =
      ∑ x : Fin r, ∑ m₂ : Fin r, f k * (b k x * v x) * (b k m₂ * v m₂) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m₂ _ => by ring
  exact h1.trans h2.symm

lemma herm_orth {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.IsHermitian) (k₁ k₂ : Fin r) :
    dotProduct (⇑(hQ.eigenvectorBasis k₁)) (⇑(hQ.eigenvectorBasis k₂)) =
      if k₁ = k₂ then 1 else 0 := by
  have ho := orthonormal_iff_ite.mp hQ.eigenvectorBasis.orthonormal k₁ k₂
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at ho
  exact ho

lemma herm_complete {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.IsHermitian) (m₁ m₂ : Fin r) :
    ∑ k : Fin r, (⇑(hQ.eigenvectorBasis k) : Fin r → ℝ) m₁ *
      (⇑(hQ.eigenvectorBasis k) : Fin r → ℝ) m₂ =
      (1 : Matrix (Fin r) (Fin r) ℝ) m₁ m₂ := by
  let U : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun m k => (⇑(hQ.eigenvectorBasis k) : Fin r → ℝ) m
  have hUtU : Uᵀ * U = 1 := by
    ext k₁ k₂
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    exact herm_orth hQ k₁ k₂
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hm := congrArg (fun Z => Z m₁ m₂) hUUt
  simpa [U, Matrix.mul_apply, Matrix.transpose_apply] using hm

lemma herm_spectral_entry {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.IsHermitian) (m₁ m₂ : Fin r) :
    Q m₁ m₂ = ∑ k : Fin r, hQ.eigenvalues k *
      (⇑(hQ.eigenvectorBasis k) : Fin r → ℝ) m₁ *
      (⇑(hQ.eigenvectorBasis k) : Fin r → ℝ) m₂ := by
  let b : Fin r → Fin r → ℝ := fun k => ⇑(hQ.eigenvectorBasis k)
  let U : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun m k => b k m
  have hUtU : Uᵀ * U = 1 := by
    ext k₁ k₂
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    exact herm_orth hQ k₁ k₂
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hQU : ∀ m k : Fin r, (Q * U) m k = hQ.eigenvalues k * b k m := fun m k => by
    have hm := congrFun (hQ.mulVec_eigenvectorBasis k) m
    simpa [U, b, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hm
  have heq : ((Q * U) * Uᵀ) m₁ m₂ = Q m₁ m₂ := by
    rw [Matrix.mul_assoc, hUUt, Matrix.mul_one]
  rw [← heq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hQU m₁ k]
  simp [U, b, Matrix.transpose_apply]

lemma herm_vec_expand {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.IsHermitian) (v : Fin r → ℝ) :
    v = ∑ k : Fin r, (dotProduct (⇑(hQ.eigenvectorBasis k)) v) •
      (⇑(hQ.eigenvectorBasis k) : Fin r → ℝ) := by
  ext m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
  calc v m = ((1 : Matrix (Fin r) (Fin r) ℝ) *ᵥ v) m := by rw [Matrix.one_mulVec]
    _ = ∑ m₂ : Fin r, (∑ k : Fin r, (⇑(hQ.eigenvectorBasis k) : Fin r → ℝ) m *
          (⇑(hQ.eigenvectorBasis k) : Fin r → ℝ) m₂) * v m₂ := by
          simp only [Matrix.mulVec, dotProduct, ← herm_complete hQ]
    _ = ∑ k : Fin r, (∑ m₂ : Fin r, (⇑(hQ.eigenvectorBasis k) : Fin r → ℝ) m₂ * v m₂) *
          (⇑(hQ.eigenvectorBasis k) : Fin r → ℝ) m := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          exact Finset.sum_congr rfl fun m₂ _ => by ring

lemma herm_quad_expand {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.IsHermitian) (v : Fin r → ℝ) :
    dotProduct v (Q *ᵥ v) = ∑ k : Fin r, hQ.eigenvalues k * (dotProduct (⇑(hQ.eigenvectorBasis k)) v) ^ 2 :=
  quad_of_rank1_sum (herm_spectral_entry hQ) v

lemma herm_parseval {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.IsHermitian) (v : Fin r → ℝ) :
    dotProduct v v = ∑ k : Fin r, (dotProduct (⇑(hQ.eigenvectorBasis k)) v) ^ 2 := by
  have h1 := quad_of_rank1_sum (A := (1 : Matrix (Fin r) (Fin r) ℝ))
    (b := fun k => ⇑(hQ.eigenvectorBasis k)) (f := fun _ => (1 : ℝ))
    (fun m₁ m₂ => by simp [← herm_complete hQ]) v
  simpa [Matrix.one_mulVec] using h1

lemma exists_unit_comb_orth {r : ℕ} {g₁ g₂ : Fin r → ℝ}
    (hg1 : dotProduct g₁ g₁ = 1) (hg2 : dotProduct g₂ g₂ = 1) (hg12 : dotProduct g₁ g₂ = 0)
    (u : Fin r → ℝ) :
    ∃ (c₁ c₂ : ℝ), c₁ ^ 2 + c₂ ^ 2 = 1 ∧
      dotProduct (c₁ • g₁ + c₂ • g₂) (c₁ • g₁ + c₂ • g₂) = 1 ∧
      dotProduct u (c₁ • g₁ + c₂ • g₂) = 0 := by
  have hg21 : dotProduct g₂ g₁ = 0 := dotProduct_comm g₁ g₂ ▸ hg12
  have hnorm_comb : ∀ c₁ c₂ : ℝ,
      dotProduct (c₁ • g₁ + c₂ • g₂) (c₁ • g₁ + c₂ • g₂) = c₁ ^ 2 + c₂ ^ 2 := fun c₁ c₂ => by
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      hg1, hg2, hg12, hg21, smul_eq_mul]
    ring
  by_cases ha1 : dotProduct u g₁ = 0
  · refine ⟨1, 0, by norm_num, ?_, ?_⟩
    · rw [hnorm_comb]; norm_num
    · simp [ha1]
  · let a₁ := dotProduct u g₁
    let a₂ := dotProduct u g₂
    have hpos : 0 < a₂ ^ 2 + a₁ ^ 2 := by
      have : 0 < a₁ ^ 2 := sq_pos_of_ne_zero ha1
      nlinarith [sq_nonneg a₂]
    let nm := Real.sqrt (a₂ ^ 2 + a₁ ^ 2)
    have hnm_pos : 0 < nm := Real.sqrt_pos.mpr hpos
    have hnm_sq : nm ^ 2 = a₂ ^ 2 + a₁ ^ 2 := Real.sq_sqrt hpos.le
    let c₁ := a₂ / nm
    let c₂ := - a₁ / nm
    have hcsq : c₁ ^ 2 + c₂ ^ 2 = 1 := by
      dsimp [c₁, c₂]
      rw [div_pow, div_pow, ← add_div, neg_sq, hnm_sq, div_self hpos.ne']
    refine ⟨c₁, c₂, hcsq, (hnorm_comb c₁ c₂).trans hcsq, ?_⟩
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    change c₁ * a₁ + c₂ * a₂ = 0
    dsimp [c₁, c₂]
    field_simp [hnm_pos.ne']
    ring

lemma orthonormal_pair_of_orth_diff_norm {T r : ℕ} (W₀ : Matrix (Fin T) (Fin r) ℝ)
    {p q : Fin T} (hpq : p ≠ q)
    (horth : dotProduct (W₀ p) (W₀ q) = 0)
    (hdiff : dotProduct (W₀ p) (W₀ p) ≠ dotProduct (W₀ q) (W₀ q)) :
    ∃ x y : Fin T → ℝ,
      dotProduct x x = 1 ∧ dotProduct y y = 1 ∧ dotProduct x y = 0 ∧
      dotProduct (W₀ᵀ *ᵥ x) (W₀ᵀ *ᵥ y) ≠ 0 := by
  have hrow : ∀ t : Fin T, W₀ᵀ *ᵥ (Pi.single t (1 : ℝ)) = W₀ t := fun t => by
    ext m; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  let s2 : ℝ := (Real.sqrt 2)⁻¹
  have hs2_sq : s2 * s2 = 1 / 2 := by
    dsimp [s2]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let ep : Fin T → ℝ := Pi.single p 1
  let eq : Fin T → ℝ := Pi.single q 1
  have hep : dotProduct ep ep = 1 := by simp [ep]
  have heq : dotProduct eq eq = 1 := by simp [eq]
  have hepq : dotProduct ep eq = 0 := by simp [ep, eq, hpq]
  have heqp : dotProduct eq ep = 0 := by simp [ep, eq, hpq.symm]
  let x : Fin T → ℝ := s2 • ep + s2 • eq
  let y : Fin T → ℝ := s2 • ep - s2 • eq
  have hx_u : dotProduct x x = 1 := by
    simp only [x, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      hep, heq, hepq, heqp, smul_eq_mul]
    linarith [hs2_sq]
  have hy_u : dotProduct y y = 1 := by
    simp only [y, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      hep, heq, hepq, heqp, smul_eq_mul]
    linarith [hs2_sq]
  have hxy_0 : dotProduct x y = 0 := by
    simp only [x, y, dotProduct_sub, add_dotProduct,
      dotProduct_smul, smul_dotProduct, hep, heq, hepq, heqp, smul_eq_mul]
    ring
  have hWx : W₀ᵀ *ᵥ x = s2 • W₀ p + s2 • W₀ q := by
    simp [x, ep, eq, Matrix.mulVec_add, Matrix.mulVec_smul, hrow]
  have hWy : W₀ᵀ *ᵥ y = s2 • W₀ p - s2 • W₀ q := by
    simp [y, ep, eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hrow]
  have horth' : dotProduct (W₀ q) (W₀ p) = 0 := dotProduct_comm (W₀ p) (W₀ q) ▸ horth
  refine ⟨x, y, hx_u, hy_u, hxy_0, ?_⟩
  rw [hWx, hWy]
  simp only [dotProduct_sub, add_dotProduct,
    dotProduct_smul, smul_dotProduct, horth, horth', smul_eq_mul]
  have hval : s2 * (s2 * dotProduct (W₀ p) (W₀ p) + s2 * 0) -
      s2 * (s2 * 0 + s2 * dotProduct (W₀ q) (W₀ q)) =
      (s2 * s2) * (dotProduct (W₀ p) (W₀ p) - dotProduct (W₀ q) (W₀ q)) := by ring
  rw [hval, hs2_sq]
  intro h0
  apply hdiff
  linarith

lemma build_W0_full_rank {s r T : ℕ} (hs_pos : 0 < s) (hr3 : 3 ≤ r) (hrT : r ≤ T)
    {F : SimpleGraph (Fin s)} {M : Matrix (Fin s) (Fin r) ℝ}
    (hM : IsCoreGram F M) (_hfull : ∀ x : Fin r → ℝ, M *ᵥ x = 0 → x = 0) :
    ∃ (w : Fin s → ℝ) (α : ℝ) (W₀ : Matrix (Fin T) (Fin r) ℝ),
      (∀ i : Fin s, 0 < w i) ∧ 0 < α ∧
      W₀ᵀ * W₀ = α • (1 : Matrix (Fin r) (Fin r) ℝ) - Mᵀ * Matrix.diagonal w * M ∧
      (∀ x : Fin r → ℝ, W₀ *ᵥ x = 0 → x = 0) ∧
      (∃ x y : Fin T → ℝ,
        dotProduct x x = 1 ∧ dotProduct y y = 1 ∧ dotProduct x y = 0 ∧
        0 < dotProduct (W₀ᵀ *ᵥ x) (W₀ᵀ *ᵥ x) * dotProduct (W₀ᵀ *ᵥ y) (W₀ᵀ *ᵥ y) -
            (dotProduct (W₀ᵀ *ᵥ x) (W₀ᵀ *ᵥ y)) ^ 2) ∧
      (∃ x y : Fin T → ℝ,
        dotProduct x x = 1 ∧ dotProduct y y = 1 ∧ dotProduct x y = 0 ∧
        dotProduct (W₀ᵀ *ᵥ x) (W₀ᵀ *ᵥ y) ≠ 0) := by
  classical
  let Q₁ : Matrix (Fin r) (Fin r) ℝ := Mᵀ * M
  have hQ₁_symm : Q₁.IsSymm := by
    ext a b; simp [Q₁, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  have hQ₁_herm : Q₁.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hQ₁_symm
  let k₀_r : Fin r := ⟨0, by omega⟩
  let k₁_r : Fin r := ⟨1, by omega⟩
  let i₀ : Fin s := ⟨0, hs_pos⟩
  have hex_w : ∃ w : Fin s → ℝ, (∀ i, 0 < w i) ∧
      (T = r → ∃ u z : Fin r → ℝ, dotProduct u u = 1 ∧ dotProduct z z = 1 ∧
        dotProduct u ((Mᵀ * Matrix.diagonal w * M) *ᵥ u) ≠
        dotProduct z ((Mᵀ * Matrix.diagonal w * M) *ᵥ z)) := by
    by_cases hsc : ∀ k : Fin r, hQ₁_herm.eigenvalues k = hQ₁_herm.eigenvalues k₀_r
    · let c_ev := hQ₁_herm.eigenvalues k₀_r
      have hQ₁_eq : Q₁ = c_ev • (1 : Matrix (Fin r) (Fin r) ℝ) := by
        ext m₁ m₂
        rw [herm_spectral_entry hQ₁_herm m₁ m₂]
        simp only [hsc, Matrix.smul_apply, smul_eq_mul, ← herm_complete hQ₁_herm m₁ m₂, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      let w : Fin s → ℝ := fun i => if i = i₀ then 2 else 1
      have hw_pos : ∀ i, 0 < w i := fun i => by by_cases hi : i = i₀ <;> simp [w, hi]
      refine ⟨w, hw_pos, fun _ => ?_⟩
      have hQ_quad : ∀ v : Fin r → ℝ,
          dotProduct v ((Mᵀ * Matrix.diagonal w * M) *ᵥ v) =
          c_ev * dotProduct v v + (dotProduct (M i₀) v) ^ 2 := by
        intro v
        have hsplit : Mᵀ * Matrix.diagonal w * M =
            Q₁ + Matrix.of (fun a b => M i₀ a * M i₀ b) := by
          ext a b
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Q₁, Matrix.add_apply,
            Matrix.of_apply]
          have hdiff : ∀ i : Fin s, M i a * w i * M i b =
              M i a * M i b + (if i = i₀ then M i₀ a * M i₀ b else 0) := by
            intro i
            by_cases hi : i = i₀
            · subst hi; simp [w]; ring
            · simp [w, hi]
          simp_rw [hdiff, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsplit, Matrix.add_mulVec, dotProduct_add, hQ₁_eq, Matrix.smul_mulVec,
            Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        congr 1
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      let nm := Real.sqrt (dotProduct (M i₀) (M i₀))
      have hnm_pos : 0 < nm := Real.sqrt_pos.mpr (hM.row_norm_pos i₀)
      let u : Fin r → ℝ := nm⁻¹ • M i₀
      have hu_u : dotProduct u u = 1 := by
        simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq : nm ^ 2 = dotProduct (M i₀) (M i₀) := Real.sq_sqrt (hM.row_norm_pos i₀).le
        rw [← hsq]; field_simp [hnm_pos.ne']
      let e₀ : Fin r → ℝ := Pi.single k₀_r 1
      let e₁ : Fin r → ℝ := Pi.single k₁_r 1
      have hk01 : k₀_r ≠ k₁_r := by simp [k₀_r, k₁_r]
      let z_raw : Fin r → ℝ :=
        if M i₀ k₀_r = 0 ∧ M i₀ k₁_r = 0 then e₀
        else (- M i₀ k₁_r) • e₀ + (M i₀ k₀_r) • e₁
      have hz_orth : dotProduct (M i₀) z_raw = 0 := by
        by_cases h01 : M i₀ k₀_r = 0 ∧ M i₀ k₁_r = 0
        · simp [z_raw, h01, e₀]
        · simp only [z_raw, h01, ↓reduceIte, e₀, e₁, dotProduct_add, dotProduct_smul,
            dotProduct_single, mul_one, smul_eq_mul]; ring
      have hz_pos : 0 < dotProduct z_raw z_raw := by
        have he00 : dotProduct e₀ e₀ = 1 := by simp [e₀]
        have he11 : dotProduct e₁ e₁ = 1 := by simp [e₁]
        have he01 : dotProduct e₀ e₁ = 0 := by simp [e₀, e₁, hk01]
        have he10 : dotProduct e₁ e₀ = 0 := by simp [e₀, e₁, hk01.symm]
        by_cases h01 : M i₀ k₀_r = 0 ∧ M i₀ k₁_r = 0
        · simp [z_raw, h01, he00]
        · simp only [z_raw, h01, ↓reduceIte, dotProduct_add, add_dotProduct,
            dotProduct_smul, smul_dotProduct, he00, he11, he01, he10,
            smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
          by_cases hm0 : M i₀ k₀_r = 0
          · have hm1 : M i₀ k₁_r ≠ 0 := fun h1 => h01 ⟨hm0, h1⟩
            nlinarith [sq_pos_of_ne_zero hm1]
          · nlinarith [sq_pos_of_ne_zero hm0]
      let nz := Real.sqrt (dotProduct z_raw z_raw)
      have hnz_pos : 0 < nz := Real.sqrt_pos.mpr hz_pos
      let z : Fin r → ℝ := nz⁻¹ • z_raw
      have hz_u : dotProduct z z = 1 := by
        simp only [z, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq : nz ^ 2 = dotProduct z_raw z_raw := Real.sq_sqrt hz_pos.le
        rw [← hsq]; field_simp [hnz_pos.ne']
      refine ⟨u, z, hu_u, hz_u, ?_⟩
      rw [hQ_quad u, hQ_quad z, hu_u, hz_u]
      have hMu_pos : 0 < (dotProduct (M i₀) u) ^ 2 := by
        have hMu : dotProduct (M i₀) u = nm := by
          simp only [u, dotProduct_smul, smul_eq_mul]
          have hsq : nm * nm = dotProduct (M i₀) (M i₀) := Real.mul_self_sqrt (hM.row_norm_pos i₀).le
          rw [← hsq]; field_simp [hnm_pos.ne']
        rw [hMu]; exact sq_pos_of_pos hnm_pos
      have hMz0 : dotProduct (M i₀) z = 0 := by simp [z, dotProduct_smul, hz_orth]
      rw [hMz0]; nlinarith
    · push Not at hsc
      obtain ⟨k_diff, hk_diff⟩ := hsc
      let w : Fin s → ℝ := fun _ => 1
      refine ⟨w, fun _ => zero_lt_one, fun _ => ?_⟩
      have hQ_eq : Mᵀ * Matrix.diagonal w * M = Q₁ := by simp [w, Q₁]
      rw [hQ_eq]
      let u := ⇑(hQ₁_herm.eigenvectorBasis k_diff)
      let z := ⇑(hQ₁_herm.eigenvectorBasis k₀_r)
      have ho := herm_orth hQ₁_herm
      refine ⟨u, z, by simpa [u] using ho k_diff k_diff, by simpa [z] using ho k₀_r k₀_r, ?_⟩
      have huQ : Q₁ *ᵥ u = (hQ₁_herm.eigenvalues k_diff) • u := hQ₁_herm.mulVec_eigenvectorBasis k_diff
      have hzQ : Q₁ *ᵥ z = (hQ₁_herm.eigenvalues k₀_r) • z := hQ₁_herm.mulVec_eigenvectorBasis k₀_r
      rw [huQ, hzQ, dotProduct_smul, dotProduct_smul,
          show dotProduct u u = 1 by simpa [u] using ho k_diff k_diff,
          show dotProduct z z = 1 by simpa [z] using ho k₀_r k₀_r,
          smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      exact hk_diff
  obtain ⟨w, hw_pos, hw_nonsc⟩ := hex_w
  let Q : Matrix (Fin r) (Fin r) ℝ := Mᵀ * Matrix.diagonal w * M
  have hQ_symm : Q.IsSymm := by
    ext a b
    simp only [Q, Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hQ_herm : Q.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hQ_symm
  let ev : Fin r → ℝ := hQ_herm.eigenvalues
  let b : Fin r → (Fin r → ℝ) := fun k => ⇑(hQ_herm.eigenvectorBasis k)
  have hb_mul : ∀ k, Q *ᵥ b k = ev k • b k := fun k => hQ_herm.mulVec_eigenvectorBasis k
  have hb_orth : ∀ k₁ k₂, dotProduct (b k₁) (b k₂) = if k₁ = k₂ then 1 else 0 := herm_orth hQ_herm
  -- Express Q via Mw = diag(√w) * M so v ⬝ Q v = ‖Mw *ᵥ v‖² ≥ 0
  let Mw : Matrix (Fin s) (Fin r) ℝ := Matrix.of fun i m => Real.sqrt (w i) * M i m
  have hQ_Mw : Q = Mwᵀ * Mw := by
    ext m₁ m₂
    simp only [Q, Mw, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw_pos i).le
    calc M i m₁ * w i * M i m₂ = w i * M i m₁ * M i m₂ := by ring
      _ = (Real.sqrt (w i) * Real.sqrt (w i)) * M i m₁ * M i m₂ := by rw [hsq]
      _ = (Real.sqrt (w i) * M i m₁) * (Real.sqrt (w i) * M i m₂) := by ring
  have hev_nonneg : ∀ k : Fin r, 0 ≤ ev k := by
    intro k
    have h1 : ev k = dotProduct (b k) (Q *ᵥ b k) := by
      rw [hb_mul k, dotProduct_smul, hb_orth k k, if_pos rfl, smul_eq_mul, mul_one]
    have h2 : dotProduct (b k) (Q *ᵥ b k) = dotProduct (Mw *ᵥ b k) (Mw *ᵥ b k) := by
      have hm : Mwᵀ *ᵥ (Mw *ᵥ b k) = (Mwᵀ * Mw) *ᵥ b k := Matrix.mulVec_mulVec (b k) Mwᵀ Mw
      rw [hQ_Mw, ← hm]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun m' _ => by ring
    rw [h1, h2]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  let α : ℝ := (∑ k : Fin r, ev k) + 1
  have hα_pos : 0 < α := by
    have hsum_nn : 0 ≤ ∑ k : Fin r, ev k := Finset.sum_nonneg fun k _ => hev_nonneg k
    linarith
  have hα_gt : ∀ k : Fin r, 0 < α - ev k := by
    intro k
    have hle : ev k ≤ ∑ j : Fin r, ev j :=
      Finset.single_le_sum (fun j _ => hev_nonneg j) (Finset.mem_univ k)
    dsimp [α]; linarith
  let d : Fin r → ℝ := fun k => Real.sqrt (α - ev k)
  have hd_pos : ∀ k : Fin r, 0 < d k := fun k => Real.sqrt_pos.mpr (hα_gt k)
  have hd_sq : ∀ k : Fin r, d k * d k = α - ev k := fun k => Real.mul_self_sqrt (hα_gt k).le
  let W₀ : Matrix (Fin T) (Fin r) ℝ :=
    Matrix.of fun t m => if ht : t.1 < r then d ⟨t.1, ht⟩ * b ⟨t.1, ht⟩ m else 0
  have hW₀_lt : ∀ (k : Fin r), W₀ ⟨k.1, Nat.lt_of_lt_of_le k.2 hrT⟩ = d k • b k := fun k => by
    ext m; simp [W₀, k.2]
  have hWtW : W₀ᵀ * W₀ = α • (1 : Matrix (Fin r) (Fin r) ℝ) - Q := by
    ext m₁ m₂
    rw [Matrix.mul_apply]
    let emb : Fin r ↪ Fin T := ⟨fun k => ⟨k.1, Nat.lt_of_lt_of_le k.2 hrT⟩,
      fun k₁ k₂ h => Fin.ext (Fin.mk.inj h)⟩
    have hsub : ∑ t : Fin T, W₀ᵀ m₁ t * W₀ t m₂ =
        ∑ t ∈ Finset.univ.map emb, W₀ᵀ m₁ t * W₀ t m₂ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_).symm
      have hnot : ¬ t.1 < r := by
        intro hlt
        exact ht (Finset.mem_map.mpr ⟨⟨t.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [W₀, hnot]
    rw [hsub, Finset.sum_map]
    have hterm : ∀ k : Fin r, W₀ᵀ m₁ (emb k) * W₀ (emb k) m₂ =
        (α - ev k) * b k m₁ * b k m₂ := fun k => by
      have h1 : W₀ (emb k) m₁ = d k * b k m₁ := congrFun (hW₀_lt k) m₁
      have h2 : W₀ (emb k) m₂ = d k * b k m₂ := congrFun (hW₀_lt k) m₂
      rw [Matrix.transpose_apply, h1, h2]
      calc (d k * b k m₁) * (d k * b k m₂) = (d k * d k) * b k m₁ * b k m₂ := by ring
        _ = (α - ev k) * b k m₁ * b k m₂ := by rw [hd_sq k]
    simp_rw [hterm]
    have hsplit : ∑ k : Fin r, (α - ev k) * b k m₁ * b k m₂ =
        α * (∑ k : Fin r, b k m₁ * b k m₂) - ∑ k : Fin r, ev k * b k m₁ * b k m₂ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, herm_complete hQ_herm m₁ m₂, ← herm_spectral_entry hQ_herm m₁ m₂]
    simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hker : ∀ x : Fin r → ℝ, W₀ *ᵥ x = 0 → x = 0 := by
    intro x hx
    have hbk0 : ∀ k : Fin r, dotProduct (b k) x = 0 := by
      intro k
      let t_k : Fin T := ⟨k.1, Nat.lt_of_lt_of_le k.2 hrT⟩
      have ht := congrFun hx t_k
      have hrow : (W₀ *ᵥ x) t_k = d k * dotProduct (b k) x := by
        simp only [Matrix.mulVec, hW₀_lt k, smul_dotProduct, smul_eq_mul, t_k]
      rw [hrow, Pi.zero_apply] at ht
      exact (mul_eq_zero.mp ht).resolve_left (hd_pos k).ne'
    rw [herm_vec_expand hQ_herm x]
    exact Finset.sum_eq_zero fun k _ => by rw [hbk0 k, zero_smul]
  -- Rank >= 2 via t₀ = 0, t₁ = 1
  let t₀ : Fin T := ⟨0, by omega⟩
  let t₁ : Fin T := ⟨1, by omega⟩
  have hrank2 : ∃ x y : Fin T → ℝ,
      dotProduct x x = 1 ∧ dotProduct y y = 1 ∧ dotProduct x y = 0 ∧
      0 < dotProduct (W₀ᵀ *ᵥ x) (W₀ᵀ *ᵥ x) * dotProduct (W₀ᵀ *ᵥ y) (W₀ᵀ *ᵥ y) -
          (dotProduct (W₀ᵀ *ᵥ x) (W₀ᵀ *ᵥ y)) ^ 2 := by
    let x : Fin T → ℝ := Pi.single t₀ 1
    let y : Fin T → ℝ := Pi.single t₁ 1
    have ht01 : t₀ ≠ t₁ := by simp [t₀, t₁]
    have hWx : W₀ᵀ *ᵥ x = d k₀_r • b k₀_r := by
      have h1 : W₀ᵀ *ᵥ x = W₀ t₀ := by ext m; simp [x, Matrix.mulVec, dotProduct, Pi.single_apply]
      exact h1.trans (hW₀_lt k₀_r)
    have hWy : W₀ᵀ *ᵥ y = d k₁_r • b k₁_r := by
      have h1 : W₀ᵀ *ᵥ y = W₀ t₁ := by ext m; simp [y, Matrix.mulVec, dotProduct, Pi.single_apply]
      exact h1.trans (hW₀_lt k₁_r)
    have hk01 : k₀_r ≠ k₁_r := by simp [k₀_r, k₁_r]
    refine ⟨x, y, by simp [x], by simp [y], by simp [x, y, ht01], ?_⟩
    rw [hWx, hWy]
    simp only [dotProduct_smul, smul_dotProduct, hb_orth k₀_r k₀_r, hb_orth k₁_r k₁_r,
      hb_orth k₀_r k₁_r, hk01, ↓reduceIte, smul_eq_mul, mul_one, mul_zero]
    have hpos0 := hd_pos k₀_r
    have hpos1 := hd_pos k₁_r
    nlinarith [mul_pos (mul_pos hpos0 hpos0) (mul_pos hpos1 hpos1)]
  -- Nonscalar via orthonormal_pair_of_orth_diff_norm
  have hnonsc : ∃ x y : Fin T → ℝ,
      dotProduct x x = 1 ∧ dotProduct y y = 1 ∧ dotProduct x y = 0 ∧
      dotProduct (W₀ᵀ *ᵥ x) (W₀ᵀ *ᵥ y) ≠ 0 := by
    by_cases hlt : r < T
    · let t_r : Fin T := ⟨r, hlt⟩
      have hne_tr : t₀ ≠ t_r := by
        intro h; have hv := congrArg Fin.val h; dsimp [t₀, t_r] at hv; omega
      have hW0 : W₀ t₀ = d k₀_r • b k₀_r := hW₀_lt k₀_r
      have hWr : W₀ t_r = 0 := by ext m; simp [W₀, t_r]
      apply orthonormal_pair_of_orth_diff_norm W₀ hne_tr
      · rw [hWr, dotProduct_zero]
      · simp only [hW0, hWr, dotProduct_zero, dotProduct_smul, smul_dotProduct,
            hb_orth k₀_r k₀_r, ↓reduceIte, smul_eq_mul, mul_one, hd_sq k₀_r]
        exact (hα_gt k₀_r).ne'
    · have hTr : T = r := by omega
      obtain ⟨u, z, hu_u, hz_u, huz_diff⟩ := hw_nonsc hTr
      have hex_k : ∃ k : Fin r, ev k ≠ ev k₀_r := by
        by_contra hall_eq
        push Not at hall_eq
        apply huz_diff
        change dotProduct u (Q *ᵥ u) = dotProduct z (Q *ᵥ z)
        rw [herm_quad_expand hQ_herm u, herm_quad_expand hQ_herm z]
        dsimp only [ev] at hall_eq
        simp_rw [hall_eq, ← Finset.mul_sum, ← herm_parseval hQ_herm, hu_u, hz_u]
      obtain ⟨k_d, hk_d⟩ := hex_k
      have hkd_ne : k_d ≠ k₀_r := fun h => hk_d (congrArg ev h)
      let t_d : Fin T := ⟨k_d.1, Nat.lt_of_lt_of_le k_d.2 hrT⟩
      have htd_ne : t_d ≠ t₀ := fun h =>
        hkd_ne (Fin.ext (by have hv := congrArg Fin.val h; simpa [t_d, t₀, k₀_r] using hv))
      have hWd : W₀ t_d = d k_d • b k_d := hW₀_lt k_d
      have hW0 : W₀ t₀ = d k₀_r • b k₀_r := hW₀_lt k₀_r
      apply orthonormal_pair_of_orth_diff_norm W₀ htd_ne
      · rw [hWd, hW0, dotProduct_smul, smul_dotProduct, hb_orth k_d k₀_r, if_neg hkd_ne,
            smul_zero, smul_zero]
      · simp only [hWd, hW0, dotProduct_smul, smul_dotProduct,
            hb_orth k_d k_d, hb_orth k₀_r k₀_r, ↓reduceIte,
            smul_eq_mul, mul_one, hd_sq k_d, hd_sq k₀_r]
        intro heq; apply hk_d; linarith
  exact ⟨w, α, W₀, hw_pos, hα_pos, hWtW, hker, hrank2, hnonsc⟩


lemma lem_plane_dep_three {r : ℕ} (a b v₁ v₂ v₃ : Fin r → ℝ) :
    ∃ c₁ c₂ c₃ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) ∧
      dotProduct a (c₁ • v₁ + c₂ • v₂ + c₃ • v₃) = 0 ∧
      dotProduct b (c₁ • v₁ + c₂ • v₂ + c₃ • v₃) = 0 := by
  let α₁ := dotProduct a v₁; let β₁ := dotProduct b v₁
  let α₂ := dotProduct a v₂; let β₂ := dotProduct b v₂
  let α₃ := dotProduct a v₃; let β₃ := dotProduct b v₃
  have hexp : ∀ (x : Fin r → ℝ) (c₁ c₂ c₃ : ℝ),
      dotProduct x (c₁ • v₁ + c₂ • v₂ + c₃ • v₃) =
      c₁ * dotProduct x v₁ + c₂ * dotProduct x v₂ + c₃ * dotProduct x v₃ := fun x c₁ c₂ c₃ => by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  by_cases h1 : α₁ = 0 ∧ β₁ = 0
  · refine ⟨1, 0, 0, Or.inl one_ne_zero, ?_, ?_⟩ <;> rw [hexp] <;> simp [α₁, β₁, h1.1, h1.2]
  · by_cases hdet : α₁ * β₂ - α₂ * β₁ ≠ 0
    · refine ⟨α₂ * β₃ - α₃ * β₂, α₃ * β₁ - α₁ * β₃, α₁ * β₂ - α₂ * β₁,
        Or.inr (Or.inr hdet), ?_, ?_⟩
      · rw [hexp]
        change (α₂ * β₃ - α₃ * β₂) * α₁ + (α₃ * β₁ - α₁ * β₃) * α₂ + (α₁ * β₂ - α₂ * β₁) * α₃ = 0
        ring
      · rw [hexp]
        change (α₂ * β₃ - α₃ * β₂) * β₁ + (α₃ * β₁ - α₁ * β₃) * β₂ + (α₁ * β₂ - α₂ * β₁) * β₃ = 0
        ring
    · push Not at hdet
      by_cases ha1 : α₁ ≠ 0
      · refine ⟨-α₂, α₁, 0, Or.inr (Or.inl ha1), ?_, ?_⟩
        · rw [hexp]; change -α₂ * α₁ + α₁ * α₂ + 0 * α₃ = 0; ring
        · rw [hexp]; change -α₂ * β₁ + α₁ * β₂ + 0 * β₃ = 0; linarith
      · push Not at ha1
        have hb1 : β₁ ≠ 0 := fun hb0 => h1 ⟨ha1, hb0⟩
        have ha2 : α₂ = 0 := by
          rw [ha1, zero_mul, zero_sub, neg_eq_zero] at hdet
          exact (mul_eq_zero.mp hdet).resolve_right hb1
        refine ⟨-β₂, β₁, 0, Or.inr (Or.inl hb1), ?_, ?_⟩
        · rw [hexp]; change -β₂ * α₁ + β₁ * α₂ + 0 * α₃ = 0; rw [ha1, ha2]; ring
        · rw [hexp]; change -β₂ * β₁ + β₁ * β₂ + 0 * β₃ = 0; ring

lemma exists_base_A0_tight_rank {s r : ℕ} (hr4 : 4 ≤ r)
    {F : SimpleGraph (Fin s)} {M : Matrix (Fin s) (Fin r) ℝ} (hM : IsCoreGram F M)
    {u₀ v₀ : Fin s} (huv₀ : u₀ ≠ v₀) (hnadj₀ : ¬ F.Adj u₀ v₀) :
    ∃ (t₀ μ₁ μ₂ : ℝ) (A₀ : Matrix (Fin r) (Fin r) ℝ) (u₁ u₂ z₁ z₂ : Fin r → ℝ),
      0 < t₀ ∧ 0 < μ₂ ∧ μ₂ < μ₁ ∧
      A₀ = Matrix.of (fun m₁ m₂ => t₀ * M u₀ m₁ * M u₀ m₂ + M v₀ m₁ * M v₀ m₂) ∧
      dotProduct u₁ u₁ = 1 ∧ dotProduct u₂ u₂ = 1 ∧ dotProduct u₁ u₂ = 0 ∧
      A₀ *ᵥ u₁ = μ₁ • u₁ ∧ A₀ *ᵥ u₂ = μ₂ • u₂ ∧
      dotProduct z₁ z₁ = 1 ∧ dotProduct z₂ z₂ = 1 ∧ dotProduct z₁ z₂ = 0 ∧
      A₀ *ᵥ z₁ = 0 ∧ A₀ *ᵥ z₂ = 0 ∧
      (∀ v : Fin r → ℝ,
        dotProduct v (A₀ *ᵥ v) ≤ μ₂ * dotProduct v v + (μ₁ - μ₂) * (dotProduct u₁ v) ^ 2) ∧
      (∀ i : Fin s, 0 < dotProduct (M i) (M i) - (dotProduct (M i) u₁) ^ 2) := by
  classical
  let a : Fin r → ℝ := M u₀
  let b : Fin r → ℝ := M v₀
  have ha_pos : 0 < dotProduct a a := hM.row_norm_pos u₀
  have hb_pos : 0 < dotProduct b b := hM.row_norm_pos v₀
  have hab_nz : dotProduct a b ≠ 0 := fun h0 => hnadj₀ ((hM.support u₀ v₀ huv₀).mp h0)
  have hab_np : (dotProduct a b) ^ 2 < dotProduct a a * dotProduct b b := hM.nonpar u₀ v₀ huv₀
  -- Step 1: Choose t₀ > 0 avoiding all finite row-eigenvector ratios
  let z_fn : Fin s → Fin r → ℝ := fun i =>
    (dotProduct (M i) (M i)) • a - (dotProduct a (M i)) • (M i)
  let bad_t : Fin s → ℝ := fun i =>
    |(dotProduct b (M i) * dotProduct (z_fn i) b) / (dotProduct a (M i) * dotProduct (z_fn i) a)|
  let t₀ : ℝ := 1 + ∑ i : Fin s, bad_t i
  have ht₀_pos : 0 < t₀ := by
    have hnn : 0 ≤ ∑ i : Fin s, bad_t i := Finset.sum_nonneg fun i _ => abs_nonneg _
    dsimp [t₀]; linarith
  let A₀ : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun m₁ m₂ => t₀ * a m₁ * a m₂ + b m₁ * b m₂
  have hA₀_mulVec : ∀ v : Fin r → ℝ,
      A₀ *ᵥ v = (t₀ * dotProduct a v) • a + (dotProduct b v) • b := fun v => by
    ext m
    simp only [A₀, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m₂ _ => by ring
  have hA₀_quad : ∀ v : Fin r → ℝ,
      dotProduct v (A₀ *ᵥ v) = t₀ * (dotProduct a v) ^ 2 + (dotProduct b v) ^ 2 := fun v => by
    rw [hA₀_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm v a, dotProduct_comm v b]
    ring
  have hno_row_eig : ∀ (i : Fin s) (μ : ℝ), μ ≠ 0 → A₀ *ᵥ (M i) ≠ μ • (M i) := by
    intro i μ hμ heig
    rw [hA₀_mulVec] at heig
    by_cases hiu : i = u₀
    · subst hiu
      let z_a : Fin r → ℝ := (dotProduct a a) • b - (dotProduct a b) • a
      have hza_a : dotProduct z_a a = 0 := by
        simp only [z_a, sub_dotProduct, smul_dotProduct, dotProduct_comm b a, smul_eq_mul]; ring
      have hza_b : 0 < dotProduct z_a b := by
        have h1 : dotProduct z_a b = dotProduct a a * dotProduct b b - (dotProduct a b) ^ 2 := by
          simp only [z_a, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
        linarith
      have hd := congrArg (dotProduct z_a) heig
      change dotProduct z_a ((t₀ * dotProduct a a) • a + (dotProduct b a) • b) =
        dotProduct z_a (μ • a) at hd
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, hza_a,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, zero_add, dotProduct_comm b a] at hd
      exact hab_nz ((mul_eq_zero.mp hd).resolve_right hza_b.ne')
    · by_cases ham0 : dotProduct a (M i) = 0
      · rw [ham0, mul_zero, zero_smul, zero_add] at heig
        have hd := congrArg (dotProduct a) heig
        rw [dotProduct_smul, dotProduct_smul, ham0, smul_eq_mul, smul_eq_mul, mul_zero] at hd
        have hbm0 : dotProduct b (M i) = 0 := (mul_eq_zero.mp hd).resolve_right hab_nz
        rw [hbm0, zero_smul] at heig
        have hMi0 : M i = 0 := (smul_eq_zero.mp heig.symm).resolve_left hμ
        have hpos := hM.row_norm_pos i
        rw [hMi0, dotProduct_zero] at hpos
        exact lt_irrefl 0 hpos
      · have hzi_m : dotProduct (z_fn i) (M i) = 0 := by
          simp only [z_fn, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
        have hzi_a : 0 < dotProduct (z_fn i) a := by
          have h1 : dotProduct (z_fn i) a =
              dotProduct (M i) (M i) * dotProduct a a - (dotProduct a (M i)) ^ 2 := by
            simp only [z_fn, sub_dotProduct, smul_dotProduct, dotProduct_comm (M i) a, smul_eq_mul]
            ring
          have hnp := hM.nonpar u₀ i (Ne.symm hiu)
          change (dotProduct a (M i)) ^ 2 < dotProduct a a * dotProduct (M i) (M i) at hnp
          linarith
        have hd := congrArg (dotProduct (z_fn i)) heig
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, hzi_m,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero] at hd
        let D : ℝ := dotProduct a (M i) * dotProduct (z_fn i) a
        let N : ℝ := dotProduct b (M i) * dotProduct (z_fn i) b
        have hD_ne : D ≠ 0 := mul_ne_zero ham0 hzi_a.ne'
        have ht_eq : t₀ = - N / D := by
          have hlin : t₀ * D + N = 0 := by dsimp [D, N]; linarith
          rw [eq_div_iff hD_ne]
          linarith
        have habs_t : |t₀| = bad_t i := by
          rw [ht_eq, neg_div, abs_neg]
        have hle_sum : bad_t i ≤ ∑ j : Fin s, bad_t j :=
          Finset.single_le_sum (fun j _ => abs_nonneg _) (Finset.mem_univ i)
        rw [abs_of_pos ht₀_pos] at habs_t
        dsimp [t₀] at habs_t
        linarith
  -- Step 2: Spectral structure of A₀ (two distinct positive eigenvalues μ₁ > μ₂ > 0, r - 2 zeros)
  have hA₀_symm : A₀.IsSymm := by
    ext m₁ m₂; simp only [A₀, Matrix.transpose_apply, Matrix.of_apply]; ring
  have hA₀_herm : A₀.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hA₀_symm
  let ev₀ : Fin r → ℝ := hA₀_herm.eigenvalues
  let u : Fin r → Fin r → ℝ := fun k => ⇑(hA₀_herm.eigenvectorBasis k)
  have hu_mul : ∀ k, A₀ *ᵥ u k = ev₀ k • u k := fun k => hA₀_herm.mulVec_eigenvectorBasis k
  have hu_orth : ∀ k₁ k₂, dotProduct (u k₁) (u k₂) = if k₁ = k₂ then 1 else 0 := herm_orth hA₀_herm
  have hev₀_val : ∀ k : Fin r, ev₀ k = t₀ * (dotProduct a (u k)) ^ 2 + (dotProduct b (u k)) ^ 2 := by
    intro k
    have h1 : ev₀ k = dotProduct (u k) (A₀ *ᵥ u k) := by
      rw [hu_mul k, dotProduct_smul, hu_orth k k, if_pos rfl, smul_eq_mul, mul_one]
    exact h1.trans (hA₀_quad (u k))
  have hev₀_nn : ∀ k : Fin r, 0 ≤ ev₀ k := fun k => by
    rw [hev₀_val k]
    have h1 : 0 ≤ t₀ * (dotProduct a (u k)) ^ 2 := mul_nonneg ht₀_pos.le (sq_nonneg _)
    linarith [sq_nonneg (dotProduct b (u k))]
  have hev₀_zero_iff : ∀ k : Fin r, ev₀ k = 0 ↔ dotProduct a (u k) = 0 ∧ dotProduct b (u k) = 0 := by
    intro k
    rw [hev₀_val k]
    constructor
    · intro h0
      have h1 : 0 ≤ t₀ * (dotProduct a (u k)) ^ 2 := mul_nonneg ht₀_pos.le (sq_nonneg _)
      have h2 : 0 ≤ (dotProduct b (u k)) ^ 2 := sq_nonneg _
      have hb0 : (dotProduct b (u k)) ^ 2 = 0 := by linarith
      have ha0_t : t₀ * (dotProduct a (u k)) ^ 2 = 0 := by linarith
      have ha0 : (dotProduct a (u k)) ^ 2 = 0 := (mul_eq_zero.mp ha0_t).resolve_left ht₀_pos.ne'
      exact ⟨sq_eq_zero_iff.mp ha0, sq_eq_zero_iff.mp hb0⟩
    · rintro ⟨ha0, hb0⟩; rw [ha0, hb0]; ring
  let S_pos : Finset (Fin r) := Finset.univ.filter fun k => 0 < ev₀ k
  have hnot_mem_S_pos : ∀ k : Fin r, k ∉ S_pos →
      ev₀ k = 0 ∧ dotProduct (u k) a = 0 ∧ dotProduct (u k) b = 0 := by
    intro k hk
    simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
    have he0 : ev₀ k = 0 := le_antisymm hk (hev₀_nn k)
    obtain ⟨ha0, hb0⟩ := (hev₀_zero_iff k).mp he0
    exact ⟨he0, dotProduct_comm a (u k) ▸ ha0, dotProduct_comm b (u k) ▸ hb0⟩
  have ha_sum : a = ∑ k ∈ S_pos, (dotProduct (u k) a) • u k := by
    conv_lhs => rw [herm_vec_expand hA₀_herm a]
    exact (Finset.sum_subset (Finset.subset_univ S_pos) fun k _ hk => by
      change (dotProduct (u k) a) • u k = 0
      rw [(hnot_mem_S_pos k hk).2.1, zero_smul]).symm
  have hb_sum : b = ∑ k ∈ S_pos, (dotProduct (u k) b) • u k := by
    conv_lhs => rw [herm_vec_expand hA₀_herm b]
    exact (Finset.sum_subset (Finset.subset_univ S_pos) fun k _ hk => by
      change (dotProduct (u k) b) • u k = 0
      rw [(hnot_mem_S_pos k hk).2.2, zero_smul]).symm
  have hS_pos_gt1 : 1 < S_pos.card := by
    by_contra hle1
    have hgt0 : 0 < S_pos.card := by
      by_contra h0
      have hemp : S_pos = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hemp, Finset.sum_empty] at ha_sum
      rw [ha_sum, dotProduct_zero] at ha_pos
      exact lt_irrefl 0 ha_pos
    have hc1 : S_pos.card = 1 := by omega
    obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hc1
    rw [hk₀, Finset.sum_singleton] at ha_sum hb_sum
    have hpar : dotProduct a a * dotProduct b b - (dotProduct a b) ^ 2 = 0 := by
      conv_lhs => rw [ha_sum, hb_sum]
      simp only [dotProduct_smul, smul_dotProduct, hu_orth k₀ k₀, ↓reduceIte, smul_eq_mul, mul_one]
      ring
    linarith
  have hS_pos_le2 : S_pos.card ≤ 2 := by
    by_contra hgt2
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < S_pos.card)
    have her_card : 1 < (S_pos.erase x₁).card := by
      rw [Finset.card_erase_of_mem hx₁]; omega
    obtain ⟨x₂, hx₂_er, x₃, hx₃_er, hx23⟩ := Finset.one_lt_card.mp her_card
    have hx12 : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₂_er).1.symm
    have hx13 : x₁ ≠ x₃ := (Finset.mem_erase.mp hx₃_er).1.symm
    have hx₂ : x₂ ∈ S_pos := (Finset.mem_erase.mp hx₂_er).2
    have hx₃ : x₃ ∈ S_pos := (Finset.mem_erase.mp hx₃_er).2
    obtain ⟨c₁, c₂, c₃, hcnz, hav, hbv⟩ := lem_plane_dep_three a b (u x₁) (u x₂) (u x₃)
    let v := c₁ • u x₁ + c₂ • u x₂ + c₃ • u x₃
    have hAv0 : A₀ *ᵥ v = 0 := by
      rw [hA₀_mulVec, hav, hbv, mul_zero, zero_smul, zero_smul, add_zero]
    have hAv_exp : A₀ *ᵥ v =
        (c₁ * ev₀ x₁) • u x₁ + (c₂ * ev₀ x₂) • u x₂ + (c₃ * ev₀ x₃) • u x₃ := by
      simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, hu_mul, smul_smul]
    rw [hAv0] at hAv_exp
    have d1 := congrArg (dotProduct (u x₁)) hAv_exp.symm
    have d2 := congrArg (dotProduct (u x₂)) hAv_exp.symm
    have d3 := congrArg (dotProduct (u x₃)) hAv_exp.symm
    simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, hu_orth,
      hx12, hx12.symm, hx13, hx13.symm, hx23, hx23.symm, ↓reduceIte,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at d1 d2 d3
    have he1 : 0 < ev₀ x₁ := (Finset.mem_filter.mp hx₁).2
    have he2 : 0 < ev₀ x₂ := (Finset.mem_filter.mp hx₂).2
    have he3 : 0 < ev₀ x₃ := (Finset.mem_filter.mp hx₃).2
    rcases hcnz with hc1 | hc2 | hc3
    · exact hc1 ((mul_eq_zero.mp d1).resolve_right he1.ne')
    · exact hc2 ((mul_eq_zero.mp d2).resolve_right he2.ne')
    · exact hc3 ((mul_eq_zero.mp d3).resolve_right he3.ne')
  have hS_pos_card : S_pos.card = 2 := by omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp hS_pos_gt1
  have hS_pos_pair : S_pos = {x₁, x₂} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    · rw [hS_pos_card, Finset.card_pair hx12]
  have hev_x_diff : ev₀ x₁ ≠ ev₀ x₂ := by
    intro heq
    rw [hS_pos_pair, Finset.sum_pair hx12] at ha_sum
    have hAa : A₀ *ᵥ a = ev₀ x₁ • a := by
      conv_lhs => rw [ha_sum]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu_mul x₁, hu_mul x₂, heq]
      conv_rhs => rw [ha_sum]
      simp only [smul_add, smul_smul, mul_comm]
    have hx1_pos : 0 < ev₀ x₁ := (Finset.mem_filter.mp hx₁).2
    exact hno_row_eig u₀ (ev₀ x₁) hx1_pos.ne' hAa
  let k₁ : Fin r := if ev₀ x₂ < ev₀ x₁ then x₁ else x₂
  let k₂ : Fin r := if ev₀ x₂ < ev₀ x₁ then x₂ else x₁
  have hk12 : k₁ ≠ k₂ := by
    by_cases hlt : ev₀ x₂ < ev₀ x₁ <;> simp [k₁, k₂, hlt, hx12, hx12.symm]
  have hS_pos_k : S_pos = {k₁, k₂} := by
    ext k
    by_cases hlt : ev₀ x₂ < ev₀ x₁
    · simp [k₁, k₂, hlt, hS_pos_pair]
    · simp [k₁, k₂, hlt, hS_pos_pair, or_comm]
  let μ₁ : ℝ := ev₀ k₁
  let μ₂ : ℝ := ev₀ k₂
  have hμ₂_pos : 0 < μ₂ := by
    have hk2_mem : k₂ ∈ S_pos := by rw [hS_pos_k]; simp
    exact (Finset.mem_filter.mp hk2_mem).2
  have hμ_gap : μ₂ < μ₁ := by
    dsimp [μ₁, μ₂, k₁, k₂]
    by_cases hlt : ev₀ x₂ < ev₀ x₁
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      exact lt_of_le_of_ne (not_lt.mp hlt) hev_x_diff
  have hev₀_le_μ₂ : ∀ k : Fin r, k ≠ k₁ → ev₀ k ≤ μ₂ := by
    intro k hk1
    by_cases hk2 : k = k₂
    · subst hk2; exact le_rfl
    · have hnot : k ∉ S_pos := by rw [hS_pos_k]; simp [hk1, hk2]
      rw [(hnot_mem_S_pos k hnot).1]
      exact hμ₂_pos.le
  -- Two zero-eigenvalue eigenvectors u k₃, u k₄ (since r ≥ 4)
  let S_zero : Finset (Fin r) := ({k₁, k₂} : Finset (Fin r))ᶜ
  have hS_zero_gt1 : 1 < S_zero.card := by
    rw [Finset.card_compl, Finset.card_pair hk12, Fintype.card_fin]
    omega
  obtain ⟨k₃, hk₃, k₄, hk₄, hk34⟩ := Finset.one_lt_card.mp hS_zero_gt1
  have hev₀_k3 : ev₀ k₃ = 0 := by
    apply (hnot_mem_S_pos k₃ _).1
    rw [hS_pos_k]; exact Finset.mem_compl.mp hk₃
  have hev₀_k4 : ev₀ k₄ = 0 := by
    apply (hnot_mem_S_pos k₄ _).1
    rw [hS_pos_k]; exact Finset.mem_compl.mp hk₄
  -- Fundamental Rayleigh upper bound for A₀: v ⬝ A₀ v ≤ μ₂ (v ⬝ v) + (μ₁ - μ₂) (u₁ ⬝ v)²
  let u₁ := u k₁
  have hu₁_u : dotProduct u₁ u₁ = 1 := by simpa [u₁] using hu_orth k₁ k₁
  have hA₀_rayleigh : ∀ v : Fin r → ℝ,
      dotProduct v (A₀ *ᵥ v) ≤ μ₂ * dotProduct v v + (μ₁ - μ₂) * (dotProduct u₁ v) ^ 2 := by
    intro v
    rw [herm_quad_expand hA₀_herm v, herm_parseval hA₀_herm v, Finset.mul_sum]
    have hsplit : μ₂ * (dotProduct u₁ v) ^ 2 + (μ₁ - μ₂) * (dotProduct u₁ v) ^ 2 =
        μ₁ * (dotProduct u₁ v) ^ 2 := by ring
    have hrhs : (∑ k : Fin r, μ₂ * (dotProduct (u k) v) ^ 2) + (μ₁ - μ₂) * (dotProduct u₁ v) ^ 2 =
        ∑ k : Fin r, (if k = k₁ then μ₁ else μ₂) * (dotProduct (u k) v) ^ 2 := by
      have hterm : ∀ k : Fin r, (if k = k₁ then μ₁ else μ₂) * (dotProduct (u k) v) ^ 2 =
          μ₂ * (dotProduct (u k) v) ^ 2 +
          (if k = k₁ then (μ₁ - μ₂) * (dotProduct u₁ v) ^ 2 else 0) := by
        intro k
        by_cases hk : k = k₁
        · subst hk; simp [u₁]; ring
        · simp [hk]
      symm
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change (∑ k : Fin r, ev₀ k * (dotProduct (u k) v) ^ 2) ≤
      (∑ k : Fin r, μ₂ * (dotProduct (u k) v) ^ 2) + (μ₁ - μ₂) * (dotProduct u₁ v) ^ 2
    rw [hrhs]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k = k₁
    · subst hk; simp [μ₁]
    · simp only [hk, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right (hev₀_le_μ₂ k hk) (sq_nonneg _)
  -- Step 3: Nonparallelity defect δ_i = ‖M i‖² - (M i ⬝ u₁)² > 0 for every row M i
  let δ_fn : Fin s → ℝ := fun i => dotProduct (M i) (M i) - (dotProduct (M i) u₁) ^ 2
  have hδ_pos : ∀ i : Fin s, 0 < δ_fn i := by
    intro i
    have hge : 0 ≤ δ_fn i := by
      have hcs := cs_nonneg (M i) u₁
      rw [hu₁_u, mul_one] at hcs
      exact hcs
    refine lt_of_le_of_ne hge fun h0 => ?_
    have hid := cs_vec_identity u₁ (M i)
    have h0' : dotProduct u₁ u₁ * dotProduct (M i) (M i) - (dotProduct u₁ (M i)) ^ 2 = 0 := by
      rw [hu₁_u, one_mul, dotProduct_comm u₁ (M i)]
      exact h0.symm
    rw [h0', mul_zero, hu₁_u, one_smul] at hid
    have hMi_eq : M i = (dotProduct u₁ (M i)) • u₁ := by
      ext m
      have hle : ((M i - (dotProduct u₁ (M i)) • u₁) m) ^ 2 ≤
          dotProduct (M i - (dotProduct u₁ (M i)) • u₁) (M i - (dotProduct u₁ (M i)) • u₁) := by
        simp only [dotProduct, sq]
        exact Finset.single_le_sum (fun k _ => mul_self_nonneg _) (Finset.mem_univ m)
      have hm0 := sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hid) (sq_nonneg _))
      simp only [Pi.sub_apply] at hm0
      linarith
    have hA_Mi : A₀ *ᵥ (M i) = μ₁ • (M i) := by
      conv_lhs => rw [hMi_eq]
      rw [Matrix.mulVec_smul, hu_mul k₁, smul_smul, mul_comm, ← smul_smul, ← hMi_eq]
    exact hno_row_eig i μ₁ (lt_trans hμ₂_pos hμ_gap).ne' hA_Mi
  have hu2_u : dotProduct (u k₂) (u k₂) = 1 := by simpa using hu_orth k₂ k₂
  have hu12_0 : dotProduct u₁ (u k₂) = 0 := by simpa [u₁, hk12] using hu_orth k₁ k₂
  have hz1_u : dotProduct (u k₃) (u k₃) = 1 := by simpa using hu_orth k₃ k₃
  have hz2_u : dotProduct (u k₄) (u k₄) = 1 := by simpa using hu_orth k₄ k₄
  have hz12_0 : dotProduct (u k₃) (u k₄) = 0 := by simpa [hk34] using hu_orth k₃ k₄
  have hz1_mul : A₀ *ᵥ (u k₃) = 0 := by rw [hu_mul k₃, hev₀_k3, zero_smul]
  have hz2_mul : A₀ *ᵥ (u k₄) = 0 := by rw [hu_mul k₄, hev₀_k4, zero_smul]
  exact ⟨t₀, μ₁, μ₂, A₀, u₁, u k₂, u k₃, u k₄, ht₀_pos, hμ₂_pos, hμ_gap, rfl,
    hu₁_u, hu2_u, hu12_0, hu_mul k₁, hu_mul k₂, hz1_u, hz2_u, hz12_0, hz1_mul, hz2_mul,
    hA₀_rayleigh, hδ_pos⟩

lemma build_W0_tight_rank {s r T : ℕ} (hs_pos : 0 < s) (hr4 : 4 ≤ r) (hTr : T + 1 = r)
    {F : SimpleGraph (Fin s)} {M : Matrix (Fin s) (Fin r) ℝ}
    (hM : IsCoreGram F M) (hfull : ∀ x : Fin r → ℝ, M *ᵥ x = 0 → x = 0)
    {u₀ v₀ : Fin s} (huv₀ : u₀ ≠ v₀) (hnadj₀ : ¬ F.Adj u₀ v₀) :
    ∃ (w : Fin s → ℝ) (α : ℝ) (W₀ : Matrix (Fin T) (Fin r) ℝ) (h : Fin r → ℝ),
      (∀ i : Fin s, 0 < w i) ∧ 0 < α ∧
      dotProduct h h = 1 ∧
      (Mᵀ * Matrix.diagonal w * M) *ᵥ h = α • h ∧
      (∀ x : Fin r → ℝ, W₀ *ᵥ x = 0 → ∃ c : ℝ, x = c • h) ∧
      W₀ᵀ * W₀ = α • (1 : Matrix (Fin r) (Fin r) ℝ) - Mᵀ * Matrix.diagonal w * M ∧
      (∀ i : Fin s, W₀ *ᵥ (M i) ≠ 0) ∧
      (∃ x y : Fin T → ℝ,
        dotProduct x x = 1 ∧ dotProduct y y = 1 ∧ dotProduct x y = 0 ∧
        0 < dotProduct (W₀ᵀ *ᵥ x) (W₀ᵀ *ᵥ x) * dotProduct (W₀ᵀ *ᵥ y) (W₀ᵀ *ᵥ y) -
            (dotProduct (W₀ᵀ *ᵥ x) (W₀ᵀ *ᵥ y)) ^ 2) ∧
      (∃ x y : Fin T → ℝ,
        dotProduct x x = 1 ∧ dotProduct y y = 1 ∧ dotProduct x y = 0 ∧
        dotProduct (W₀ᵀ *ᵥ x) (W₀ᵀ *ᵥ y) ≠ 0) := by
  classical
  obtain ⟨t₀, μ₁, μ₂, A₀, u₁, u₂, z₁, z₂, ht₀_pos, hμ₂_pos, hμ_gap, hA₀_def,
    hu₁_u, hu₂_u, hu12_0, hu₁_mul, hu₂_mul, hz₁_u, hz₂_u, hz12_0, hz₁_mul, hz₂_mul,
    hA₀_rayleigh, hδ_pos'⟩ := exists_base_A0_tight_rank hr4 hM huv₀ hnadj₀
  let a : Fin r → ℝ := M u₀
  let b : Fin r → ℝ := M v₀
  let δ_fn : Fin s → ℝ := fun i => dotProduct (M i) (M i) - (dotProduct (M i) u₁) ^ 2
  have hδ_pos : ∀ i : Fin s, 0 < δ_fn i := hδ_pos'
  -- Step 4: Explicit ε > 0 and weights w
  let C_max : ℝ := 1 + ∑ i : Fin s, dotProduct (M i) (M i)
  have hC_pos : 0 < C_max := by
    have hnn : 0 ≤ ∑ i : Fin s, dotProduct (M i) (M i) :=
      Finset.sum_nonneg fun i _ => (hM.row_norm_pos i).le
    dsimp [C_max]; linarith
  let inv_sum : ℝ := ∑ i : Fin s, dotProduct (M i) (M i) / δ_fn i
  have hinv_pos : 0 < inv_sum := by
    let i₀ : Fin s := ⟨0, hs_pos⟩
    have hle : dotProduct (M i₀) (M i₀) / δ_fn i₀ ≤ inv_sum :=
      Finset.single_le_sum (fun i _ => div_nonneg (hM.row_norm_pos i).le (hδ_pos i).le)
        (Finset.mem_univ i₀)
    exact lt_of_lt_of_le (div_pos (hM.row_norm_pos i₀) (hδ_pos i₀)) hle
  have hgap_pos : 0 < μ₁ - μ₂ := sub_pos.mpr hμ_gap
  let B_inv : ℝ := 1 + C_max * (2 / (μ₁ - μ₂) + 2 / μ₂ + inv_sum / (μ₁ - μ₂))
  have hB_gt1 : 1 < B_inv := by
    have h1 : 0 < 2 / (μ₁ - μ₂) := div_pos (by norm_num) hgap_pos
    have h2 : 0 < 2 / μ₂ := div_pos (by norm_num) hμ₂_pos
    have h3 : 0 < inv_sum / (μ₁ - μ₂) := div_pos hinv_pos hgap_pos
    have hprod : 0 < C_max * (2 / (μ₁ - μ₂) + 2 / μ₂ + inv_sum / (μ₁ - μ₂)) :=
      mul_pos hC_pos (by linarith)
    dsimp [B_inv]; linarith
  have hB_pos : 0 < B_inv := by linarith
  let ε : ℝ := B_inv⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr hB_pos
  have hε_B : ε * B_inv = 1 := inv_mul_cancel₀ hB_pos.ne'
  have hε_gap : ε * C_max < (μ₁ - μ₂) / 2 := by
    have h1 : C_max * (2 / (μ₁ - μ₂)) < B_inv := by
      have h2 : 0 < 2 / μ₂ := div_pos (by norm_num) hμ₂_pos
      have h3 : 0 < inv_sum / (μ₁ - μ₂) := div_pos hinv_pos hgap_pos
      dsimp [B_inv]; nlinarith
    have h2 : ε * (C_max * (2 / (μ₁ - μ₂))) < 1 := by
      calc ε * (C_max * (2 / (μ₁ - μ₂))) < ε * B_inv := mul_lt_mul_of_pos_left h1 hε_pos
        _ = 1 := hε_B
    have h3 : (ε * C_max) * 2 / (μ₁ - μ₂) < 1 := by linarith [show ε * (C_max * (2 / (μ₁ - μ₂))) = (ε * C_max) * 2 / (μ₁ - μ₂) by ring]
    rw [div_lt_iff₀ hgap_pos] at h3
    linarith
  have hε_mu2 : ε * C_max < μ₂ / 2 := by
    have h1 : C_max * (2 / μ₂) < B_inv := by
      have h2 : 0 < 2 / (μ₁ - μ₂) := div_pos (by norm_num) hgap_pos
      have h3 : 0 < inv_sum / (μ₁ - μ₂) := div_pos hinv_pos hgap_pos
      dsimp [B_inv]; nlinarith
    have h2 : ε * (C_max * (2 / μ₂)) < 1 := by
      calc ε * (C_max * (2 / μ₂)) < ε * B_inv := mul_lt_mul_of_pos_left h1 hε_pos
        _ = 1 := hε_B
    have h3 : (ε * C_max) * 2 / μ₂ < 1 := by linarith [show ε * (C_max * (2 / μ₂)) = (ε * C_max) * 2 / μ₂ by ring]
    rw [div_lt_iff₀ hμ₂_pos] at h3
    linarith
  have hε_inv : ε * C_max * inv_sum < μ₁ - μ₂ := by
    have h1 : C_max * (inv_sum / (μ₁ - μ₂)) < B_inv := by
      have h2 : 0 < 2 / (μ₁ - μ₂) := div_pos (by norm_num) hgap_pos
      have h3 : 0 < 2 / μ₂ := div_pos (by norm_num) hμ₂_pos
      dsimp [B_inv]; nlinarith
    have h2 : ε * (C_max * (inv_sum / (μ₁ - μ₂))) < 1 := by
      calc ε * (C_max * (inv_sum / (μ₁ - μ₂))) < ε * B_inv := mul_lt_mul_of_pos_left h1 hε_pos
        _ = 1 := hε_B
    have h3 : (ε * C_max * inv_sum) / (μ₁ - μ₂) < 1 := by
      linarith [show ε * (C_max * (inv_sum / (μ₁ - μ₂))) = (ε * C_max * inv_sum) / (μ₁ - μ₂) by ring]
    rw [div_lt_iff₀ hgap_pos] at h3
    linarith
  let w : Fin s → ℝ := fun i => ε + (if i = u₀ then t₀ else 0) + (if i = v₀ then 1 else 0)
  have hw_pos : ∀ i : Fin s, 0 < w i := by
    intro i
    dsimp [w]
    have h1 : 0 ≤ if i = u₀ then t₀ else 0 := by by_cases h : i = u₀ <;> simp [h, ht₀_pos.le]
    have h2 : 0 ≤ if i = v₀ then (1 : ℝ) else 0 := by by_cases h : i = v₀ <;> simp [h]
    linarith
  let Q : Matrix (Fin r) (Fin r) ℝ := Mᵀ * Matrix.diagonal w * M
  have hQ_decomp : Q = A₀ + ε • (Mᵀ * M) := by
    rw [hA₀_def]
    ext m₁ m₂
    simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    have hterm : ∀ i : Fin s, M i m₁ * w i * M i m₂ =
        (if i = u₀ then t₀ * a m₁ * a m₂ else 0) +
        (if i = v₀ then b m₁ * b m₂ else 0) +
        ε * (M i m₁ * M i m₂) := by
      intro i
      dsimp [w, a, b]
      by_cases hu : i = u₀ <;> by_cases hv : i = v₀
      · subst hu; exact False.elim (huv₀ hv)
      · subst hu; simp [hv]; ring
      · subst hv; simp [hu]; ring
      · simp [hu, hv]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hMtM_quad : ∀ v : Fin r → ℝ,
      dotProduct v ((Mᵀ * M) *ᵥ v) = ∑ i : Fin s, (dotProduct (M i) v) ^ 2 := by
    intro v
    have hm : Mᵀ *ᵥ (M *ᵥ v) = (Mᵀ * M) *ᵥ v := Matrix.mulVec_mulVec v Mᵀ M
    rw [← hm]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, sq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun m' _ => by ring
  have hMtM_le : ∀ v : Fin r → ℝ, dotProduct v ((Mᵀ * M) *ᵥ v) ≤ C_max * dotProduct v v := by
    intro v
    rw [hMtM_quad v]
    have hsum_le : ∑ i : Fin s, (dotProduct (M i) v) ^ 2 ≤
        (∑ i : Fin s, dotProduct (M i) (M i)) * dotProduct v v := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => by linarith [cs_nonneg (M i) v]
    have hvv_nn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun m _ => mul_self_nonneg _
    dsimp [C_max]
    nlinarith
  have hMtM_pos_of_ne : ∀ v : Fin r → ℝ, v ≠ 0 → 0 < dotProduct v ((Mᵀ * M) *ᵥ v) := by
    intro v hvnz
    rw [hMtM_quad v]
    have hMv : M *ᵥ v ≠ 0 := fun h0 => hvnz (hfull v h0)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hMv
    have hi_pos : 0 < (dotProduct (M i) v) ^ 2 := sq_pos_of_ne_zero hi
    have hle : (dotProduct (M i) v) ^ 2 ≤ ∑ j : Fin s, (dotProduct (M j) v) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (dotProduct (M j) v)) (Finset.mem_univ i)
    linarith
  have hQ_quad : ∀ v : Fin r → ℝ,
      dotProduct v (Q *ᵥ v) = dotProduct v (A₀ *ᵥ v) + ε * dotProduct v ((Mᵀ * M) *ᵥ v) := by
    intro v
    rw [hQ_decomp, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  -- Step 5: Spectral decomposition of Q and unique top eigenvalue α = ev k_max
  have hQ_symm : Q.IsSymm := by
    ext m₁ m₂
    simp only [Q, Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hQ_herm : Q.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hQ_symm
  let ev : Fin r → ℝ := hQ_herm.eigenvalues
  let b_ε : Fin r → Fin r → ℝ := fun k => ⇑(hQ_herm.eigenvectorBasis k)
  have hb_mul : ∀ k, Q *ᵥ b_ε k = ev k • b_ε k := fun k => hQ_herm.mulVec_eigenvectorBasis k
  have hb_orth : ∀ k₁ k₂, dotProduct (b_ε k₁) (b_ε k₂) = if k₁ = k₂ then 1 else 0 := herm_orth hQ_herm
  obtain ⟨k_max, _, hk_max⟩ :=
    Finset.exists_max_image Finset.univ ev ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let α : ℝ := ev k_max
  let h : Fin r → ℝ := b_ε k_max
  have hh_u : dotProduct h h = 1 := by simpa [h] using hb_orth k_max k_max
  have hh_eig : Q *ᵥ h = α • h := hb_mul k_max
  -- α ≥ u₁ ⬝ Q u₁ > μ₁
  have hα_gt_μ₁ : μ₁ < α := by
    have hu1_nz : u₁ ≠ 0 := fun h0 => by rw [h0, dotProduct_zero] at hu₁_u; norm_num at hu₁_u
    have h1 : μ₁ < dotProduct u₁ (Q *ᵥ u₁) := by
      rw [hQ_quad u₁, hu₁_mul, dotProduct_smul, hu₁_u, smul_eq_mul, mul_one]
      linarith [mul_pos hε_pos (hMtM_pos_of_ne u₁ hu1_nz)]
    have h2 : dotProduct u₁ (Q *ᵥ u₁) ≤ α := by
      rw [herm_quad_expand hQ_herm u₁]
      calc ∑ k : Fin r, ev k * (dotProduct (b_ε k) u₁) ^ 2
          ≤ ∑ k : Fin r, α * (dotProduct (b_ε k) u₁) ^ 2 :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_right (hk_max k (Finset.mem_univ k)) (sq_nonneg _)
        _ = α * dotProduct u₁ u₁ := by rw [← Finset.mul_sum, ← herm_parseval hQ_herm u₁]
        _ = α := by rw [hu₁_u, mul_one]
    exact lt_of_lt_of_le h1 h2
  have hα_pos : 0 < α := lt_trans (lt_trans hμ₂_pos hμ_gap) hα_gt_μ₁
  -- Every k ≠ k_max has ev k < μ₁ < α
  have hev_lt_μ₁ : ∀ k : Fin r, k ≠ k_max → ev k < μ₁ := by
    intro k hk_ne
    have hbk_u : dotProduct (b_ε k) (b_ε k) = 1 := by simpa using hb_orth k k
    have hbk_orth : dotProduct h (b_ε k) = 0 := by
      simpa [h, hk_ne.symm] using hb_orth k_max k
    obtain ⟨c₁, c₂, hcsq, hv_u, hu1_v⟩ := exists_unit_comb_orth hh_u hbk_u hbk_orth u₁
    let v := c₁ • h + c₂ • b_ε k
    have hvQ_val : dotProduct v (Q *ᵥ v) = c₁ ^ 2 * α + c₂ ^ 2 * ev k := by
      have hQv : Q *ᵥ v = (c₁ * α) • h + (c₂ * ev k) • b_ε k := by
        simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, hh_eig, hb_mul k, smul_smul]
      rw [hQv]
      have hbk_orth' : dotProduct (b_ε k) h = 0 := dotProduct_comm h (b_ε k) ▸ hbk_orth
      simp only [v, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
        hh_u, hbk_u, hbk_orth, hbk_orth', smul_eq_mul]
      ring
    have hvQ_lt : dotProduct v (Q *ᵥ v) < μ₁ := by
      have hA_le := hA₀_rayleigh v
      rw [hv_u, hu1_v] at hA_le
      have hA_le' : dotProduct v (A₀ *ᵥ v) ≤ μ₂ := by
        have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
        rw [h0, mul_zero, add_zero, mul_one] at hA_le
        exact hA_le
      have hM_le := hMtM_le v
      rw [hv_u, mul_one] at hM_le
      have hεM : ε * dotProduct v ((Mᵀ * M) *ᵥ v) ≤ ε * C_max :=
        mul_le_mul_of_nonneg_left hM_le hε_pos.le
      have hQ_v := hQ_quad v
      linarith [hgap_pos, hε_gap]
    by_contra hge
    push Not at hge
    have hge_min : μ₁ ≤ c₁ ^ 2 * α + c₂ ^ 2 * ev k := by
      have h1 : c₁ ^ 2 * μ₁ ≤ c₁ ^ 2 * α :=
        mul_le_mul_of_nonneg_left hα_gt_μ₁.le (sq_nonneg c₁)
      have h2 : c₂ ^ 2 * μ₁ ≤ c₂ ^ 2 * ev k :=
        mul_le_mul_of_nonneg_left hge (sq_nonneg c₂)
      have hsum : (c₁ ^ 2 + c₂ ^ 2) * μ₁ = c₁ ^ 2 * μ₁ + c₂ ^ 2 * μ₁ := add_mul _ _ _
      rw [hcsq, one_mul] at hsum
      linarith
    linarith
  -- Alignment bound for top eigenvector h: (μ₁ - μ₂) * (1 - (u₁ ⬝ h)²) < ε * C_max
  have hh_align : (μ₁ - μ₂) * (1 - (dotProduct u₁ h) ^ 2) < ε * C_max := by
    have hQh : dotProduct h (Q *ᵥ h) = α := by
      rw [hh_eig, dotProduct_smul, hh_u, smul_eq_mul, mul_one]
    have hA_le := hA₀_rayleigh h
    rw [hh_u, mul_one] at hA_le
    have hM_le := hMtM_le h
    rw [hh_u, mul_one] at hM_le
    have hεM : ε * dotProduct h ((Mᵀ * M) *ᵥ h) ≤ ε * C_max :=
      mul_le_mul_of_nonneg_left hM_le hε_pos.le
    have hQ_h := hQ_quad h
    have hlin : (μ₁ - μ₂) * (1 - (dotProduct u₁ h) ^ 2) =
        μ₁ - (μ₂ + (μ₁ - μ₂) * (dotProduct u₁ h) ^ 2) := by ring
    linarith [hα_gt_μ₁]
  -- Step 6: Build W₀ on the T = r - 1 eigenvectors S_rem = {k_max}ᶜ
  let S_rem : Finset (Fin r) := ({k_max} : Finset (Fin r))ᶜ
  have hS_rem_card : S_rem.card = T := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    omega
  let eT : Fin T ≃ ↥S_rem := (Fintype.equivFinOfCardEq (by simp [hS_rem_card])).symm
  have hev_rem_lt : ∀ t : Fin T, 0 < α - ev (eT t).1 := by
    intro t
    have hne : (eT t).1 ≠ k_max := Finset.mem_compl.mp (eT t).2 |> Finset.notMem_singleton.mp
    have hlt := lt_trans (hev_lt_μ₁ (eT t).1 hne) hα_gt_μ₁
    linarith
  let d : Fin T → ℝ := fun t => Real.sqrt (α - ev (eT t).1)
  have hd_pos : ∀ t : Fin T, 0 < d t := fun t => Real.sqrt_pos.mpr (hev_rem_lt t)
  have hd_sq : ∀ t : Fin T, d t * d t = α - ev (eT t).1 := fun t =>
    Real.mul_self_sqrt (hev_rem_lt t).le
  let W₀ : Matrix (Fin T) (Fin r) ℝ := Matrix.of fun t m => d t * b_ε (eT t).1 m
  have hW₀_row : ∀ t : Fin T, W₀ t = d t • b_ε (eT t).1 := fun t => by ext m; rfl
  have hWtW : W₀ᵀ * W₀ = α • (1 : Matrix (Fin r) (Fin r) ℝ) - Q := by
    ext m₁ m₂
    rw [Matrix.mul_apply]
    have h1 : ∑ t : Fin T, W₀ᵀ m₁ t * W₀ t m₂ =
        ∑ t : Fin T, (α - ev (eT t).1) * b_ε (eT t).1 m₁ * b_ε (eT t).1 m₂ := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [W₀, Matrix.transpose_apply, Matrix.of_apply]
      calc (d t * b_ε (eT t).1 m₁) * (d t * b_ε (eT t).1 m₂)
          = (d t * d t) * b_ε (eT t).1 m₁ * b_ε (eT t).1 m₂ := by ring
        _ = (α - ev (eT t).1) * b_ε (eT t).1 m₁ * b_ε (eT t).1 m₂ := by rw [hd_sq t]
    have h2 : ∑ t : Fin T, (α - ev (eT t).1) * b_ε (eT t).1 m₁ * b_ε (eT t).1 m₂ =
        ∑ k ∈ S_rem, (α - ev k) * b_ε k m₁ * b_ε k m₂ := by
      calc ∑ t : Fin T, (α - ev (eT t).1) * b_ε (eT t).1 m₁ * b_ε (eT t).1 m₂
          = ∑ k ∈ S_rem.attach, (α - ev k.1) * b_ε k.1 m₁ * b_ε k.1 m₂ := by
              simpa using Equiv.sum_comp eT (fun k : ↥S_rem => (α - ev k.1) * b_ε k.1 m₁ * b_ε k.1 m₂)
        _ = ∑ k ∈ S_rem, (α - ev k) * b_ε k m₁ * b_ε k m₂ :=
              Finset.sum_attach S_rem (fun k => (α - ev k) * b_ε k m₁ * b_ε k m₂)
    have h3 : ∑ k ∈ S_rem, (α - ev k) * b_ε k m₁ * b_ε k m₂ =
        ∑ k : Fin r, (α - ev k) * b_ε k m₁ * b_ε k m₂ := by
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      have hk_eq : k = k_max := by
        simpa [S_rem] using hk
      subst hk_eq
      dsimp [α]; ring
    have h4 : ∑ k : Fin r, (α - ev k) * b_ε k m₁ * b_ε k m₂ =
        α * (∑ k : Fin r, b_ε k m₁ * b_ε k m₂) - ∑ k : Fin r, ev k * b_ε k m₁ * b_ε k m₂ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h2, h3, h4, herm_complete hQ_herm m₁ m₂, ← herm_spectral_entry hQ_herm m₁ m₂]
    simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hker : ∀ x : Fin r → ℝ, W₀ *ᵥ x = 0 → ∃ c : ℝ, x = c • h := by
    intro x hx
    refine ⟨dotProduct h x, ?_⟩
    conv_lhs => rw [herm_vec_expand hQ_herm x]
    refine Finset.sum_eq_single k_max (fun k _ hk_ne => ?_) (fun hk => ?_)
    · have hk_mem : k ∈ S_rem := by simp [S_rem, hk_ne]
      let t := eT.symm ⟨k, hk_mem⟩
      have ht_eq : (eT t).1 = k := by simp [t]
      have h0 := congrFun hx t
      simp only [Matrix.mulVec, hW₀_row t, smul_dotProduct, smul_eq_mul, Pi.zero_apply, ht_eq] at h0
      have hbk0 : dotProduct (b_ε k) x = 0 := (mul_eq_zero.mp h0).resolve_left (hd_pos t).ne'
      change (dotProduct (b_ε k) x) • b_ε k = 0
      rw [hbk0, zero_smul]
    · exact False.elim (hk (Finset.mem_univ k_max))
  have hWM_nz : ∀ i : Fin s, W₀ *ᵥ (M i) ≠ 0 := by
    intro i h0
    obtain ⟨c, hc⟩ := hker (M i) h0
    have hnorm_Mi : dotProduct (M i) (M i) = c ^ 2 := by
      rw [hc, dotProduct_smul, smul_dotProduct, hh_u, smul_eq_mul, smul_eq_mul, mul_one]; ring
    have hdot_u1 : (dotProduct (M i) u₁) ^ 2 = c ^ 2 * (dotProduct u₁ h) ^ 2 := by
      rw [hc, smul_dotProduct, smul_eq_mul, dotProduct_comm h u₁]; ring
    have hδ_val : δ_fn i = dotProduct (M i) (M i) * (1 - (dotProduct u₁ h) ^ 2) := by
      dsimp [δ_fn]; rw [hdot_u1, ← hnorm_Mi]; ring
    have h1mc_pos : 0 < 1 - (dotProduct u₁ h) ^ 2 := by
      by_contra hle
      have hnp : dotProduct (M i) (M i) * (1 - (dotProduct u₁ h) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hM.row_norm_pos i).le (not_lt.mp hle)
      linarith [hδ_pos i]
    have hterm_le : dotProduct (M i) (M i) / δ_fn i ≤ inv_sum :=
      Finset.single_le_sum (fun j _ => div_nonneg (hM.row_norm_pos j).le (hδ_pos j).le)
        (Finset.mem_univ i)
    have hprod_eq : (dotProduct (M i) (M i) / δ_fn i) * (1 - (dotProduct u₁ h) ^ 2) = 1 := by
      have hne : δ_fn i ≠ 0 := (hδ_pos i).ne'
      rw [div_mul_eq_mul_div, ← hδ_val, div_self hne]
    have h1_le : 1 ≤ inv_sum * (1 - (dotProduct u₁ h) ^ 2) := by
      calc (1 : ℝ) = (dotProduct (M i) (M i) / δ_fn i) * (1 - (dotProduct u₁ h) ^ 2) := hprod_eq.symm
        _ ≤ inv_sum * (1 - (dotProduct u₁ h) ^ 2) :=
              mul_le_mul_of_nonneg_right hterm_le h1mc_pos.le
    have hmul_gap : μ₁ - μ₂ ≤ inv_sum * ((μ₁ - μ₂) * (1 - (dotProduct u₁ h) ^ 2)) := by
      have := mul_le_mul_of_nonneg_left h1_le hgap_pos.le
      linarith
    have hlt_inv : inv_sum * ((μ₁ - μ₂) * (1 - (dotProduct u₁ h) ^ 2)) < inv_sum * (ε * C_max) :=
      mul_lt_mul_of_pos_left hh_align hinv_pos
    have hcomm_inv : inv_sum * (ε * C_max) = ε * C_max * inv_sum := by ring
    linarith [hε_inv]
  -- Rank >= 2 via t₀ = 0, t₁ = 1 (3 ≤ T since T + 1 = r and 4 ≤ r)
  let t₀_idx : Fin T := ⟨0, by omega⟩
  let t₁_idx : Fin T := ⟨1, by omega⟩
  have hrank2 : ∃ x y : Fin T → ℝ,
      dotProduct x x = 1 ∧ dotProduct y y = 1 ∧ dotProduct x y = 0 ∧
      0 < dotProduct (W₀ᵀ *ᵥ x) (W₀ᵀ *ᵥ x) * dotProduct (W₀ᵀ *ᵥ y) (W₀ᵀ *ᵥ y) -
          (dotProduct (W₀ᵀ *ᵥ x) (W₀ᵀ *ᵥ y)) ^ 2 := by
    let x : Fin T → ℝ := Pi.single t₀_idx 1
    let y : Fin T → ℝ := Pi.single t₁_idx 1
    have ht01 : t₀_idx ≠ t₁_idx := by simp [t₀_idx, t₁_idx]
    have hk01 : (eT t₀_idx).1 ≠ (eT t₁_idx).1 := fun heq =>
      ht01 (eT.injective (Subtype.ext heq))
    have hWx : W₀ᵀ *ᵥ x = d t₀_idx • b_ε (eT t₀_idx).1 := by
      ext m; simp [x, W₀, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hWy : W₀ᵀ *ᵥ y = d t₁_idx • b_ε (eT t₁_idx).1 := by
      ext m; simp [y, W₀, Matrix.mulVec, dotProduct, Pi.single_apply]
    refine ⟨x, y, by simp [x], by simp [y], by simp [x, y, ht01], ?_⟩
    rw [hWx, hWy]
    simp only [dotProduct_smul, smul_dotProduct, hb_orth, hk01, ↓reduceIte,
      smul_eq_mul, mul_one, mul_zero]
    have hp0 := hd_pos t₀_idx
    have hp1 := hd_pos t₁_idx
    have hpos_prod : 0 < (d t₀_idx * d t₀_idx) * (d t₁_idx * d t₁_idx) :=
      mul_pos (mul_pos hp0 hp0) (mul_pos hp1 hp1)
    have h0sq : (0 : ℝ) ^ 2 = 0 := by norm_num
    linarith
  -- Nonscalar: exhibit t_hi, t_lo : Fin T with ev (eT t_lo) < μ₂ / 2 < ev (eT t_hi)
  have hquad_orth_h : ∀ y : Fin r → ℝ, dotProduct y y = 1 → dotProduct h y = 0 →
      dotProduct y (Q *ᵥ y) = ∑ t : Fin T, ev (eT t).1 * (dotProduct (b_ε (eT t).1) y) ^ 2 ∧
      ∑ t : Fin T, (dotProduct (b_ε (eT t).1) y) ^ 2 = 1 := by
    intro y hy_u hhy
    have hsum_rem : ∀ f : Fin r → ℝ,
        (∀ k : Fin r, k = k_max → f k * (dotProduct (b_ε k) y) ^ 2 = 0) →
        ∑ k : Fin r, f k * (dotProduct (b_ε k) y) ^ 2 =
        ∑ t : Fin T, f (eT t).1 * (dotProduct (b_ε (eT t).1) y) ^ 2 := by
      intro f hf0
      have hs1 : ∑ k : Fin r, f k * (dotProduct (b_ε k) y) ^ 2 =
          ∑ k ∈ S_rem, f k * (dotProduct (b_ε k) y) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        exact hf0 k (by simpa [S_rem] using hk)
      rw [hs1, ← Finset.sum_attach S_rem (fun k => f k * (dotProduct (b_ε k) y) ^ 2)]
      symm
      simpa using Equiv.sum_comp eT (fun k : ↥S_rem => f k.1 * (dotProduct (b_ε k.1) y) ^ 2)
    have h0_f : ∀ (f : Fin r → ℝ) (k : Fin r), k = k_max → f k * (dotProduct (b_ε k) y) ^ 2 = 0 := by
      intro f k hk
      rw [hk]
      change f k_max * (dotProduct h y) ^ 2 = 0
      rw [hhy]; ring
    refine ⟨?_, ?_⟩
    · rw [herm_quad_expand hQ_herm y, hsum_rem ev (h0_f ev)]
    · have hp := herm_parseval hQ_herm y
      rw [hy_u] at hp
      have hp1 : (1 : ℝ) = ∑ k : Fin r, (1 : ℝ) * (dotProduct (b_ε k) y) ^ 2 := by
        simpa using hp
      rw [hsum_rem (fun _ => 1) (h0_f (fun _ => 1))] at hp1
      simpa using hp1.symm
  have hex_hi : ∃ t_hi : Fin T, μ₂ / 2 < ev (eT t_hi).1 := by
    obtain ⟨c₁, c₂, hcsq, hy_u, hhy⟩ := exists_unit_comb_orth hu₁_u hu₂_u hu12_0 h
    let y := c₁ • u₁ + c₂ • u₂
    have hyQ_ge : μ₂ ≤ dotProduct y (Q *ᵥ y) := by
      have hyA : dotProduct y (A₀ *ᵥ y) = c₁ ^ 2 * μ₁ + c₂ ^ 2 * μ₂ := by
        have hAy : A₀ *ᵥ y = (c₁ * μ₁) • u₁ + (c₂ * μ₂) • u₂ := by
          simp only [y, Matrix.mulVec_add, Matrix.mulVec_smul, hu₁_mul, hu₂_mul, smul_smul]
        have hu21_0 : dotProduct u₂ u₁ = 0 := dotProduct_comm u₁ u₂ ▸ hu12_0
        rw [hAy]
        simp only [y, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
          hu₁_u, hu₂_u, hu12_0, hu21_0, smul_eq_mul]
        ring
      have hM_nn : 0 ≤ dotProduct y ((Mᵀ * M) *ᵥ y) := by
        rw [hMtM_quad y]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
      have hεM_nn : 0 ≤ ε * dotProduct y ((Mᵀ * M) *ᵥ y) := mul_nonneg hε_pos.le hM_nn
      have hQ_y := hQ_quad y
      have h1 : c₁ ^ 2 * μ₂ ≤ c₁ ^ 2 * μ₁ :=
        mul_le_mul_of_nonneg_left hμ_gap.le (sq_nonneg c₁)
      have hsum : (c₁ ^ 2 + c₂ ^ 2) * μ₂ = c₁ ^ 2 * μ₂ + c₂ ^ 2 * μ₂ := add_mul _ _ _
      rw [hcsq, one_mul] at hsum
      linarith only [hQ_y, hyA, hεM_nn, h1, hsum]
    obtain ⟨hq_sum, hp_sum⟩ := hquad_orth_h y hy_u hhy
    by_contra hall_le
    push Not at hall_le
    have hle_half : dotProduct y (Q *ᵥ y) ≤ μ₂ / 2 := by
      rw [hq_sum]
      calc ∑ t : Fin T, ev (eT t).1 * (dotProduct (b_ε (eT t).1) y) ^ 2
          ≤ ∑ t : Fin T, (μ₂ / 2) * (dotProduct (b_ε (eT t).1) y) ^ 2 :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hall_le t) (sq_nonneg _)
        _ = (μ₂ / 2) * ∑ t : Fin T, (dotProduct (b_ε (eT t).1) y) ^ 2 := by rw [← Finset.mul_sum]
        _ = μ₂ / 2 := by rw [hp_sum, mul_one]
    linarith only [hyQ_ge, hle_half, hμ₂_pos]
  have hex_lo : ∃ t_lo : Fin T, ev (eT t_lo).1 < μ₂ / 2 := by
    obtain ⟨c₁, c₂, _, hy_u, hhy⟩ := exists_unit_comb_orth hz₁_u hz₂_u hz12_0 h
    let y := c₁ • z₁ + c₂ • z₂
    have hyQ_lt : dotProduct y (Q *ᵥ y) < μ₂ / 2 := by
      have hAy : A₀ *ᵥ y = 0 := by
        simp only [y, Matrix.mulVec_add, Matrix.mulVec_smul, hz₁_mul, hz₂_mul, smul_zero, add_zero]
      have hM_le := hMtM_le y
      rw [hy_u, mul_one] at hM_le
      have hεM : ε * dotProduct y ((Mᵀ * M) *ᵥ y) ≤ ε * C_max :=
        mul_le_mul_of_nonneg_left hM_le hε_pos.le
      have hQ_y := hQ_quad y
      rw [hAy, dotProduct_zero, zero_add] at hQ_y
      linarith only [hQ_y, hεM, hε_mu2]
    obtain ⟨hq_sum, hp_sum⟩ := hquad_orth_h y hy_u hhy
    by_contra hall_ge
    push Not at hall_ge
    have hge_half : μ₂ / 2 ≤ dotProduct y (Q *ᵥ y) := by
      rw [hq_sum]
      calc μ₂ / 2 = (μ₂ / 2) * ∑ t : Fin T, (dotProduct (b_ε (eT t).1) y) ^ 2 := by rw [hp_sum, mul_one]
        _ = ∑ t : Fin T, (μ₂ / 2) * (dotProduct (b_ε (eT t).1) y) ^ 2 := by rw [Finset.mul_sum]
        _ ≤ ∑ t : Fin T, ev (eT t).1 * (dotProduct (b_ε (eT t).1) y) ^ 2 :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hall_ge t) (sq_nonneg _)
    linarith only [hyQ_lt, hge_half]
  obtain ⟨t_hi, ht_hi⟩ := hex_hi
  obtain ⟨t_lo, ht_lo⟩ := hex_lo
  have ht_ne : t_lo ≠ t_hi := fun heq => by rw [heq] at ht_lo; linarith
  have hk_ne : (eT t_lo).1 ≠ (eT t_hi).1 := fun heq => ht_ne (eT.injective (Subtype.ext heq))
  have hnonsc : ∃ x y : Fin T → ℝ,
      dotProduct x x = 1 ∧ dotProduct y y = 1 ∧ dotProduct x y = 0 ∧
      dotProduct (W₀ᵀ *ᵥ x) (W₀ᵀ *ᵥ y) ≠ 0 := by
    apply orthonormal_pair_of_orth_diff_norm W₀ ht_ne
    · rw [hW₀_row t_lo, hW₀_row t_hi, dotProduct_smul, smul_dotProduct,
          hb_orth, if_neg hk_ne, smul_zero, smul_zero]
    · simp only [hW₀_row t_lo, hW₀_row t_hi, dotProduct_smul, smul_dotProduct,
          hb_orth, ↓reduceIte, smul_eq_mul, mul_one, hd_sq t_lo, hd_sq t_hi]
      intro heq; linarith
  exact ⟨w, α, W₀, h, hw_pos, hα_pos, hh_u, hh_eig, hker, hWtW, hWM_nz, hrank2, hnonsc⟩

/-- Master Completion Theorem (`complete_core_to_proj`):
Combines `build_W0_full_rank` (`r ≤ T`), `build_W0_tight_rank` (`r = T + 1`),
`orthogonal_mix_rows` (`lem:mix`), and `goodProj_of_completion_frame` (`lem:ssp`). -/
lemma complete_core_to_proj {s r T : ℕ} (hs_pos : 0 < s) (hr3 : 3 ≤ r) (hrs : r ≤ s)
    (hT3 : 3 ≤ T) (hr_le_T1 : r ≤ T + 1)
    {F : SimpleGraph (Fin s)} {H₀ : SimpleGraph (Fin (s + T))}
    (hH₀_11 : ∀ i j : Fin s, H₀.Adj (Fin.castAdd T i) (Fin.castAdd T j) ↔ F.Adj i j)
    (hH₀_12 : ∀ (i : Fin s) (a : Fin T), ¬ H₀.Adj (Fin.castAdd T i) (Fin.natAdd s a))
    (hH₀_22 : ∀ a b : Fin T, ¬ H₀.Adj (Fin.natAdd s a) (Fin.natAdd s b))
    {M : Matrix (Fin s) (Fin r) ℝ} (hM : IsCoreGram F M) (hsf : IsStressFree F M)
    (hfull : ∀ x : Fin r → ℝ, M *ᵥ x = 0 → x = 0)
    (htight : r = T + 1 → ∃ u v : Fin s, u ≠ v ∧ ¬ F.Adj u v) :
    ∃ P : Matrix (Fin (s + T)) (Fin (s + T)) ℝ, IsGoodProj H₀ P := by
  by_cases hrT : r ≤ T
  · obtain ⟨w, α, W₀, hw_pos, hα_pos, hWtW₀, hker₀, hrank2, hnonsc⟩ :=
      build_W0_full_rank hs_pos hr3 hrT hM hfull
    have hWM_nz₀ : ∀ i : Fin s, W₀ *ᵥ (M i) ≠ 0 := by
      intro i h0
      have hMi0 := hker₀ (M i) h0
      have hpos := hM.row_norm_pos i
      rw [hMi0, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨R, hRtR, hRRt, hW_pos, hWM_nz, hWM_np, hWW_nz, hWW_np⟩ :=
      orthogonal_mix_rows hs_pos hM.row_norm_pos W₀ hrank2 hnonsc hWM_nz₀
    let W : Matrix (Fin T) (Fin r) ℝ := Rᵀ * W₀
    have hWtW : Wᵀ * W = α • (1 : Matrix (Fin r) (Fin r) ℝ) - Mᵀ * Matrix.diagonal w * M := by
      calc (Rᵀ * W₀)ᵀ * (Rᵀ * W₀)
          = W₀ᵀ * (R * Rᵀ) * W₀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose,
                  Matrix.mul_assoc W₀ᵀ R (Rᵀ * W₀), ← Matrix.mul_assoc R Rᵀ W₀,
                  ← Matrix.mul_assoc W₀ᵀ (R * Rᵀ) W₀]
        _ = W₀ᵀ * W₀ := by rw [hRRt, Matrix.mul_one]
        _ = _ := hWtW₀
    have hker_W : ∀ x : Fin r → ℝ, W *ᵥ x = 0 → x = 0 := by
      intro x hx
      apply hker₀ x
      have hRx := congrArg (R *ᵥ ·) hx
      dsimp only [W] at hRx
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hRRt,
          Matrix.one_mul] at hRx
      exact hRx
    exact goodProj_of_completion_frame hr3 hrs hT3 hH₀_11 hH₀_12 hH₀_22 hM hsf hw_pos hα_pos
      hWtW hW_pos hWM_nz hWM_np hWW_nz hWW_np (Or.inl hker_W)
  · have hTr : T + 1 = r := by omega
    have hr4 : 4 ≤ r := by omega
    obtain ⟨u₀, v₀, huv₀, hnadj₀⟩ := htight hTr.symm
    obtain ⟨w, α, W₀, h, hw_pos, hα_pos, hh_u, hh_eig, hker₀, hWtW₀, hWM_nz₀, hrank2, hnonsc⟩ :=
      build_W0_tight_rank hs_pos hr4 hTr hM hfull huv₀ hnadj₀
    obtain ⟨R, hRtR, hRRt, hW_pos, hWM_nz, hWM_np, hWW_nz, hWW_np⟩ :=
      orthogonal_mix_rows hs_pos hM.row_norm_pos W₀ hrank2 hnonsc hWM_nz₀
    let W : Matrix (Fin T) (Fin r) ℝ := Rᵀ * W₀
    have hWtW : Wᵀ * W = α • (1 : Matrix (Fin r) (Fin r) ℝ) - Mᵀ * Matrix.diagonal w * M := by
      calc (Rᵀ * W₀)ᵀ * (Rᵀ * W₀)
          = W₀ᵀ * (R * Rᵀ) * W₀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose,
                  Matrix.mul_assoc W₀ᵀ R (Rᵀ * W₀), ← Matrix.mul_assoc R Rᵀ W₀,
                  ← Matrix.mul_assoc W₀ᵀ (R * Rᵀ) W₀]
        _ = W₀ᵀ * W₀ := by rw [hRRt, Matrix.mul_one]
        _ = _ := hWtW₀
    have hker_W : ∀ x : Fin r → ℝ, W *ᵥ x = 0 → ∃ c : ℝ, x = c • h := by
      intro x hx
      apply hker₀ x
      have hRx := congrArg (R *ᵥ ·) hx
      dsimp only [W] at hRx
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hRRt,
          Matrix.one_mul] at hRx
      exact hRx
    exact goodProj_of_completion_frame hr3 hrs hT3 hH₀_11 hH₀_12 hH₀_22 hM hsf hw_pos hα_pos
      hWtW hW_pos hWM_nz hWM_np hWW_nz hWW_np (Or.inr ⟨h, hh_u, hh_eig, hker_W⟩)


lemma mem_edgePairs {n : ℕ} {H : SimpleGraph (Fin n)} {p : Fin n × Fin n} :
    p ∈ edgePairs H ↔ p.1 < p.2 ∧ H.Adj p.1 p.2 := by
  unfold edgePairs
  simp

lemma IsGoodProj.reindexEquiv {n n' : ℕ} {H : SimpleGraph (Fin n)} {H' : SimpleGraph (Fin n')}
    {P : Matrix (Fin n) (Fin n) ℝ} (h : IsGoodProj H P) (σ : Fin n' ≃ Fin n)
    (hH : ∀ i j, H'.Adj i j ↔ H.Adj (σ i) (σ j)) :
    IsGoodProj H' (P.submatrix σ σ) where
  symm := h.symm.submatrix σ
  idem := by rw [Matrix.submatrix_mul_equiv, h.idem]
  trace_ge := by
    have htr : (P.submatrix σ σ).trace = P.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp σ (fun i => P i i)
    linarith [h.trace_ge]
  trace_le := by
    have htr : (P.submatrix σ σ).trace = P.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp σ (fun i => P i i)
    have hn_eq : n' = n := by simpa using Fintype.card_congr σ
    subst hn_eq
    linarith [h.trace_le]
  diag_pos := fun i => h.diag_pos (σ i)
  nonpar := fun i j hij => h.nonpar (σ i) (σ j) (σ.injective.ne hij)
  support := fun i j hij => (h.support (σ i) (σ j) (σ.injective.ne hij)).trans (hH i j).symm
  ssp := by
    intro X hXsymm hXdiag hXsupp hXP
    let Y := X.submatrix σ.symm σ.symm
    have hYsymm : Y.IsSymm := hXsymm.submatrix σ.symm
    have hYdiag : ∀ i, Y i i = 0 := fun i => hXdiag (σ.symm i)
    have hYsupp : ∀ i j, ¬ H.Adj i j → Y i j = 0 := fun i j hn =>
      hXsupp (σ.symm i) (σ.symm j) (by simpa [hH] using hn)
    have hPeq : (P.submatrix σ σ).submatrix σ.symm σ.symm = P := by ext i j; simp
    have hYP : Y * P = P * Y := by
      have h1 : (X * P.submatrix σ σ).submatrix σ.symm σ.symm =
          (P.submatrix σ σ * X).submatrix σ.symm σ.symm := by rw [hXP]
      rw [← Matrix.submatrix_mul_equiv X (P.submatrix σ σ) σ.symm σ.symm σ.symm,
          ← Matrix.submatrix_mul_equiv (P.submatrix σ σ) X σ.symm σ.symm σ.symm, hPeq] at h1
      exact h1
    have hY0 := h.ssp Y hYsymm hYdiag hYsupp hYP
    ext i j
    have := congrArg (fun M => M (σ i) (σ j)) hY0
    simpa [Y] using this


lemma card_edgePairs_eq_card_edgeFinset {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    (edgePairs H).card = H.edgeFinset.card := by
  classical
  refine Finset.card_bij (fun p _ => s(p.1, p.2))
    (fun p hp => by
      have hp' : p.1 < p.2 ∧ H.Adj p.1 p.2 := by simpa [edgePairs] using hp
      exact SimpleGraph.mem_edgeFinset.mpr hp'.2)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have h1 : p₁.1 < p₁.2 ∧ H.Adj p₁.1 p₁.2 := by simpa [edgePairs] using hp₁
      have h2 : p₂.1 < p₂.2 ∧ H.Adj p₂.1 p₂.2 := by simpa [edgePairs] using hp₂
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · exfalso; rw [ha, hb] at h1; exact lt_asymm h1.1 h2.1)
    (fun e he => by
      refine Sym2.ind (fun a b he' => ?_) e he
      have hadj : H.Adj a b := SimpleGraph.mem_edgeFinset.mp he'
      have hab_ne : a ≠ b := H.ne_of_adj hadj
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact ⟨(a, b), by simp [edgePairs, hlt, hadj], rfl⟩
      · exact False.elim (hab_ne rfl)
      · exact ⟨(b, a), by simp [edgePairs, hgt, hadj.symm], Sym2.eq_swap⟩)

lemma exists_nonadj_of_lt_clique {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hlt : 2 * H.edgeFinset.card < n * (n - 1)) :
    ∃ u v : Fin n, u < v ∧ ¬ H.Adj u v := by
  by_contra hall
  push Not at hall
  have hall_ne : ∀ i j : Fin n, i ≠ j → H.Adj i j := by
    intro i j hij
    rcases lt_trichotomy i j with h1 | rfl | h2
    · exact hall i j h1
    · exact False.elim (hij rfl)
    · exact (hall j i h2).symm
  have hdeg_all : ∀ v : Fin n, H.degree v = n - 1 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : H.neighborFinset v = ({v} : Finset (Fin n))ᶜ := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_compl, Finset.mem_singleton]
      exact ⟨fun h => (H.ne_of_adj h).symm, fun h => hall_ne v w (Ne.symm h)⟩
    rw [hnb, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hsum_val : ∑ v : Fin n, H.degree v = n * (n - 1) := by simp [hdeg_all]
  omega


lemma good_proj_of_exact_budget :
    ∀ (d : ℕ) (H : SimpleGraph (Fin (d + 5))),
      Nat.card H.edgeSet + 3 = d + 5 →
      ∃ P : Matrix (Fin (d + 5)) (Fin (d + 5)) ℝ, IsGoodProj H P := by
  intro d
  induction d with
  | zero =>
    intro H hcard_nat
    classical
    have hcard_fin : H.edgeFinset.card = 2 := by
      have hc : Nat.card H.edgeSet = H.edgeFinset.card := by simp [SimpleGraph.edgeFinset_card]
      omega
    have hcard_ep : (edgePairs H).card = 2 := (card_edgePairs_eq_card_edgeFinset H).trans hcard_fin
    obtain ⟨p₁, p₂, hp_ne, hp_eq⟩ := Finset.card_eq_two.mp hcard_ep
    have hp1_mem : p₁ ∈ edgePairs H := by rw [hp_eq]; simp
    have hp2_mem : p₂ ∈ edgePairs H := by rw [hp_eq]; simp
    have hp1_prop : p₁.1 < p₁.2 ∧ H.Adj p₁.1 p₁.2 := by simpa [edgePairs] using hp1_mem
    have hp2_prop : p₂.1 < p₂.2 ∧ H.Adj p₂.1 p₂.2 := by simpa [edgePairs] using hp2_mem
    refine good_proj_five_two_edges H hp1_prop.1 hp2_prop.1 hp_ne fun i j => ?_
    constructor
    · intro hadj
      have hij : i ≠ j := H.ne_of_adj hadj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hm : (i, j) ∈ edgePairs H := by simp [edgePairs, hlt, hadj]
        rw [hp_eq] at hm
        rcases Finset.mem_insert.mp hm with heq1 | hm2
        · rcases Prod.mk.inj heq1 with ⟨h1, h2⟩
          exact Or.inl ⟨h1, h2⟩
        · have heq2 := Finset.mem_singleton.mp hm2
          rcases Prod.mk.inj heq2 with ⟨h1, h2⟩
          exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · exact False.elim (hij rfl)
      · have hm : (j, i) ∈ edgePairs H := by simp [edgePairs, hgt, hadj.symm]
        rw [hp_eq] at hm
        rcases Finset.mem_insert.mp hm with heq1 | hm2
        · rcases Prod.mk.inj heq1 with ⟨h1, h2⟩
          exact Or.inr (Or.inl ⟨h2, h1⟩)
        · have heq2 := Finset.mem_singleton.mp hm2
          rcases Prod.mk.inj heq2 with ⟨h1, h2⟩
          exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hp1_prop.2
      · exact hp1_prop.2.symm
      · exact hp2_prop.2
      · exact hp2_prop.2.symm
  | succ d ih =>
    intro H hcard_nat
    classical
    let m := d + 5
    change SimpleGraph (Fin (m + 1)) at H
    have hedges : H.edgeFinset.card = d + 3 := by
      have hc : Nat.card H.edgeSet = H.edgeFinset.card := by simp [SimpleGraph.edgeFinset_card]
      omega
    by_cases hex1 : ∃ z : Fin (m + 1), H.degree z = 1
    · -- Degree-1 branch: swap z to Fin.last m, delete it, apply IH + pendant_extend_fin
      obtain ⟨z, hz_deg⟩ := hex1
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap z (Fin.last m)
      let H₁ : SimpleGraph (Fin (m + 1)) := H.comap σ.symm
      let iso₁ : H₁ ≃g H := { toEquiv := σ.symm, map_rel_iff' := Iff.rfl }
      have hlast_symm : σ.symm (Fin.last m) = z := by simp [σ]
      have hH₁_deg_last : H₁.degree (Fin.last m) = 1 := by
        have hd : H.degree (σ.symm (Fin.last m)) = H₁.degree (Fin.last m) := iso₁.degree_eq (Fin.last m)
        rw [← hd, hlast_symm, hz_deg]
      obtain ⟨p_full, hp_adj, hp_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hH₁_deg_last
      have hp_ne_last : p_full ≠ Fin.last m := (H₁.ne_of_adj hp_adj).symm
      obtain ⟨p, rfl⟩ : ∃ p : Fin m, Fin.castSucc p = p_full :=
        Fin.exists_castSucc_eq.mpr hp_ne_last
      let H' : SimpleGraph (Fin m) := H₁.comap Fin.castSucc
      have hH_new : ∀ i : Fin m, H₁.Adj (Fin.castSucc i) (Fin.last m) ↔ i = p := by
        intro i
        constructor
        · intro hadj
          exact Fin.castSucc_injective m (hp_uniq (Fin.castSucc i) hadj.symm)
        · rintro rfl; exact hp_adj.symm
      have hdeg_split : ∀ i : Fin m,
          H₁.degree (Fin.castSucc i) = H'.degree i + (if i = p then 1 else 0) := by
        intro i
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hnb : H₁.neighborFinset (Fin.castSucc i) =
            (H'.neighborFinset i).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ ∪
            (if i = p then {Fin.last m} else ∅) := by
          ext a
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          rcases fin_eq_castSucc_or_last a with ⟨j, rfl⟩ | rfl
          · have hnot_mem : Fin.castSucc j ∉
                (if i = p then ({Fin.last m} : Finset (Fin (m + 1))) else ∅) := by
              by_cases hip : i = p <;> simp [hip, Fin.castSucc_ne_last]
            simp [H', (Fin.castSucc_injective m).eq_iff, hnot_mem]
          · have hnot_ex : ¬ ∃ k : Fin m, H'.Adj i k ∧ Fin.castSucc k = Fin.last m := by
              rintro ⟨k, _, hk⟩; exact Fin.castSucc_ne_last k hk
            simp only [hnot_ex, false_or, hH_new]
            by_cases hip : i = p <;> simp [hip]
        rw [hnb, Finset.card_union_of_disjoint]
        · simp only [Finset.card_map]
          by_cases hip : i = p <;> simp [hip]
        · rw [Finset.disjoint_left]
          intro a ha1 ha2
          rcases Finset.mem_map.mp ha1 with ⟨j, _, rfl⟩
          by_cases hip : i = p <;> simp [hip, Fin.castSucc_ne_last] at ha2
      have hsum_H₁ : ∑ a : Fin (m + 1), H₁.degree a = ∑ v : Fin (m + 1), H.degree v := by
        rw [← Equiv.sum_comp σ.symm (fun v => H.degree v)]
        exact Finset.sum_congr rfl fun a _ => (iso₁.degree_eq a).symm
      have hsum_cast : ∑ a : Fin (m + 1), H₁.degree a = (∑ i : Fin m, H'.degree i) + 2 := by
        rw [Fin.sum_univ_castSucc, hH₁_deg_last]
        have hs : ∑ i : Fin m, H₁.degree (Fin.castSucc i) = (∑ i : Fin m, H'.degree i) + 1 := by
          simp_rw [hdeg_split, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        omega
      have hcard_H' : Nat.card H'.edgeSet + 3 = d + 5 := by
        have hc' : Nat.card H'.edgeSet = H'.edgeFinset.card := by simp [SimpleGraph.edgeFinset_card]
        have hsH := H.sum_degrees_eq_twice_card_edges
        have hsH' := H'.sum_degrees_eq_twice_card_edges
        omega
      obtain ⟨P_old, hGood_old⟩ := ih H' hcard_H'
      obtain ⟨P₁, hGood₁⟩ := pendant_extend_fin (Hplus := H₁) hGood_old p (fun _ _ => Iff.rfl) hH_new
      exact ⟨P₁.submatrix σ σ, hGood₁.reindexEquiv σ fun i j => by simp [H₁, σ]⟩
    · -- Leaf-free branch: partition vertices into S = {v | 2 ≤ deg v} and I = {v | deg v = 0}
      push Not at hex1
      have hdeg_0_or_2 : ∀ v : Fin (m + 1), H.degree v = 0 ∨ 2 ≤ H.degree v := by
        intro v; have := hex1 v; omega
      let S : Finset (Fin (m + 1)) := Finset.univ.filter fun v => 2 ≤ H.degree v
      let I : Finset (Fin (m + 1)) := Sᶜ
      let s := S.card
      let T := I.card
      have hsT : s + T = m + 1 := by
        have hle : s ≤ m + 1 := by simpa [s] using Finset.card_le_univ S
        have hI : T = (m + 1) - s := by simp [T, I, s, Finset.card_compl]
        omega
      have hI_deg0 : ∀ v ∈ I, H.degree v = 0 := by
        intro v hv
        have hnot2 : ¬ 2 ≤ H.degree v := by simpa [I, S] using hv
        exact (hdeg_0_or_2 v).resolve_right hnot2
      have hI_nadj : ∀ v ∈ I, ∀ w : Fin (m + 1), ¬ H.Adj v w := by
        intro v hv w hadj
        have hmem : w ∈ H.neighborFinset v := (SimpleGraph.mem_neighborFinset H v w).mpr hadj
        have hpos : 0 < (H.neighborFinset v).card := Finset.card_pos.mpr ⟨w, hmem⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree, hI_deg0 v hv] at hpos
        omega
      have hs_pos : 0 < s := by
        by_contra hs0
        have hemp : S = ∅ := Finset.card_eq_zero.mp (by omega)
        have hall0 : ∀ v : Fin (m + 1), H.degree v = 0 := by
          intro v
          apply hI_deg0 v
          simp [I, hemp]
        have hsH := H.sum_degrees_eq_twice_card_edges
        simp only [hall0, Finset.sum_const_zero] at hsH
        omega
      let eS : Fin s ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [s])).symm
      let eI : Fin T ≃ ↥I := (Fintype.equivFinOfCardEq (by simp [T])).symm
      let τ_to : Fin (s + T) → Fin (m + 1) :=
        Fin.addCases (fun i => (eS i).1) (fun a => (eI a).1)
      have hτ_inj : Function.Injective τ_to := by
        intro x y hxy
        rcases fin_eq_castAdd_or_natAdd x with ⟨i, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases fin_eq_castAdd_or_natAdd y with ⟨j, rfl⟩ | ⟨b, rfl⟩
        · simp only [τ_to, Fin.addCases_left] at hxy
          exact congrArg (Fin.castAdd T) (eS.injective (Subtype.ext hxy))
        · simp only [τ_to, Fin.addCases_left, Fin.addCases_right] at hxy
          have hmS : (eS i).1 ∈ S := (eS i).2
          have hmI : (eI b).1 ∈ I := (eI b).2
          rw [← hxy] at hmI
          exact False.elim ((Finset.mem_compl.mp hmI) hmS)
        · simp only [τ_to, Fin.addCases_left, Fin.addCases_right] at hxy
          have hmS : (eS j).1 ∈ S := (eS j).2
          have hmI : (eI a).1 ∈ I := (eI a).2
          rw [hxy] at hmI
          exact False.elim ((Finset.mem_compl.mp hmI) hmS)
        · simp only [τ_to, Fin.addCases_right] at hxy
          exact congrArg (Fin.natAdd s) (eI.injective (Subtype.ext hxy))
      have hτ_bij : Function.Bijective τ_to :=
        (Fintype.bijective_iff_injective_and_card τ_to).mpr ⟨hτ_inj, by simp [hsT]⟩
      let τ : Fin (s + T) ≃ Fin (m + 1) := Equiv.ofBijective τ_to hτ_bij
      have hτ_1 : ∀ i : Fin s, τ (Fin.castAdd T i) = (eS i).1 := fun i => by simp [τ, τ_to]
      have hτ_2 : ∀ a : Fin T, τ (Fin.natAdd s a) = (eI a).1 := fun a => by simp [τ, τ_to]
      let H₀ : SimpleGraph (Fin (s + T)) := H.comap τ
      let F : SimpleGraph (Fin s) := H.comap (fun i => (eS i).1)
      have hH₀_11 : ∀ i j : Fin s, H₀.Adj (Fin.castAdd T i) (Fin.castAdd T j) ↔ F.Adj i j :=
        fun i j => by simp [H₀, F, hτ_1]
      have hH₀_12 : ∀ (i : Fin s) (a : Fin T), ¬ H₀.Adj (Fin.castAdd T i) (Fin.natAdd s a) := by
        intro i a hadj
        change H.Adj (τ (Fin.castAdd T i)) (τ (Fin.natAdd s a)) at hadj
        rw [hτ_2] at hadj
        exact hI_nadj (eI a).1 (eI a).2 _ hadj.symm
      have hH₀_22 : ∀ a b : Fin T, ¬ H₀.Adj (Fin.natAdd s a) (Fin.natAdd s b) := by
        intro a b hadj
        change H.Adj (τ (Fin.natAdd s a)) (τ (Fin.natAdd s b)) at hadj
        rw [hτ_2] at hadj
        exact hI_nadj (eI a).1 (eI a).2 _ hadj
      -- Check F.degree i = H.degree (eS i).1 ≥ 2 and F.edgeFinset.card = H.edgeFinset.card
      have hF_deg_eq : ∀ i : Fin s, F.degree i = H.degree (eS i).1 := by
        intro i
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        have heS_inj : Function.Injective (fun j : Fin s => (eS j).1) :=
          fun j₁ j₂ h => eS.injective (Subtype.ext h)
        have hnb : H.neighborFinset (eS i).1 =
            (F.neighborFinset i).map ⟨fun j => (eS j).1, heS_inj⟩ := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · intro hadj
            have hw_S : w ∈ S := by
              by_contra hw_not
              have hw_I : w ∈ I := Finset.mem_compl.mpr hw_not
              exact hI_nadj w hw_I (eS i).1 hadj.symm
            let j := eS.symm ⟨w, hw_S⟩
            refine ⟨j, ?_, by simp [j]⟩
            change H.Adj (eS i).1 (eS j).1
            simpa [j] using hadj
          · rintro ⟨j, hj, rfl⟩
            exact hj
        rw [hnb, Finset.card_map]
      have hF_deg_ge2 : ∀ i : Fin s, 2 ≤ F.degree i := fun i => by
        rw [hF_deg_eq i]
        exact (Finset.mem_filter.mp (eS i).2).2
      have hF_edges : F.edgeFinset.card = d + 3 := by
        have hsum_F : ∑ i : Fin s, F.degree i = ∑ v : Fin (m + 1), H.degree v := by
          calc ∑ i : Fin s, F.degree i
              = ∑ i : Fin s, H.degree (eS i).1 := Finset.sum_congr rfl fun i _ => hF_deg_eq i
            _ = ∑ x ∈ S.attach, H.degree x.1 := by
                  simpa using Equiv.sum_comp eS (fun x : ↥S => H.degree x.1)
            _ = ∑ v ∈ S, H.degree v := Finset.sum_attach S (fun v => H.degree v)
            _ = ∑ v : Fin (m + 1), H.degree v := by
                  refine Finset.sum_subset (Finset.subset_univ S) fun v _ hv => ?_
                  exact hI_deg0 v (Finset.mem_compl.mpr hv)
        have hsF := F.sum_degrees_eq_twice_card_edges
        have hsH := H.sum_degrees_eq_twice_card_edges
        omega
      have hs_le_F : s ≤ F.edgeFinset.card := by
        have hsF := F.sum_degrees_eq_twice_card_edges
        have h2s : 2 * s ≤ ∑ i : Fin s, F.degree i := by
          calc 2 * s = ∑ _i : Fin s, 2 := by simp [mul_comm]
            _ ≤ ∑ i : Fin s, F.degree i := Finset.sum_le_sum fun i _ => hF_deg_ge2 i
        omega
      let k := F.edgeFinset.card - s
      have hTk : T = k + 3 := by
        dsimp [k]; omega
      obtain ⟨r, M, hr3, hrs, hr_le_k4, hM, hsf, hfull, htight_k⟩ :=
        exists_full_rank_core_gram hs_pos F hF_deg_ge2
      have hT3 : 3 ≤ T := by omega
      have hr_le_T1 : r ≤ T + 1 := by omega
      have htight_T : r = T + 1 → ∃ u v : Fin s, u ≠ v ∧ ¬ F.Adj u v :=
        fun hrT => htight_k (by omega)
      obtain ⟨P₀, hGood₀⟩ := complete_core_to_proj hs_pos hr3 hrs hT3 hr_le_T1
        hH₀_11 hH₀_12 hH₀_22 hM hsf hfull htight_T
      exact ⟨P₀.submatrix τ.symm τ.symm, hGood₀.reindexEquiv τ.symm fun x y => by simp [H₀]⟩

lemma good_proj_of_le_budget :
    ∀ (gap : ℕ) {d : ℕ} (H : SimpleGraph (Fin (d + 5))),
      Nat.card H.edgeSet + 3 + gap = d + 5 →
      ∃ P : Matrix (Fin (d + 5)) (Fin (d + 5)) ℝ, IsGoodProj H P := by
  intro gap
  induction gap with
  | zero =>
    intro d H hcard
    exact good_proj_of_exact_budget d H (by omega)
  | succ g ih =>
    intro d H hcard
    classical
    have hc : Nat.card H.edgeSet = H.edgeFinset.card := by simp [SimpleGraph.edgeFinset_card]
    have hlt_clique : 2 * H.edgeFinset.card < (d + 5) * ((d + 5) - 1) := by
      have hsub : (d + 5) - 1 = d + 4 := by omega
      have hle : H.edgeFinset.card ≤ d + 1 := by omega
      rw [hsub]
      nlinarith
    obtain ⟨u₀, v₀, huv, hnadj⟩ := exists_nonadj_of_lt_clique H hlt_clique
    let H' : SimpleGraph (Fin (d + 5)) := H ⊔ SimpleGraph.edge u₀ v₀
    have hH'_edges : H'.edgeFinset = insert s(u₀, v₀) H.edgeFinset := by
      ext e
      refine Sym2.ind (fun a b => ?_) e
      simp only [H', SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj,
        SimpleGraph.edge_adj, Finset.mem_insert, Sym2.eq_iff]
      constructor
      · rintro (hH | ⟨hpair, _⟩)
        · exact Or.inr hH
        · exact Or.inl hpair
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hH)
        · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv.ne⟩
        · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.ne.symm⟩
        · exact Or.inl hH
    have hnot_mem : s(u₀, v₀) ∉ H.edgeFinset := fun hm =>
      hnadj (SimpleGraph.mem_edgeFinset.mp hm)
    have hcard' : Nat.card H'.edgeSet + 3 + g = d + 5 := by
      have hc' : Nat.card H'.edgeSet = H'.edgeFinset.card := by simp [SimpleGraph.edgeFinset_card]
      rw [hc', hH'_edges, Finset.card_insert_of_notMem hnot_mem]
      omega
    obtain ⟨P', hGood'⟩ := ih H' hcard'
    have hadj' : H'.Adj u₀ v₀ := by
      simp [H', SimpleGraph.sup_adj, SimpleGraph.edge_adj, huv.ne]
    refine ssp_delete_edge hGood' huv hadj' fun i j => ?_
    simp only [H', SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    constructor
    · intro hij
      refine ⟨Or.inl hij, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnadj hij
      · exact hnadj hij.symm
    · rintro ⟨hij | ⟨hpair, _⟩, hnot⟩
      · exact hij
      · exact False.elim (hnot hpair)

lemma main_solution :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Nat.card Gᶜ.edgeSet + 3 ≤ n →
      OMA.S_arxiv_2411_12917.q G = 2 := by
  intro n G hbudget
  classical
  have hn3 : 3 ≤ n := by omega
  by_cases hn5 : 5 ≤ n
  · obtain ⟨d, rfl⟩ : ∃ d, n = d + 5 := ⟨n - 5, by omega⟩
    let gap := (d + 5) - (Nat.card Gᶜ.edgeSet + 3)
    obtain ⟨P, hGood⟩ := good_proj_of_le_budget gap Gᶜ (by omega)
    have hc : Nat.card Gᶜ.edgeSet = Gᶜ.edgeFinset.card := by simp [SimpleGraph.edgeFinset_card]
    have hlt_clique : 2 * Gᶜ.edgeFinset.card < (d + 5) * ((d + 5) - 1) := by
      have hsub : (d + 5) - 1 = d + 4 := by omega
      have hle : Gᶜ.edgeFinset.card ≤ d + 2 := by omega
      rw [hsub]
      nlinarith
    obtain ⟨u₀, v₀, huv, hnGc⟩ := exists_nonadj_of_lt_clique Gᶜ hlt_clique
    have hadj_G : G.Adj u₀ v₀ := by
      by_contra hnG
      exact hnGc ((G.compl_adj u₀ v₀).mpr ⟨huv.ne, hnG⟩)
    have hP0 : P ≠ 0 := by
      intro h0
      have htr : P.trace = 0 := by simp [h0]
      linarith [hGood.trace_ge]
    have hP1 : P ≠ 1 := by
      intro h1
      have htr : P.trace = ((d + 5 : ℕ) : ℝ) := by simp [h1, Matrix.trace]
      linarith [hGood.trace_le]
    refine q_eq_two_of_projector ⟨u₀, v₀, hadj_G⟩ P hGood.symm hGood.idem hP0 hP1 fun i j hij => ?_
    exact (hGood.support i j hij).trans (by simp [G.compl_adj i j, hij])
  · have hc : Nat.card Gᶜ.edgeSet = Gᶜ.edgeFinset.card := by simp [SimpleGraph.edgeFinset_card]
    interval_cases n
    · -- n = 3: complement has 0 edges, so G = ⊤
      have hemp : Gᶜ.edgeFinset = ∅ := Finset.card_eq_zero.mp (by omega)
      have hG_top : G = ⊤ := by
        ext i j
        simp only [SimpleGraph.top_adj]
        constructor
        · exact G.ne_of_adj
        · intro hij
          by_contra hnG
          have hm : s(i, j) ∈ Gᶜ.edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr ((G.compl_adj i j).mpr ⟨hij, hnG⟩)
          rw [hemp] at hm
          exact Finset.notMem_empty _ hm
      rw [hG_top]
      exact q_top_eq_two (by omega)
    · -- n = 4: complement has 0 or 1 edge
      have hle1 : Gᶜ.edgeFinset.card ≤ 1 := by omega
      by_cases hc0 : Gᶜ.edgeFinset.card = 0
      · have hemp : Gᶜ.edgeFinset = ∅ := Finset.card_eq_zero.mp hc0
        have hG_top : G = ⊤ := by
          ext i j
          simp only [SimpleGraph.top_adj]
          constructor
          · exact G.ne_of_adj
          · intro hij
            by_contra hnG
            have hm : s(i, j) ∈ Gᶜ.edgeFinset :=
              SimpleGraph.mem_edgeFinset.mpr ((G.compl_adj i j).mpr ⟨hij, hnG⟩)
            rw [hemp] at hm
            exact Finset.notMem_empty _ hm
        rw [hG_top]
        exact q_top_eq_two (by omega)
      · have hc1 : (edgePairs Gᶜ).card = 1 := by
          rw [card_edgePairs_eq_card_edgeFinset Gᶜ]; omega
        obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hc1
        have hp0_mem : p₀ ∈ edgePairs Gᶜ := by rw [hp₀]; simp
        have hp0_prop : p₀.1 < p₀.2 ∧ Gᶜ.Adj p₀.1 p₀.2 := mem_edgePairs.mp hp0_mem
        refine q_four_one_edge hp0_prop.1.ne fun i j => ?_
        constructor
        · intro hadj
          have hij : i ≠ j := Gᶜ.ne_of_adj hadj
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · have hm : (i, j) ∈ edgePairs Gᶜ := mem_edgePairs.mpr ⟨hlt, hadj⟩
            rw [hp₀] at hm
            rcases Prod.mk.inj (Finset.mem_singleton.mp hm) with ⟨h1, h2⟩
            exact Or.inl ⟨h1, h2⟩
          · exact False.elim (hij rfl)
          · have hm : (j, i) ∈ edgePairs Gᶜ := mem_edgePairs.mpr ⟨hgt, hadj.symm⟩
            rw [hp₀] at hm
            rcases Prod.mk.inj (Finset.mem_singleton.mp hm) with ⟨h1, h2⟩
            exact Or.inr ⟨h2, h1⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hp0_prop.2
          · exact hp0_prop.2.symm

end OMA.Arxiv241112917

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_12917.main :=
  OMA.Arxiv241112917.main_solution
