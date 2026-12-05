import OMAStatements.S_mo_292604
import Mathlib

open OMA.S_mo_292604 Matrix

private theorem ray {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ) (hM : M.IsSymm)
    (lb : ℝ) (h : ∀ μ ∈ eigenvalueSet M, lb ≤ μ) (v : α → ℝ) :
    lb * (v ⬝ᵥ v) ≤ v ⬝ᵥ M *ᵥ v := by
  have hN : (M - lb • (1 : Matrix α α ℝ)).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, transpose_one, hM.eq]
  have hP : (M - lb • (1 : Matrix α α ℝ)).PosSemidef := by
    rw [hN.posSemidef_iff_eigenvalues_nonneg]
    intro j
    have e := hN.mulVec_eigenvectorBasis j
    have ne : (⇑(hN.eigenvectorBasis j) : α → ℝ) ≠ 0 := by
      intro h0
      have := (hN.eigenvectorBasis).orthonormal.ne_zero j
      apply this
      ext i
      simpa using congrFun h0 i
    have := h (hN.eigenvalues j + lb) ⟨_, ne, by
      rw [sub_mulVec, smul_mulVec, one_mulVec] at e
      rw [add_smul, ← e]; abel⟩
    simp only [Pi.zero_apply]; linarith
  have := hP.re_dotProduct_nonneg v
  simp only [star_trivial, RCLike.re_to_real, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
  linarith

private theorem rayU {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ) (hM : M.IsSymm)
    (ub : ℝ) (h : ∀ μ ∈ eigenvalueSet M, μ ≤ ub) (v : α → ℝ) :
    v ⬝ᵥ M *ᵥ v ≤ ub * (v ⬝ᵥ v) := by
  have := ray (-M) hM.neg (-ub) (fun μ ⟨w, hw, e⟩ => by
    have := h (-μ) ⟨w, hw, by rw [neg_mulVec] at e; rw [neg_smul, ← e, neg_neg]⟩
    linarith) v
  simp only [neg_mulVec, dotProduct_neg] at this
  linarith

private theorem sn {α : Type*} [Fintype α] (v : α → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem sp {α : Type*} [Fintype α] {v : α → ℝ} (h : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (sn v) (Ne.symm (dotProduct_self_eq_zero.not.mpr h))

private theorem quad {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) :
    Sum.elim p q ⬝ᵥ (fromBlocks A B Bᵀ C *ᵥ Sum.elim p q) =
      p ⬝ᵥ A *ᵥ p + 2 * (p ⬝ᵥ B *ᵥ q) + q ⬝ᵥ C *ᵥ q := by
  have h : q ⬝ᵥ Bᵀ *ᵥ p = p ⬝ᵥ B *ᵥ q := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  rw [fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim, dotProduct_add, h]
  ring

private theorem eig {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ)
    (h : fromBlocks A B Bᵀ C *ᵥ Sum.elim p q = μ • Sum.elim p q) :
    p ⬝ᵥ A *ᵥ p + p ⬝ᵥ B *ᵥ q = μ * (p ⬝ᵥ p) ∧
      q ⬝ᵥ C *ᵥ q + p ⬝ᵥ B *ᵥ q = μ * (q ⬝ᵥ q) := by
  rw [fromBlocks_mulVec] at h
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at h
  have h1 : A *ᵥ p + B *ᵥ q = μ • p := funext fun i => by simpa using congrFun h (Sum.inl i)
  have h2 : Bᵀ *ᵥ p + C *ᵥ q = μ • q := funext fun i => by simpa using congrFun h (Sum.inr i)
  have hT : q ⬝ᵥ Bᵀ *ᵥ p = p ⬝ᵥ B *ᵥ q := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  constructor
  · rw [← dotProduct_add, h1, dotProduct_smul, smul_eq_mul]
  · rw [← hT, add_comm, ← dotProduct_add, h2, dotProduct_smul, smul_eq_mul]

private theorem disc {a b c : ℝ} (h : ∀ s t : ℝ, 0 ≤ a * s ^ 2 + 2 * b * s * t + c * t ^ 2)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : b ^ 2 ≤ a * c := by
  have h1 := h b (-a)
  have h2 := h c (-b)
  have h3 := h 1 (-b)
  rcases ha.lt_or_eq with ha | ha
  · nlinarith
  rcases hc.lt_or_eq with hc | hc
  · nlinarith
  subst ha hc
  nlinarith

private theorem arith {a c P Q D s : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hPQ : 0 < P + Q) (h1 : a * P ≤ D) (h2 : c * Q ≤ D) (h3 : D ^ 2 ≤ s * (P * Q))
    (hs : 0 ≤ s) : a * c ≤ s := by
  rcases hP.lt_or_eq with hP | hP
  · rcases hQ.lt_or_eq with hQ | hQ
    · have h4 : a * P * (c * Q) ≤ D * D :=
        mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
      have h5 : a * c * (P * Q) ≤ s * (P * Q) := by nlinarith
      exact le_of_mul_le_mul_right h5 (mul_pos hP hQ)
    · subst hQ
      have hD : D = 0 := by nlinarith
      have : a ≤ 0 := by nlinarith
      nlinarith
  · subst hP
    have hD : D = 0 := by nlinarith
    have : c ≤ 0 := by nlinarith
    nlinarith

private theorem bil {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) {σ : ℝ}
    (hσ : σ ∈ upperBounds (singularValueRange B)) (p : Fin m → ℝ) (q : Fin n → ℝ) :
    (p ⬝ᵥ B *ᵥ q) ^ 2 ≤ σ ^ 2 * ((p ⬝ᵥ p) * (q ⬝ᵥ q)) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hP := sp hp
  have hQ := sp hq
  have nrm : ∀ {k : ℕ} (w : Fin k → ℝ), 0 < w ⬝ᵥ w →
      ((Real.sqrt (w ⬝ᵥ w))⁻¹ • w) ⬝ᵥ ((Real.sqrt (w ⬝ᵥ w))⁻¹ • w) = 1 := by
    intro k w hw
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hw.le, inv_mul_cancel₀ hw.ne']
  have := hσ ⟨_, _, nrm p hP, nrm q hQ, rfl⟩
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, abs_mul,
    abs_mul, abs_inv, abs_inv, abs_of_pos (Real.sqrt_pos.2 hP),
    abs_of_pos (Real.sqrt_pos.2 hQ)] at this
  have hsP := Real.sqrt_pos.2 hP
  have hsQ := Real.sqrt_pos.2 hQ
  have h1 : |p ⬝ᵥ B *ᵥ q| ≤ σ * (Real.sqrt (p ⬝ᵥ p) * Real.sqrt (q ⬝ᵥ q)) := by
    calc |p ⬝ᵥ B *ᵥ q| = Real.sqrt (p ⬝ᵥ p) * Real.sqrt (q ⬝ᵥ q) *
          ((Real.sqrt (q ⬝ᵥ q))⁻¹ * ((Real.sqrt (p ⬝ᵥ p))⁻¹ * |p ⬝ᵥ B *ᵥ q|)) := by
          field_simp
      _ ≤ Real.sqrt (p ⬝ᵥ p) * Real.sqrt (q ⬝ᵥ q) * σ :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hP.le, Real.sq_sqrt hQ.le] at h2
  exact h2

theorem OMA.solution : type_of% @OMA.S_mo_292604.main := by
  intro m n hm hn A B C hA hC _ a_min a_max c_min c_max x_min x_max σ ha_min ha_max hc_min
    hc_max hx_min hx_max hσ
  have hX : (fromBlocks A B Bᵀ C).IsSymm := hA.fromBlocks rfl hC
  have XQL : ∀ p q, x_min * (p ⬝ᵥ p + q ⬝ᵥ q) ≤
      p ⬝ᵥ A *ᵥ p + 2 * (p ⬝ᵥ B *ᵥ q) + q ⬝ᵥ C *ᵥ q := fun p q => by
    have := ray _ hX x_min hx_min.2 (Sum.elim p q)
    rwa [quad, sumElim_dotProduct_sumElim] at this
  have XQU : ∀ p q, p ⬝ᵥ A *ᵥ p + 2 * (p ⬝ᵥ B *ᵥ q) + q ⬝ᵥ C *ᵥ q ≤
      x_max * (p ⬝ᵥ p + q ⬝ᵥ q) := fun p q => by
    have := rayU _ hX x_max hx_max.2 (Sum.elim p q)
    rwa [quad, sumElim_dotProduct_sumElim] at this
  have AL := ray A hA a_min ha_min.2
  have AU := rayU A hA a_max ha_max.2
  have CL := ray C hC c_min hc_min.2
  have CU := rayU C hC c_max hc_max.2
  obtain ⟨u0, v0, hu0, hv0, hσeq⟩ := hσ.1
  have σ0 : 0 ≤ σ := hσeq ▸ abs_nonneg _
  have BIL := bil B hσ.2
  -- eigenvalue comparisons
  have a1 : x_min ≤ a_min := by
    obtain ⟨u, hu, e⟩ := ha_min.1
    have := XQL u 0
    simp only [e, dotProduct_smul, smul_eq_mul, mulVec_zero, dotProduct_zero, zero_dotProduct,
      mul_zero, add_zero] at this
    nlinarith [sp hu]
  have a2 : a_max ≤ x_max := by
    obtain ⟨u, hu, e⟩ := ha_max.1
    have := XQU u 0
    simp only [e, dotProduct_smul, smul_eq_mul, mulVec_zero, dotProduct_zero, zero_dotProduct,
      mul_zero, add_zero] at this
    nlinarith [sp hu]
  have c1 : x_min ≤ c_min := by
    obtain ⟨u, hu, e⟩ := hc_min.1
    have := XQL 0 u
    simp only [e, dotProduct_smul, smul_eq_mul, zero_mulVec, dotProduct_zero, zero_dotProduct,
      mulVec_zero, mul_zero, zero_add] at this
    nlinarith [sp hu]
  have c2 : c_max ≤ x_max := by
    obtain ⟨u, hu, e⟩ := hc_max.1
    have := XQU 0 u
    simp only [e, dotProduct_smul, smul_eq_mul, zero_mulVec, dotProduct_zero, zero_dotProduct,
      mulVec_zero, mul_zero, zero_add] at this
    nlinarith [sp hu]
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ σ ^ 2 → Real.sqrt x ≤ σ := fun x _ hx => by
    rw [← Real.sqrt_sq σ0]; exact Real.sqrt_le_sqrt hx
  -- the eigenvector of x_min / x_max
  have split : ∀ μ ∈ eigenvalueSet (fromBlocks A B Bᵀ C), ∃ p q,
      0 < p ⬝ᵥ p + q ⬝ᵥ q ∧ p ⬝ᵥ A *ᵥ p + p ⬝ᵥ B *ᵥ q = μ * (p ⬝ᵥ p) ∧
      q ⬝ᵥ C *ᵥ q + p ⬝ᵥ B *ᵥ q = μ * (q ⬝ᵥ q) := by
    rintro μ ⟨z, hz, ez⟩
    rw [← Sum.elim_comp_inl_inr z] at hz ez
    refine ⟨_, _, ?_, eig A B C μ _ _ ez⟩
    have := sp hz
    rwa [sumElim_dotProduct_sumElim] at this
  -- quadratic in s t for the unit vectors
  have SQ : ∀ s t : ℝ, (s • u0) ⬝ᵥ A *ᵥ (s • u0) + 2 * ((s • u0) ⬝ᵥ B *ᵥ (t • v0)) +
      (t • v0) ⬝ᵥ C *ᵥ (t • v0) = s ^ 2 * (u0 ⬝ᵥ A *ᵥ u0) + 2 * (u0 ⬝ᵥ B *ᵥ v0) * s * t +
      t ^ 2 * (v0 ⬝ᵥ C *ᵥ v0) ∧ (s • u0) ⬝ᵥ (s • u0) + (t • v0) ⬝ᵥ (t • v0) = s ^ 2 + t ^ 2 := by
    intro s t
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hu0, hv0]
    constructor <;> ring
  have hσ2 : σ ^ 2 = (u0 ⬝ᵥ B *ᵥ v0) ^ 2 := by rw [hσeq, sq_abs]
  refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩
  · obtain ⟨p, q, hpq, e1, e2⟩ := split x_min hx_min.1
    apply key _ (mul_nonneg (by linarith) (by linarith))
    refine arith (by linarith) (by linarith) (sn p) (sn q) hpq (D := -(p ⬝ᵥ B *ᵥ q))
      (by nlinarith [AL p]) (by nlinarith [CL q]) (by rw [neg_sq]; exact BIL p q)
      (sq_nonneg σ)
  · obtain ⟨p, q, hpq, e1, e2⟩ := split x_max hx_max.1
    apply key _ (mul_nonneg (by linarith) (by linarith))
    refine arith (by linarith) (by linarith) (sn p) (sn q) hpq (D := p ⬝ᵥ B *ᵥ q)
      (by nlinarith [AU p]) (by nlinarith [CU q]) (BIL p q) (sq_nonneg σ)
  · have hα := XQL u0 0
    have hγ := XQL 0 v0
    simp only [mulVec_zero, dotProduct_zero, zero_mulVec, zero_dotProduct, mul_zero, add_zero,
      zero_add, hu0, hv0] at hα hγ
    have d := disc (a := u0 ⬝ᵥ A *ᵥ u0 - x_min) (b := u0 ⬝ᵥ B *ᵥ v0) (c := v0 ⬝ᵥ C *ᵥ v0 - x_min)
      (fun s t => by have := XQL (s • u0) (t • v0); rw [(SQ s t).1, (SQ s t).2] at this; linarith)
      (by linarith) (by linarith)
    have h1 := AU u0
    have h2 := CU v0
    rw [hu0] at h1
    rw [hv0] at h2
    rw [← Real.sqrt_sq σ0]
    apply Real.sqrt_le_sqrt
    rw [hσ2]
    refine d.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
  · have hα := XQU u0 0
    have hγ := XQU 0 v0
    simp only [mulVec_zero, dotProduct_zero, zero_mulVec, zero_dotProduct, mul_zero, add_zero,
      zero_add, hu0, hv0] at hα hγ
    have d := disc (a := x_max - u0 ⬝ᵥ A *ᵥ u0) (b := -(u0 ⬝ᵥ B *ᵥ v0))
      (c := x_max - v0 ⬝ᵥ C *ᵥ v0)
      (fun s t => by have := XQU (s • u0) (t • v0); rw [(SQ s t).1, (SQ s t).2] at this; linarith)
      (by linarith) (by linarith)
    have h1 := AL u0
    have h2 := CL v0
    rw [hu0] at h1
    rw [hv0] at h2
    rw [← Real.sqrt_sq σ0]
    apply Real.sqrt_le_sqrt
    rw [hσ2, ← neg_sq]
    refine d.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
