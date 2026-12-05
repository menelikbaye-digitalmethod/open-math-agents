import OMAStatements.S_mo_356810

/-!
Proof for mo-356810. Near a point x0 pick a constant matrix E with rank G(x0) columns such that
C = G E has full column rank at x0. Where det (Cᵀ C) is nonzero, constant rank gives the full rank
factorization G = C R with R = (Cᵀ C)⁻¹ Cᵀ G, and Rᵀ (R Rᵀ)⁻¹ (Cᵀ C)⁻¹ Cᵀ solves the four Penrose
equations. Its entries are rational in the entries of G with nonvanishing denominators.
-/

open Matrix

/-- Uniqueness of a solution of the four Penrose equations. -/
theorem OMA.mo356810_unique {n : ℕ} (A X Y : Matrix (Fin n) (Fin n) ℝ)
    (hX : A * X * A = A ∧ X * A * X = X ∧ (A * X)ᵀ = A * X ∧ (X * A)ᵀ = X * A)
    (hY : A * Y * A = A ∧ Y * A * Y = Y ∧ (A * Y)ᵀ = A * Y ∧ (Y * A)ᵀ = Y * A) : X = Y := by
  obtain ⟨x1, x2, x3, x4⟩ := hX
  obtain ⟨y1, y2, y3, y4⟩ := hY
  have hAX : A * X = A * Y := by
    calc A * X = (A * X)ᵀ := x3.symm
      _ = (A * Y * (A * X))ᵀ := by rw [← Matrix.mul_assoc, y1]
      _ = (A * X)ᵀ * (A * Y)ᵀ := Matrix.transpose_mul _ _
      _ = A * X * (A * Y) := by rw [x3, y3]
      _ = A * Y := by rw [← Matrix.mul_assoc, x1]
  have hXA : X * A = Y * A := by
    calc X * A = (X * A)ᵀ := x4.symm
      _ = (X * A * (Y * A))ᵀ := by rw [Matrix.mul_assoc X A, ← Matrix.mul_assoc A, y1]
      _ = (Y * A)ᵀ * (X * A)ᵀ := Matrix.transpose_mul _ _
      _ = Y * A * (X * A) := by rw [x4, y4]
      _ = Y * A := by rw [Matrix.mul_assoc Y A, ← Matrix.mul_assoc A, x1]
  calc X = X * A * X := x2.symm
    _ = X * (A * Y) := by rw [Matrix.mul_assoc, hAX]
    _ = Y * A * Y := by rw [← Matrix.mul_assoc, hXA]
    _ = Y := y2

theorem OMA.mo356810_pinv_eq {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℝ)
    (hX : A * X * A = A ∧ X * A * X = X ∧ (A * X)ᵀ = A * X ∧ (X * A)ᵀ = X * A) :
    OMA.S_mo_356810.pinv A = X :=
  OMA.mo356810_unique A _ X
    (Classical.epsilon_spec (p := fun X : Matrix (Fin n) (Fin n) ℝ =>
      A * X * A = A ∧ X * A * X = X ∧ (A * X)ᵀ = A * X ∧ (X * A)ᵀ = X * A) ⟨X, hX⟩) hX

/-- The Penrose equations for a full rank factorization `C * R`. -/
theorem OMA.mo356810_factor {n r : ℕ} (C : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
    (Si Ti : Matrix (Fin r) (Fin r) ℝ) (hS1 : Si * (Cᵀ * C) = 1) (hT1 : R * Rᵀ * Ti = 1)
    (hSt : Siᵀ = Si) (hTt : Tiᵀ = Ti) :
    C * R * (Rᵀ * Ti * Si * Cᵀ) * (C * R) = C * R ∧
    Rᵀ * Ti * Si * Cᵀ * (C * R) * (Rᵀ * Ti * Si * Cᵀ) = Rᵀ * Ti * Si * Cᵀ ∧
    (C * R * (Rᵀ * Ti * Si * Cᵀ))ᵀ = C * R * (Rᵀ * Ti * Si * Cᵀ) ∧
    (Rᵀ * Ti * Si * Cᵀ * (C * R))ᵀ = Rᵀ * Ti * Si * Cᵀ * (C * R) := by
  have hS : ∀ {p : ℕ} (Z : Matrix (Fin r) (Fin p) ℝ), Si * (Cᵀ * (C * Z)) = Z := by
    intro p Z
    rw [← Matrix.mul_assoc Cᵀ, ← Matrix.mul_assoc, hS1, Matrix.one_mul]
  have hT : ∀ {p : ℕ} (Z : Matrix (Fin r) (Fin p) ℝ), R * (Rᵀ * (Ti * Z)) = Z := by
    intro p Z
    rw [← Matrix.mul_assoc Rᵀ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT1, Matrix.one_mul]
  have e1 : C * R * (Rᵀ * Ti * Si * Cᵀ) = C * (Si * Cᵀ) := by
    simp only [Matrix.mul_assoc]
    rw [hT]
  have e2 : Rᵀ * Ti * Si * Cᵀ * (C * R) = Rᵀ * (Ti * R) := by
    simp only [Matrix.mul_assoc]
    rw [hS]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]
    simp only [Matrix.mul_assoc]
    rw [hS]
  · rw [e2]
    simp only [Matrix.mul_assoc]
    rw [hT]
  · rw [e1]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hSt, Matrix.mul_assoc]
  · rw [e2]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hTt, Matrix.mul_assoc]

theorem OMA.mo356810_det_ne_zero {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (h : M.rank = r) :
    M.det ≠ 0 := by
  have htop : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact h
  have hsurj : Function.Surjective M.mulVec := by
    intro v
    have hv : v ∈ LinearMap.range M.mulVecLin := htop ▸ Submodule.mem_top
    obtain ⟨w, hw⟩ := hv
    exact ⟨w, hw⟩
  exact ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_surjective_iff_isUnit.mp hsurj)).ne_zero

/-- Where `C = G * E` has `rank G` independent columns, `G` factors through `C`, and the other
factor has full row rank. -/
theorem OMA.mo356810_core {n r : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (E C : Matrix (Fin n) (Fin r) ℝ)
    (hC : C = G * E) (hr : G.rank = r) (hdet : (Cᵀ * C).det ≠ 0) :
    C * ((Cᵀ * C)⁻¹ * Cᵀ * G) = G ∧
    (((Cᵀ * C)⁻¹ * Cᵀ * G) * ((Cᵀ * C)⁻¹ * Cᵀ * G)ᵀ).det ≠ 0 := by
  have hU : IsUnit (Cᵀ * C).det := IsUnit.mk0 _ hdet
  have hCrank : C.rank = r := by
    have h1 := Matrix.rank_of_isUnit (Cᵀ * C) ((Matrix.isUnit_iff_isUnit_det _).mpr hU)
    rw [Matrix.rank_transpose_mul_self, Fintype.card_fin] at h1
    exact h1
  have hle : LinearMap.range C.mulVecLin ≤ LinearMap.range G.mulVecLin := by
    rw [hC, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have heq : LinearMap.range C.mulVecLin = LinearMap.range G.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle (hCrank.trans hr.symm)
  have hPC : C * ((Cᵀ * C)⁻¹ * Cᵀ) * C = C := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one]
  have hCR : C * ((Cᵀ * C)⁻¹ * Cᵀ * G) = G := by
    apply Matrix.mulVec_injective
    funext v
    have hv : G.mulVecLin v ∈ LinearMap.range C.mulVecLin := heq ▸ LinearMap.mem_range_self _ v
    obtain ⟨w, hw⟩ := hv
    have hw' : G *ᵥ v = C *ᵥ w := hw.symm
    rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hw', Matrix.mulVec_mulVec, hPC]
  refine ⟨hCR, ?_⟩
  apply OMA.mo356810_det_ne_zero
  rw [Matrix.rank_self_mul_transpose]
  apply le_antisymm
  · exact (Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin r)
  · calc r = G.rank := hr.symm
      _ = (C * ((Cᵀ * C)⁻¹ * Cᵀ * G)).rank := by rw [hCR]
      _ ≤ _ := Matrix.rank_mul_le_right _ _

/-- A constant matrix `E` with `rank A` columns such that `A * E` has independent columns. -/
theorem OMA.mo356810_exists_E {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ E : Matrix (Fin n) (Fin A.rank) ℝ, ((A * E)ᵀ * (A * E)).det ≠ 0 := by
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range A.mulVecLin) (rfl : _ = A.rank)
  have hb : ∀ a, ∃ v : Fin n → ℝ, A *ᵥ v = (b a : Fin n → ℝ) := fun a => (b a).2
  choose v hv using hb
  refine ⟨Matrix.of fun j a => v a j, ?_⟩
  apply OMA.mo356810_det_ne_zero
  rw [Matrix.rank_transpose_mul_self]
  apply le_antisymm
  · exact (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _)
  · have hle : LinearMap.range A.mulVecLin ≤
        LinearMap.range (A * Matrix.of fun j a => v a j).mulVecLin := by
      intro y hy
      have hy' := b.sum_repr ⟨y, hy⟩
      have hy2 : y = ∑ a, b.repr ⟨y, hy⟩ a • (b a : Fin n → ℝ) := by
        have h3 := congrArg Subtype.val hy'
        rw [Submodule.coe_sum] at h3
        exact h3.symm
      rw [hy2]
      refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
      refine ⟨Pi.single a 1, ?_⟩
      rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, ← hv a]
      rfl
    exact Submodule.finrank_mono hle

theorem OMA.mo356810_cd_det {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : WithTop ℕ∞}
    {m : Type*} [Fintype m] [DecidableEq m] {s : Set F} {A : F → Matrix m m ℝ}
    (hA : ∀ i j, ContDiffOn ℝ k (fun x => A x i j) s) :
    ContDiffOn ℝ k (fun x => (A x).det) s := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hA _ _)

theorem OMA.mo356810_cd_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : WithTop ℕ∞}
    {l m o : Type*} [Fintype m] {s : Set F} {A : F → Matrix l m ℝ} {B : F → Matrix m o ℝ}
    (hA : ∀ i j, ContDiffOn ℝ k (fun x => A x i j) s)
    (hB : ∀ i j, ContDiffOn ℝ k (fun x => B x i j) s) :
    ∀ i j, ContDiffOn ℝ k (fun x => (A x * B x) i j) s := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun t _ => (hA i t).mul (hB t j)

theorem OMA.mo356810_cd_inv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : WithTop ℕ∞}
    {m : Type*} [Fintype m] [DecidableEq m] {s : Set F} {A : F → Matrix m m ℝ}
    (hA : ∀ i j, ContDiffOn ℝ k (fun x => A x i j) s) (hdet : ∀ x ∈ s, (A x).det ≠ 0) :
    ∀ i j, ContDiffOn ℝ k (fun x => (A x)⁻¹ i j) s := by
  intro i j
  have h1 : ContDiffOn ℝ k (fun x => ((A x).det)⁻¹ * (A x).adjugate i j) s := by
    refine ((OMA.mo356810_cd_det hA).inv hdet).mul ?_
    simp only [Matrix.adjugate_apply]
    refine OMA.mo356810_cd_det fun a b => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiffOn_const
    · exact hA a b
  refine h1.congr fun x hx => ?_
  simp [Matrix.inv_def, Ring.inverse_eq_inv']

theorem OMA.solution : type_of% @OMA.S_mo_356810.main := by
  intro k n Ω hΩ _ G hG hrank i j
  apply contDiffOn_of_locally_contDiffOn
  intro x0 hx0
  obtain ⟨E, hE⟩ := OMA.mo356810_exists_E (G x0)
  have hCΩ : ∀ a b, ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => (G x * E) a b) Ω :=
    OMA.mo356810_cd_mul hG (fun _ _ => contDiffOn_const)
  have hSΩ : ∀ a b, ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => ((G x * E)ᵀ * (G x * E)) a b) Ω :=
    OMA.mo356810_cd_mul (fun a b => hCΩ b a) hCΩ
  have hdΩ : ContinuousOn (fun x => ((G x * E)ᵀ * (G x * E)).det) Ω :=
    (OMA.mo356810_cd_det hSΩ).continuousOn
  refine ⟨Ω ∩ (fun x => ((G x * E)ᵀ * (G x * E)).det) ⁻¹' {0}ᶜ,
    hdΩ.isOpen_inter_preimage hΩ isOpen_compl_singleton, ⟨hx0, hE⟩, ?_⟩
  have hsub : Ω ∩ (Ω ∩ (fun x => ((G x * E)ᵀ * (G x * E)).det) ⁻¹' {0}ᶜ) ⊆ Ω :=
    fun x hx => hx.1
  have hdet : ∀ x ∈ Ω ∩ (Ω ∩ (fun x => ((G x * E)ᵀ * (G x * E)).det) ⁻¹' {0}ᶜ),
      ((G x * E)ᵀ * (G x * E)).det ≠ 0 := fun x hx => hx.2.2
  have hcore := fun x hx => OMA.mo356810_core (G x) E (G x * E) rfl (hrank x (hsub hx) x0 hx0)
    (hdet x hx)
  have hG' := fun a b => (hG a b).mono hsub
  have hC := fun a b => (hCΩ a b).mono hsub
  have hS := fun a b => (hSΩ a b).mono hsub
  have hSi := OMA.mo356810_cd_inv hS hdet
  have hR := OMA.mo356810_cd_mul (OMA.mo356810_cd_mul hSi (fun a b => hC b a)) hG'
  have hT := OMA.mo356810_cd_mul hR (fun a b => hR b a)
  have hTi := OMA.mo356810_cd_inv hT (fun x hx => (hcore x hx).2)
  have hX := OMA.mo356810_cd_mul (OMA.mo356810_cd_mul (OMA.mo356810_cd_mul (fun a b => hR b a) hTi)
    hSi) (fun a b => hC b a)
  refine (hX i j).congr fun x hx => ?_
  obtain ⟨hCR, hTdet⟩ := hcore x hx
  have hU : IsUnit ((G x * E)ᵀ * (G x * E)).det := IsUnit.mk0 _ (hdet x hx)
  have hpen := OMA.mo356810_factor (G x * E) (((G x * E)ᵀ * (G x * E))⁻¹ * (G x * E)ᵀ * G x)
    ((G x * E)ᵀ * (G x * E))⁻¹
    (((((G x * E)ᵀ * (G x * E))⁻¹ * (G x * E)ᵀ * G x) *
      (((G x * E)ᵀ * (G x * E))⁻¹ * (G x * E)ᵀ * G x)ᵀ))⁻¹
    (Matrix.nonsing_inv_mul _ hU) (Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hTdet))
    (by rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose])
    (by rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose])
  rw [hCR] at hpen
  exact congrFun (congrFun (OMA.mo356810_pinv_eq (G x) _ hpen) i) j
