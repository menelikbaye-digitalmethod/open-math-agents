import OMAStatements.S_mo_245408

namespace OMA.P_mo_245408

open OMA.S_mo_245408 Matrix

/-! Part 1: a multiplicative function which is `det ^ e` on diagonal matrices is `det ^ e`. -/

section Abstract

variable {K : Type} [Field K] {m : Type} [Fintype m] [DecidableEq m]

theorem conj_tv (i j : m) (hij : i ≠ j) (a c : K) (ha : a ≠ 0) :
    diagonal (fun k => if k = i then a else (1 : K)) * transvection i j c *
      diagonal (fun k => if k = i then a⁻¹ else (1 : K)) = transvection i j (a * c) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hkl : k = l
  · subst hkl
    have h1 : ¬ (i = k ∧ j = k) := fun h => hij (h.1.trans h.2.symm)
    by_cases hk : k = i
    · subst hk
      simp [hij.symm, ha]
    · simp [hk, h1]
  · by_cases h : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := h
      simp [hkl, hij.symm]
    · simp [hkl, h]

theorem hom_transvection (D : Matrix m m K →* K) (e : ℕ)
    (hD : ∀ d : m → K, D (diagonal d) = (∏ i, d i) ^ e) (i j : m) (hij : i ≠ j) (c : K) :
    D (transvection i j c) = 1 := by
  have hmul : ∀ c c' : K, D (transvection i j c) * D (transvection i j c') =
      D (transvection i j (c + c')) := by
    intro c c'
    rw [← map_mul, transvection_mul_transvection_same i j hij]
  have hne : ∀ c : K, D (transvection i j c) ≠ 0 := by
    intro c h
    have h1 := hmul c (-c)
    rw [h, zero_mul, add_neg_cancel, transvection_zero, map_one] at h1
    exact zero_ne_one h1
  have hconj : ∀ a c : K, a ≠ 0 → D (transvection i j (a * c)) = D (transvection i j c) := by
    intro a c ha
    have h1 := congrArg D (conj_tv i j hij a c ha)
    rw [map_mul, map_mul, hD, hD] at h1
    have h2 : (∏ k : m, (if k = i then a else (1 : K))) = a := by simp
    have h3 : (∏ k : m, (if k = i then a⁻¹ else (1 : K))) = a⁻¹ := by simp
    rw [h2, h3] at h1
    rw [← h1]
    have h4 : a ^ e * (a⁻¹) ^ e = 1 := by rw [← mul_pow, mul_inv_cancel₀ ha, one_pow]
    calc a ^ e * D (transvection i j c) * a⁻¹ ^ e
        = D (transvection i j c) * (a ^ e * a⁻¹ ^ e) := by ring
      _ = D (transvection i j c) := by rw [h4, mul_one]
  have hconst : ∀ c : K, c ≠ 0 → D (transvection i j c) = D (transvection i j 1) := by
    intro c hc
    simpa using hconj c 1 hc
  have hx : D (transvection i j 1) = 1 := by
    by_cases h2 : (1 + 1 : K) = 0
    · have h1 := hmul 1 1
      rw [h2, transvection_zero, map_one] at h1
      have h3 : (D (transvection i j 1) - 1) ^ 2 = 0 := by
        linear_combination h1 + (1 - D (transvection i j 1)) * h2
      have h5 := (pow_eq_zero_iff (two_ne_zero)).1 h3
      exact sub_eq_zero.1 h5
    · have h1 := hmul 1 1
      rw [hconst (1 + 1) h2] at h1
      exact mul_left_cancel₀ (hne 1) (h1.trans (mul_one _).symm)
  by_cases hc : c = 0
  · subst hc
    simp
  · rw [hconst c hc, hx]

theorem hom_eq_det_pow (D : Matrix m m K →* K) (e : ℕ)
    (hD : ∀ d : m → K, D (diagonal d) = (∏ i, d i) ^ e) (U : Matrix m m K) :
    D U = U.det ^ e := by
  have hL : ∀ L : List (Matrix.TransvectionStruct m K),
      D (L.map Matrix.TransvectionStruct.toMatrix).prod = 1 := by
    intro L
    induction L with
    | nil => simp
    | cons t L ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, mul_one]
      exact hom_transvection D e hD t.i t.j t.hij t.c
  obtain ⟨L, L', d, rfl⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec U
  rw [map_mul, map_mul, hL, hL, hD, one_mul, mul_one, Matrix.det_mul, Matrix.det_mul,
    Matrix.TransvectionStruct.det_toMatrix_prod, Matrix.TransvectionStruct.det_toMatrix_prod,
    Matrix.det_diagonal, one_mul, mul_one]

end Abstract

/-! Part 2: the top form of the dual space is multiplied by the determinant. -/

theorem iota_comp {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {N : ℕ}
    (b : Module.Basis (Fin N) K W) (ψ : W →ₗ[K] W) :
    ExteriorAlgebra.ιMulti K N (ψ ∘ b) = LinearMap.det ψ • ExteriorAlgebra.ιMulti K N b := by
  have hfb : ExteriorAlgebra.ιMulti K N b =
      (LinearMap.toSpanSingleton K (ExteriorAlgebra K W) (ExteriorAlgebra.ιMulti K N b)
        ).compAlternatingMap b.det b := by
    simp [LinearMap.compAlternatingMap_apply, Module.Basis.det_self]
  have key : ExteriorAlgebra.ιMulti K N =
      (LinearMap.toSpanSingleton K (ExteriorAlgebra K W) (ExteriorAlgebra.ιMulti K N b)
        ).compAlternatingMap b.det := by
    refine Module.Basis.ext_alternating b fun i hi => ?_
    let σ : Equiv.Perm (Fin N) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    have hσ : (fun j => b (i j)) = b ∘ σ := rfl
    rw [hσ, AlternatingMap.map_perm, AlternatingMap.map_perm]
    exact congrArg (fun x => Equiv.Perm.sign σ • x) hfb
  have h1 := congrArg (fun F => F (ψ ∘ b)) key
  simp only [LinearMap.compAlternatingMap_apply] at h1
  rw [h1, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  rfl

/-- Pulling back the wedge product of a dual basis along an endomorphism `φ` multiplies it by
`det φ`. -/
theorem wedge_pullback {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι K V)
    (τ : Fin (Fintype.card ι) ≃ ι) (φ : V →ₗ[K] V)
    (f g : Fin (Fintype.card ι) → Module.Dual K V)
    (hg : ∀ k, g k = e.coord (τ k)) (hf : ∀ k, f k = (g k).comp φ) :
    wedgeProd K f = LinearMap.det φ • wedgeProd K g := by
  have : Module.Finite K V := Module.Finite.of_basis e
  let b : Module.Basis (Fin (Fintype.card ι)) K (Module.Dual K V) := e.dualBasis.reindex τ.symm
  have hb : ∀ k, b k = g k := by
    intro k
    rw [hg k]
    simp [b]
  have hfb : ∀ k, f k = φ.dualMap (b k) := by
    intro k
    rw [hf k, hb k]
    exact LinearMap.ext fun A => rfl
  have w1 : wedgeProd K f = ExteriorAlgebra.ιMulti K _ (φ.dualMap ∘ b) := by
    rw [ExteriorAlgebra.ιMulti_apply]
    simp only [wedgeProd, hfb, Function.comp]
  have w2 : wedgeProd K g = ExteriorAlgebra.ιMulti K _ b := by
    rw [ExteriorAlgebra.ιMulti_apply]
    simp only [wedgeProd, hb]
  rw [w1, w2, iota_comp b, LinearMap.det_dualMap]

section FullPart

variable (K : Type) [Field K] (n : ℕ)

/-- `A ↦ U A` as a linear endomorphism of the space of all matrices. -/
def phiL (U : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun A := U * A
  map_add' A B := Matrix.mul_add U A B
  map_smul' c A := by simp

theorem phiL_mul (U W : Matrix (Fin n) (Fin n) K) :
    phiL K n (U * W) = phiL K n U ∘ₗ phiL K n W := by
  apply LinearMap.ext
  intro A
  simp [phiL, Matrix.mul_assoc]

theorem phiL_one : phiL K n 1 = LinearMap.id := by
  apply LinearMap.ext
  intro A
  simp [phiL]

/-- The determinant of `A ↦ U A` as a monoid homomorphism in `U`. -/
noncomputable def DhomL : Matrix (Fin n) (Fin n) K →* K where
  toFun U := LinearMap.det (phiL K n U)
  map_one' := by rw [phiL_one]; exact LinearMap.det_id
  map_mul' U W := by rw [phiL_mul]; exact LinearMap.det_comp _ _

/-- Coordinates of a matrix: its entries. -/
def coordEquivFull : Matrix (Fin n) (Fin n) K ≃ₗ[K] (Fin n × Fin n → K) where
  toFun A p := A p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := Matrix.of fun i j => f (i, j)
  left_inv A := by
    ext i j
    rfl
  right_inv f := by
    funext p
    rfl

theorem exists_basis_full :
    ∃ e : Module.Basis (Fin n × Fin n) K (Matrix (Fin n) (Fin n) K),
      ∀ A p, e.repr A p = A p.1 p.2 :=
  ⟨Module.Basis.ofEquivFun (coordEquivFull K n), fun A p => by
    rw [Module.Basis.ofEquivFun_repr_apply]
    rfl⟩

theorem coord_eq_full (e : Module.Basis (Fin n × Fin n) K (Matrix (Fin n) (Fin n) K))
    (he : ∀ A p, e.repr A p = A p.1 p.2) (p : Fin n × Fin n) :
    e.coord p = fullEntryForm K n p.1 p.2 := by
  apply LinearMap.ext
  intro A
  rw [Module.Basis.coord_apply, he]
  rfl

theorem det_phiL_diagonal (d : Fin n → K) :
    LinearMap.det (phiL K n (diagonal d)) = (∏ i, d i) ^ n := by
  obtain ⟨e, he⟩ := exists_basis_full K n
  rw [← LinearMap.det_toMatrix e]
  have hM : LinearMap.toMatrix e e (phiL K n (diagonal d)) =
      diagonal (fun p : Fin n × Fin n => d p.1) := by
    ext p q
    rw [LinearMap.toMatrix_apply, he]
    have hq : (e q) p.1 p.2 = if q = p then 1 else 0 := by
      rw [← he (e q) p, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [phiL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_mul, hq,
      Matrix.diagonal_apply]
    by_cases h : p = q
    · subst h; simp
    · have h' : ¬ q = p := fun h2 => h h2.symm
      simp [h, h']
  rw [hM, Matrix.det_diagonal, Fintype.prod_prod_type]
  simp [Finset.prod_pow]

theorem det_phiL (U : Matrix (Fin n) (Fin n) K) :
    LinearMap.det (phiL K n U) = U.det ^ n :=
  hom_eq_det_pow (DhomL K n) n (fun d => det_phiL_diagonal K n d) U

theorem part1 (U : Matrix (Fin n) (Fin n) K)
    (τ : Fin (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n) :
    wedgeProd K (fun k => leftForm K n U (τ k).1 (τ k).2) =
      U.det ^ n • wedgeProd K (fun k => fullEntryForm K n (τ k).1 (τ k).2) := by
  obtain ⟨e, he⟩ := exists_basis_full K n
  have h := wedge_pullback e τ (phiL K n U)
    (fun k => leftForm K n U (τ k).1 (τ k).2)
    (fun k => fullEntryForm K n (τ k).1 (τ k).2)
    (fun k => (coord_eq_full K n e he (τ k)).symm)
    (fun k => LinearMap.ext fun A => rfl)
  rw [h, det_phiL]

end FullPart

/-! Part 4: symmetric matrices, `A ↦ U A Uᵀ`. -/

section SymPart

variable (K : Type) [Field K] (n : ℕ)

/-- `A ↦ U A Uᵀ` as a linear endomorphism of the symmetric matrices. -/
def phi (U : Matrix (Fin n) (Fin n) K) : SymMat K n →ₗ[K] SymMat K n where
  toFun A := ⟨U * A.1 * U.transpose, by
    have hA : A.1.transpose = A.1 := A.2
    show (U * A.1 * U.transpose).transpose = U * A.1 * U.transpose
    simp [Matrix.transpose_mul, hA, Matrix.mul_assoc]⟩
  map_add' A B := by
    apply Subtype.ext
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by
    apply Subtype.ext
    simp

theorem phi_mul (U W : Matrix (Fin n) (Fin n) K) : phi K n (U * W) = phi K n U ∘ₗ phi K n W := by
  apply LinearMap.ext
  intro A
  apply Subtype.ext
  simp [phi, Matrix.transpose_mul, Matrix.mul_assoc]

theorem phi_one : phi K n 1 = LinearMap.id := by
  apply LinearMap.ext
  intro A
  apply Subtype.ext
  simp [phi]

/-- The determinant of `A ↦ U A Uᵀ` as a monoid homomorphism in `U`. -/
noncomputable def Dhom : Matrix (Fin n) (Fin n) K →* K where
  toFun U := LinearMap.det (phi K n U)
  map_one' := by rw [phi_one]; exact LinearMap.det_id
  map_mul' U W := by rw [phi_mul]; exact LinearMap.det_comp _ _

/-- Coordinates of a symmetric matrix: its independent entries. -/
def coordEquiv : SymMat K n ≃ₗ[K] (Idx n → K) where
  toFun A p := A.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun i j => f ⟨(min i j, max i j), min_le_max⟩, by
    show (Matrix.of fun i j => f ⟨(min i j, max i j), min_le_max⟩).transpose = _
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, min_comm, max_comm]⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    have hA : A.1.transpose = A.1 := A.2
    simp only [Matrix.of_apply]
    rcases le_total i j with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp only [min_eq_right h, max_eq_left h]
      have := congrFun (congrFun hA i) j
      simpa using this
  right_inv f := by
    funext p
    have h1 : (⟨(min p.1.1 p.1.2, max p.1.1 p.1.2), min_le_max⟩ : Idx n) = p := by
      apply Subtype.ext
      simp [min_eq_left p.2, max_eq_right p.2]
    simp [h1]

theorem exists_basis :
    ∃ e : Module.Basis (Idx n) K (SymMat K n), ∀ A p, e.repr A p = A.1 p.1.1 p.1.2 :=
  ⟨Module.Basis.ofEquivFun (coordEquiv K n), fun A p => by
    rw [Module.Basis.ofEquivFun_repr_apply]
    rfl⟩

theorem coord_eq (e : Module.Basis (Idx n) K (SymMat K n))
    (he : ∀ A p, e.repr A p = A.1 p.1.1 p.1.2) (p : Idx n) :
    e.coord p = entryForm K n p.1.1 p.1.2 := by
  apply LinearMap.ext
  intro A
  rw [Module.Basis.coord_apply, he]
  rfl

theorem prod_pairs (d : Fin n → K) :
    ∏ p : Idx n, (d p.1.1 * d p.1.2) = (∏ i, d i) ^ (n + 1) := by
  classical
  have h1 : ∏ p : Idx n, (d p.1.1 * d p.1.2) =
      ∏ p : Fin n × Fin n, (if p.1 ≤ p.2 then d p.1 * d p.2 else 1) := by
    rw [← Finset.prod_filter (fun p : Fin n × Fin n => p.1 ≤ p.2) (fun p => d p.1 * d p.2)]
    exact (Finset.prod_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2)
      (by simp) (fun p => d p.1 * d p.2)).symm
  have h2 : ∀ i j : Fin n, (if i ≤ j then d i * d j else 1) =
      (if i ≤ j then d i else 1) * (if i ≤ j then d j else 1) := by
    intro i j
    split_ifs <;> simp
  have h3 : ∀ i : Fin n, ∏ j : Fin n, (if i ≤ j then d i else 1) = d i ^ (n - (i : ℕ)) := by
    intro i
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    have : Finset.univ.filter (fun j : Fin n => i ≤ j) = Finset.Ici i := by
      ext j; simp
    rw [this, Fin.card_Ici]
  have h4 : ∀ j : Fin n, ∏ i : Fin n, (if i ≤ j then d j else 1) = d j ^ ((j : ℕ) + 1) := by
    intro j
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    have : Finset.univ.filter (fun i : Fin n => i ≤ j) = Finset.Iic j := by
      ext i; simp
    rw [this, Fin.card_Iic]
  rw [h1, Fintype.prod_prod_type]
  simp only [h2, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun i j : Fin n => if i ≤ j then d j else 1)]
  simp only [h3, h4, ← Finset.prod_mul_distrib, ← pow_add, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  have := i.2
  omega

theorem det_phi_diagonal (d : Fin n → K) :
    LinearMap.det (phi K n (diagonal d)) = (∏ i, d i) ^ (n + 1) := by
  obtain ⟨e, he⟩ := exists_basis K n
  rw [← LinearMap.det_toMatrix e]
  have hM : LinearMap.toMatrix e e (phi K n (diagonal d)) =
      diagonal (fun p : Idx n => d p.1.1 * d p.1.2) := by
    ext p q
    rw [LinearMap.toMatrix_apply, he]
    have hq : (e q).1 p.1.1 p.1.2 = if q = p then 1 else 0 := by
      rw [← he, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [phi, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_transpose,
      Matrix.mul_diagonal, Matrix.diagonal_mul, hq, Matrix.diagonal_apply]
    by_cases h : p = q
    · subst h; simp
    · have h' : ¬ q = p := fun h2 => h h2.symm
      simp [h, h']
  rw [hM, Matrix.det_diagonal]
  exact prod_pairs K n d

theorem det_phi (U : Matrix (Fin n) (Fin n) K) :
    LinearMap.det (phi K n U) = U.det ^ (n + 1) :=
  hom_eq_det_pow (Dhom K n) (n + 1) (fun d => det_phi_diagonal K n d) U

theorem part2 (U : Matrix (Fin n) (Fin n) K) (σ : Fin (Fintype.card (Idx n)) ≃ Idx n) :
    wedgeProd K (fun k => sandwichForm K n U (σ k).1.1 (σ k).1.2) =
      U.det ^ (n + 1) • wedgeProd K (fun k => entryForm K n (σ k).1.1 (σ k).1.2) := by
  obtain ⟨e, he⟩ := exists_basis K n
  have h := wedge_pullback e σ (phi K n U)
    (fun k => sandwichForm K n U (σ k).1.1 (σ k).1.2)
    (fun k => entryForm K n (σ k).1.1 (σ k).1.2)
    (fun k => (coord_eq K n e he (σ k)).symm)
    (fun k => LinearMap.ext fun A => rfl)
  rw [h, det_phi]

end SymPart

end OMA.P_mo_245408

theorem OMA.solution : type_of% @OMA.S_mo_245408.main := by
  intro K _ n U
  exact ⟨fun τ => OMA.P_mo_245408.part1 K n U τ, fun σ => OMA.P_mo_245408.part2 K n U σ⟩
