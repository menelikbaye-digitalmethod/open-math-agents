import OMAStatements.S_mo_484956

namespace OMA.P_mo_484956

open Matrix TensorProduct Coalgebra MonoidAlgebra OMA.S_mo_484956

private abbrev K := RatFunc ℂ

private noncomputable def IK : K := algebraMap ℂ K Complex.I

private lemma IK_sq : IK ^ 2 = -1 := by
  unfold IK
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

private lemma IK_ne_zero : IK ≠ 0 := by
  intro h
  have h1 : IK ^ 2 = 0 := by rw [h, zero_pow two_ne_zero]
  rw [IK_sq] at h1
  exact neg_ne_zero.2 one_ne_zero h1

private lemma two_ne_zero_K : (2 : K) ≠ 0 := two_ne_zero

/-- The 3x3 orthogonal group over `K = RatFunc ℂ`. -/
private structure Orth3 where
  mat : Matrix (Fin 3) (Fin 3) K
  transpose_mul_self : matᵀ * mat = 1
  mul_transpose_self : mat * matᵀ = 1

private lemma Orth3.ext {g h : Orth3} (heq : g.mat = h.mat) : g = h := by
  cases g; cases h; simp only at heq; subst heq; rfl

private noncomputable instance : Group Orth3 where
  one := ⟨1, by simp, by simp⟩
  mul g h :=
    ⟨g.mat * h.mat,
      by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g.matᵀ,
        g.transpose_mul_self, Matrix.one_mul, h.transpose_mul_self],
      by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc h.mat,
        h.mul_transpose_self, Matrix.one_mul, g.mul_transpose_self]⟩
  inv g := ⟨g.matᵀ, g.mul_transpose_self, g.transpose_mul_self⟩
  mul_assoc a b c := Orth3.ext (Matrix.mul_assoc _ _ _)
  one_mul a := Orth3.ext (Matrix.one_mul _)
  mul_one a := Orth3.ext (Matrix.mul_one _)
  inv_mul_cancel a := Orth3.ext a.transpose_mul_self

private lemma Orth3.one_mat : (1 : Orth3).mat = 1 := rfl
private lemma Orth3.mul_mat (g h : Orth3) : (g * h).mat = g.mat * h.mat := rfl
private lemma Orth3.inv_mat (g : Orth3) : (g⁻¹).mat = g.matᵀ := rfl

/-- Skew-symmetric nilpotent 3x3 matrix `N_b` with `N_b^3 = 0`. -/
private noncomputable def Nmat (b : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, 0, b; 0, 0, IK * b; -b, -(IK * b), 0]

private lemma Nmat_transpose (b : K) : (Nmat b)ᵀ = -Nmat b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Nmat]

private lemma Nmat_sq (b : K) :
    Nmat b * Nmat b = !![-(b ^ 2), -(IK * b ^ 2), 0; -(IK * b ^ 2), b ^ 2, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Nmat, Matrix.mul_apply, Fin.sum_univ_three]; try ring_nf; try rw [IK_sq]; try ring)

private lemma Nmat_cube (b : K) : Nmat b * Nmat b * Nmat b = 0 := by
  rw [Nmat_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Nmat, Matrix.mul_apply, Fin.sum_univ_three]; try ring_nf; try rw [IK_sq]; try ring)

private lemma Nmat_quad (b : K) : (Nmat b * Nmat b) * (Nmat b * Nmat b) = 0 := by
  calc
    (Nmat b * Nmat b) * (Nmat b * Nmat b) = (Nmat b * Nmat b * Nmat b) * Nmat b := by
      simp [Matrix.mul_assoc]
    _ = 0 := by rw [Nmat_cube, Matrix.zero_mul]

/-- Unipotent orthogonal matrix `g_b = 1 + N_b + (1/2) N_b^2 ∈ Orth3`. -/
private noncomputable def unip (b : K) : Orth3 :=
  { mat := 1 + Nmat b + (2⁻¹ : K) • (Nmat b * Nmat b)
    transpose_mul_self := by
      have hT : (1 + Nmat b + (2⁻¹ : K) • (Nmat b * Nmat b))ᵀ =
          1 - Nmat b + (2⁻¹ : K) • (Nmat b * Nmat b) := by
        rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
          Matrix.transpose_mul, Nmat_transpose]
        simp [sub_eq_add_neg]
      rw [hT]
      have h3 : Nmat b * (Nmat b * Nmat b) = 0 := by
        rw [← Matrix.mul_assoc, Nmat_cube]
      have h4 := Nmat_quad b
      have hhalf : (2⁻¹ : K) + (2⁻¹ : K) - 1 = 0 := by
        have h2 : (2 : K) ≠ 0 := two_ne_zero_K
        field_simp [h2]; ring
      ext i j
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        Nmat_cube, h3, h4, smul_zero, add_zero, sub_zero, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      linear_combination ((Nmat b * Nmat b) i j) * hhalf
    mul_transpose_self := by
      have hT : (1 + Nmat b + (2⁻¹ : K) • (Nmat b * Nmat b))ᵀ =
          1 - Nmat b + (2⁻¹ : K) • (Nmat b * Nmat b) := by
        rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
          Matrix.transpose_mul, Nmat_transpose]
        simp [sub_eq_add_neg]
      rw [hT]
      have h3 : Nmat b * (Nmat b * Nmat b) = 0 := by
        rw [← Matrix.mul_assoc, Nmat_cube]
      have h4 := Nmat_quad b
      have hhalf : (2⁻¹ : K) + (2⁻¹ : K) - 1 = 0 := by
        have h2 : (2 : K) ≠ 0 := two_ne_zero_K
        field_simp [h2]; ring
      ext i j
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        Nmat_cube, h3, h4, smul_zero, add_zero, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      linear_combination ((Nmat b * Nmat b) i j) * hhalf }

private lemma unip_sub_inv_mat (b : K) :
    (unip b).mat - (unip b)⁻¹.mat = (2 : K) • Nmat b := by
  have hT : (unip b)⁻¹.mat = 1 - Nmat b + (2⁻¹ : K) • (Nmat b * Nmat b) := by
    rw [Orth3.inv_mat]
    change (1 + Nmat b + (2⁻¹ : K) • (Nmat b * Nmat b))ᵀ = _
    rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_mul, Nmat_transpose]
    simp [sub_eq_add_neg]
  rw [hT]
  change (1 + Nmat b + (2⁻¹ : K) • (Nmat b * Nmat b)) -
      (1 - Nmat b + (2⁻¹ : K) • (Nmat b * Nmat b)) = (2 : K) • Nmat b
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Diagonal reflection `diag(1, -1, -1) ∈ Orth3`. -/
private noncomputable def diagSign : Orth3 :=
  { mat := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
    transpose_mul_self := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
    mul_transpose_self := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] }

/-- Cyclic coordinate permutation `(x, y, z) ↦ (z, x, y)` in `Orth3`. -/
private noncomputable def cycPerm : Orth3 :=
  { mat := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
    transpose_mul_self := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
    mul_transpose_self := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] }

private abbrev H := MonoidAlgebra ℂ Orth3
private abbrev V := Fin 3 → K

/-- The representation `π : ℂ[Orth3] →ₐ[ℂ] End_ℂ(K^3)` induced by matrix multiplication. -/
private noncomputable def rep : H →ₐ[ℂ] Module.End ℂ V :=
  MonoidAlgebra.lift ℂ (Module.End ℂ V) Orth3
    { toFun := fun g => (Matrix.mulVecLin g.mat).restrictScalars ℂ
      map_one' := by
        ext v i; simp [Orth3.one_mat]
      map_mul' := fun g h => by
        ext v i
        simp [Orth3.mul_mat] }

private lemma rep_single (g : Orth3) (c : ℂ) (v : V) :
    rep (MonoidAlgebra.single g c) v = c • g.mat.mulVec v := by
  have h : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℂ) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h, map_smul]
  simp [rep]

private lemma rep_Nmat (b : K) (v : V) :
    rep ((2⁻¹ : ℂ) • (MonoidAlgebra.single (unip b) 1 - MonoidAlgebra.single (unip b)⁻¹ 1)) v =
      (Nmat b).mulVec v := by
  rw [map_smul, map_sub]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, rep_single, one_smul]
  rw [← Matrix.sub_mulVec, unip_sub_inv_mat]
  have hsmul : ((2 : K) • Nmat b).mulVec v = (2 : K) • ((Nmat b).mulVec v) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hsmul]
  ext i
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, Algebra.smul_def, map_inv₀, map_ofNat]
  have h2 : (2 : K) ≠ 0 := two_ne_zero_K
  field_simp [h2]

private lemma Nmat_mulVec (b : K) (v : V) :
    (Nmat b).mulVec v = ![b * v 2, IK * b * v 2, -b * (v 0 + IK * v 1)] := by
  ext i
  fin_cases i <;>
    (simp [Nmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; try ring)

private lemma Nmat_Nmat_mulVec (c b : K) (v : V) :
    (Nmat c).mulVec ((Nmat b).mulVec v) =
      ![-(c * b * (v 0 + IK * v 1)), -(IK * c * b * (v 0 + IK * v 1)), 0] := by
  rw [Nmat_mulVec, Nmat_mulVec]
  ext i
  fin_cases i <;> simp
  · ring
  · ring
  · right; linear_combination (b * v 2) * IK_sq

private lemma diagSign_mulVec (v : V) :
    diagSign.mat.mulVec v = ![v 0, -v 1, -v 2] := by
  ext i
  fin_cases i <;>
    simp [diagSign, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma cycPerm_mulVec (v : V) :
    cycPerm.mat.mulVec v = ![v 2, v 0, v 1] := by
  ext i
  fin_cases i <;>
    simp [cycPerm, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The representation `rep` of `ℂ[Orth3]` on `K^3` is irreducible. -/
private lemma isIrreducibleRep_rep : IsIrreducibleRep rep := by
  refine ⟨⟨⟨![1, 0, 0], 0, fun h => one_ne_zero (congrFun h 0)⟩⟩, ?_⟩
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  rw [eq_top_iff]
  have hN : ∀ (b : K) (v : V), v ∈ W → (Nmat b).mulVec v ∈ W := fun b v hv => by
    rw [← rep_Nmat]
    exact hW _ v hv
  have hD : ∀ v : V, v ∈ W → diagSign.mat.mulVec v ∈ W := fun v hv => by
    have h := hW (MonoidAlgebra.single diagSign 1) v hv
    simpa [rep_single] using h
  have hP : ∀ v : V, v ∈ W → cycPerm.mat.mulVec v ∈ W := fun v hv => by
    have h := hW (MonoidAlgebra.single cycPerm 1) v hv
    simpa [rep_single] using h
  -- Pick a nonzero vector `v ∈ W`.
  have hne : ∃ v ∈ W, v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hbot
    rw [eq_bot_iff]
    intro v hv
    exact (Submodule.mem_bot ℂ).2 (hall v hv)
  obtain ⟨v, hvW, hv0⟩ := hne
  -- Produce `![a, IK * a, 0] ∈ W` for every `a : K`.
  have hline : ∀ a : K, ![a, IK * a, 0] ∈ W := by
    have hfrom_nz : ∀ w ∈ W, w 0 + IK * w 1 ≠ 0 → ∀ a : K, ![a, IK * a, 0] ∈ W := by
      intro w hwW hnz a
      have h1 := hN (-a / (w 0 + IK * w 1)) _ (hN 1 w hwW)
      rw [Nmat_Nmat_mulVec] at h1
      have heq : ![-((-a / (w 0 + IK * w 1)) * 1 * (w 0 + IK * w 1)),
          -(IK * (-a / (w 0 + IK * w 1)) * 1 * (w 0 + IK * w 1)), 0] = ![a, IK * a, 0] := by
        ext i; fin_cases i
        · simp; field_simp [hnz]
        · simp; field_simp [hnz]
        · simp
      rwa [heq] at h1
    by_cases h1 : v 0 + IK * v 1 ≠ 0
    · exact hfrom_nz v hvW h1
    push Not at h1
    by_cases h2 : v 2 ≠ 0
    · intro a
      have h3 := hN (a / v 2) v hvW
      rw [Nmat_mulVec, h1, mul_zero] at h3
      have heq : ![(a / v 2) * v 2, IK * (a / v 2) * v 2, 0] = ![a, IK * a, 0] := by
        ext i; fin_cases i
        · simp; field_simp [h2]
        · simp; field_simp [h2]
        · simp
      rwa [heq] at h3
    push Not at h2
    -- Now `v 0 + IK * v 1 = 0` and `v 2 = 0`, so `v 1 ≠ 0` and `diagSign v` has `w 0 + IK * w 1 ≠ 0`.
    have hv1 : v 1 ≠ 0 := by
      intro hv10
      apply hv0
      ext i; fin_cases i
      · simp [hv10] at h1; exact h1
      · exact hv10
      · exact h2
    have hDvW : diagSign.mat.mulVec v ∈ W := hD v hvW
    have hDv_nz : (diagSign.mat.mulVec v) 0 + IK * (diagSign.mat.mulVec v) 1 ≠ 0 := by
      rw [diagSign_mulVec]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      have hval : v 0 + IK * -v 1 = -(2 * IK * v 1) := by linear_combination h1
      rw [hval]
      exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero_K IK_ne_zero) hv1)
    exact hfrom_nz _ hDvW hDv_nz
  -- Deduce `![a, 0, 0] ∈ W`, `![0, a, 0] ∈ W`, and `![0, 0, a] ∈ W` for every `a : K`.
  have he0 : ∀ a : K, ![a, 0, 0] ∈ W := fun a => by
    have hu1 : ![a, IK * a, 0] ∈ W := hline a
    have hu2 : ![a, -(IK * a), 0] ∈ W := by
      have h := hD _ hu1
      rw [diagSign_mulVec] at h
      simpa using h
    have hsum : (2⁻¹ : ℂ) • (![a, IK * a, 0] + ![a, -(IK * a), 0]) ∈ W :=
      W.smul_mem (2⁻¹ : ℂ) (W.add_mem hu1 hu2)
    have heq : (2⁻¹ : ℂ) • (![a, IK * a, 0] + ![a, -(IK * a), 0]) = ![a, 0, 0] := by
      ext i; fin_cases i
      · simp only [Pi.smul_apply, Pi.add_apply, Algebra.smul_def, map_inv₀, map_ofNat]
        change (2 : K)⁻¹ * (a + a) = a
        have h2 : (2 : K) ≠ 0 := two_ne_zero_K
        field_simp [h2]; ring
      · simp only [Pi.smul_apply, Pi.add_apply, Algebra.smul_def, map_inv₀, map_ofNat]
        change (2 : K)⁻¹ * (IK * a + -(IK * a)) = 0
        ring
      · simp only [Pi.smul_apply, Pi.add_apply, Algebra.smul_def, map_inv₀, map_ofNat]
        change (2 : K)⁻¹ * (0 + 0) = 0
        ring
    rwa [heq] at hsum
  have he1 : ∀ a : K, ![0, a, 0] ∈ W := fun a => by
    have h := hP _ (he0 a)
    rw [cycPerm_mulVec] at h
    simpa using h
  have he2 : ∀ a : K, ![0, 0, a] ∈ W := fun a => by
    have h := hP _ (he1 a)
    rw [cycPerm_mulVec] at h
    simpa using h
  intro w _
  have hw_eq : w = ![w 0, 0, 0] + ![0, w 1, 0] + ![0, 0, w 2] := by
    ext i; fin_cases i <;> simp
  rw [hw_eq]
  exact W.add_mem (W.add_mem (he0 (w 0)) (he1 (w 1))) (he2 (w 2))

/-- Given any `ℂ`-linear functional `φ : K →ₗ[ℂ] ℂ`, construct the `H`-invariant bilinear form
`Ψ_φ(u ⊗ v) = φ(u ⬝ᵥ v)` on `V ⊗[ℂ] V`. -/
private noncomputable def formOf (φ : K →ₗ[ℂ] ℂ) : V ⊗[ℂ] V →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v => φ (dotProduct u v)
          map_add' := fun v₁ v₂ => by rw [dotProduct_add, map_add]
          map_smul' := fun c v => by
            have h : dotProduct u (c • v) = c • dotProduct u v := by
              simp [dotProduct, Finset.smul_sum]
            rw [h, map_smul]
            rfl }
      map_add' := fun u₁ u₂ => by
        ext v; simp [add_dotProduct, map_add]
      map_smul' := fun c u => by
        apply LinearMap.ext
        intro v
        have h : dotProduct (c • u) v = c • dotProduct u v := by
          simp [dotProduct, Finset.smul_sum]
        change φ (dotProduct (c • u) v) = c • φ (dotProduct u v)
        rw [h, map_smul] }

private lemma formOf_tmul (φ : K →ₗ[ℂ] ℂ) (u v : V) :
    formOf φ (u ⊗ₜ[ℂ] v) = φ (dotProduct u v) := rfl

private lemma dotProduct_orth (g : Orth3) (u v : V) :
    dotProduct (g.mat.mulVec u) (g.mat.mulVec v) = dotProduct u v := by
  have h1 : g.mat.mulVec u = u ᵥ* g.matᵀ := by
    ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  rw [h1, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, g.transpose_mul_self,
    Matrix.one_mulVec]

/-- Every functional `φ : K →ₗ[ℂ] ℂ` yields an `H`-invariant bilinear form `formOf φ`. -/
private lemma isHopfInvariant_formOf (φ : K →ₗ[ℂ] ℂ) : IsHopfInvariant rep (formOf φ) := by
  intro ξ f₁ f₂
  induction ξ using MonoidAlgebra.induction_linear with
  | zero =>
    simp [map_zero]
  | add ξ₁ ξ₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, add_mul, h₁, h₂]
  | single g c =>
    have hs : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℂ) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul]
    have hgl := MonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ) g
    rw [hgl.comul_eq_tmul_self, hgl.counit_eq_one]
    have hact : actTensor rep (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] MonoidAlgebra.single g (1 : ℂ))
        (f₁ ⊗ₜ[ℂ] f₂) = (g.mat.mulVec f₁) ⊗ₜ[ℂ] (g.mat.mulVec f₂) := by
      simp [actTensor, rep_single]
    rw [hact, formOf_tmul, formOf_tmul, dotProduct_orth]
    simp

/-- `1` and `RatFunc.X` are `ℂ`-linearly independent in `K = RatFunc ℂ`. -/
private lemma linearIndependent_one_X :
    LinearIndependent ℂ (![(1 : K), RatFunc.X] : Fin 2 → K) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] at hc
  have hpoly : algebraMap (Polynomial ℂ) K
      (Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X) = 0 := by
    have hX : algebraMap (Polynomial ℂ) K Polynomial.X = RatFunc.X := rfl
    have hC : ∀ z : ℂ, algebraMap (Polynomial ℂ) K (Polynomial.C z) = algebraMap ℂ K z := fun z =>
      rfl
    rw [map_add, map_mul, hC, hC, hX]
    simpa [Algebra.smul_def] using hc
  have hp0 : Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X = 0 :=
    (IsFractionRing.injective (Polynomial ℂ) K) (by rwa [map_zero])
  intro i
  fin_cases i
  · have h0 := congrArg (fun p : Polynomial ℂ => p.coeff 0) hp0
    simpa using h0
  · have h1 := congrArg (fun p : Polynomial ℂ => p.coeff 1) hp0
    simpa using h1

/-- Construct two `ℂ`-linear functionals `φ₁, φ₂ : K →ₗ[ℂ] ℂ` separating `1` and `RatFunc.X`. -/
private lemma exists_separating_functionals :
    ∃ φ₁ φ₂ : K →ₗ[ℂ] ℂ, φ₁ 1 = 1 ∧ φ₁ RatFunc.X = 0 ∧ φ₂ 1 = 0 ∧ φ₂ RatFunc.X = 1 := by
  let v : Fin 2 → K := ![1, RatFunc.X]
  let S : Submodule ℂ K := Submodule.span ℂ (Set.range v)
  let bS : Module.Basis (Fin 2) ℂ S := Module.Basis.span linearIndependent_one_X
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let proj : K →ₗ[ℂ] S := S.projectionOnto T hST
  let φ₁ : K →ₗ[ℂ] ℂ := (bS.constr ℂ (![1, 0] : Fin 2 → ℂ)).comp proj
  let φ₂ : K →ₗ[ℂ] ℂ := (bS.constr ℂ (![0, 1] : Fin 2 → ℂ)).comp proj
  have hmem0 : (1 : K) ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have hmem1 : (RatFunc.X : K) ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have hb0 : bS 0 = ⟨1, hmem0⟩ := Module.Basis.span_apply linearIndependent_one_X 0
  have hb1 : bS 1 = ⟨RatFunc.X, hmem1⟩ := Module.Basis.span_apply linearIndependent_one_X 1
  refine ⟨φ₁, φ₂, ?_, ?_, ?_, ?_⟩
  · change bS.constr ℂ ![1, 0] (proj 1) = 1
    have hp : proj 1 = bS 0 := by
      rw [hb0]; exact Submodule.projectionOnto_apply_left hST ⟨1, hmem0⟩
    rw [hp, Module.Basis.constr_basis]; rfl
  · change bS.constr ℂ ![1, 0] (proj RatFunc.X) = 0
    have hp : proj RatFunc.X = bS 1 := by
      rw [hb1]; exact Submodule.projectionOnto_apply_left hST ⟨RatFunc.X, hmem1⟩
    rw [hp, Module.Basis.constr_basis]; rfl
  · change bS.constr ℂ ![0, 1] (proj 1) = 0
    have hp : proj 1 = bS 0 := by
      rw [hb0]; exact Submodule.projectionOnto_apply_left hST ⟨1, hmem0⟩
    rw [hp, Module.Basis.constr_basis]; rfl
  · change bS.constr ℂ ![0, 1] (proj RatFunc.X) = 1
    have hp : proj RatFunc.X = bS 1 := by
      rw [hb1]; exact Submodule.projectionOnto_apply_left hST ⟨RatFunc.X, hmem1⟩
    rw [hp, Module.Basis.constr_basis]; rfl

end OMA.P_mo_484956

open TensorProduct OMA.S_mo_484956 OMA.P_mo_484956

theorem OMA.solution : type_of% @OMA.S_mo_484956.main := by
  intro hall
  obtain ⟨φ₁, φ₂, h11, h1X, h21, h2X⟩ := exists_separating_functionals
  let Ψ₁ := formOf φ₁
  let Ψ₂ := formOf φ₂
  have hΨ₁_ne : Ψ₁ ≠ 0 := by
    intro h0
    have hval := congrArg (fun f => f ((![1, 0, 0] : V) ⊗ₜ[ℂ] (![1, 0, 0] : V))) h0
    simp only [Ψ₁, formOf_tmul, LinearMap.zero_apply] at hval
    have hdot : dotProduct (![1, 0, 0] : V) (![1, 0, 0] : V) = (1 : K) := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [hdot, h11] at hval
    exact one_ne_zero hval
  obtain ⟨c, hc⟩ := hall H V rep isIrreducibleRep_rep Ψ₁ Ψ₂
    (isHopfInvariant_formOf φ₁) (isHopfInvariant_formOf φ₂) hΨ₁_ne
  have hc0 : c = 0 := by
    have hval := congrArg (fun f => f ((![1, 0, 0] : V) ⊗ₜ[ℂ] (![1, 0, 0] : V))) hc
    simp only [Ψ₁, Ψ₂, LinearMap.smul_apply, formOf_tmul, smul_eq_mul] at hval
    have hdot : dotProduct (![1, 0, 0] : V) (![1, 0, 0] : V) = (1 : K) := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [hdot, h11, h21, mul_one] at hval
    exact hval.symm
  have h10 : (1 : ℂ) = 0 := by
    have hval := congrArg (fun f => f ((![RatFunc.X, 0, 0] : V) ⊗ₜ[ℂ] (![1, 0, 0] : V))) hc
    simp only [Ψ₁, Ψ₂, hc0, zero_smul, LinearMap.zero_apply, formOf_tmul] at hval
    have hdot : dotProduct (![RatFunc.X, 0, 0] : V) (![1, 0, 0] : V) = (RatFunc.X : K) := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [hdot, h2X] at hval
    exact hval
  exact one_ne_zero h10
