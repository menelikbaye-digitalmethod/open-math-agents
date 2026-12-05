import OMAStatements.S_mo_377254
import Mathlib

namespace OMA.Aux377

open OMA.S_mo_377254 MvPolynomial

/-- The coordinate matrix of a point. -/
def pt {m : ℕ} {n : Fin m → ℕ} (x : Vars n → ℂ) : Matrix (Entry n) (Entry n) ℂ :=
  fun a c => x (some (a, c))

/-- A row of a coordinate matrix, as an element of the product of matrix algebras. -/
def row {m : ℕ} {n : Fin m → ℕ} (M : Matrix (Entry n) (Entry n) ℂ) (a : Entry n) : Blocks n :=
  fun i => Matrix.of fun j k => M a ⟨i, (j, k)⟩

theorem eqs_iff {m : ℕ} (n : Fin m → ℕ) (e : Entry n) (t : Entry n → Entry n → Entry n)
    (x : Vars n → ℂ) :
    (∀ p ∈ equations n e t, aeval x p = 0) ↔
      (x none * (pt x).det = 1 ∧
        (∀ c : Entry n, pt x e c = if c.2.1 = c.2.2 then 1 else 0) ∧
        ∀ a b c : Entry n, pt x (t a b) c =
          ∑ k : Fin (n c.1), pt x a ⟨c.1, c.2.1, k⟩ * pt x b ⟨c.1, k, c.2.2⟩) := by
  have hX : ∀ a c, aeval x (genericRows n a c) = pt x a c := by
    intro a c
    simp [genericRows, pt]
  have hdet : aeval x (genericRows n).det = (pt x).det := by
    rw [AlgHom.map_det]
    congr 1
    ext a c
    simp [genericRows, pt]
  have hmem : ∀ p, p ∈ equations n e t ↔
      (p = X none * (genericRows n).det - 1 ∨
        ∃ c : Entry n, genericRows n e c - (if c.2.1 = c.2.2 then 1 else 0) = p) ∨
      ∃ q : Entry n × Entry n × Entry n,
        genericRows n (t q.1 q.2.1) q.2.2 - ∑ k : Fin (n q.2.2.1),
          genericRows n q.1 ⟨q.2.2.1, q.2.2.2.1, k⟩ * genericRows n q.2.1 ⟨q.2.2.1, k, q.2.2.2.2⟩
          = p := fun p => Iff.rfl
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have h1 := h _ ((hmem _).2 (Or.inl (Or.inl rfl)))
      simp only [map_sub, map_mul, aeval_X, map_one, hdet] at h1
      exact sub_eq_zero.1 h1
    · intro c
      have h2 := h _ ((hmem _).2 (Or.inl (Or.inr ⟨c, rfl⟩)))
      rw [map_sub, hX, sub_eq_zero] at h2
      rw [h2]
      split_ifs <;> simp
    · intro a b c
      have h3 := h _ ((hmem _).2 (Or.inr ⟨(a, b, c), rfl⟩))
      simp only [map_sub, map_sum, map_mul, hX] at h3
      exact sub_eq_zero.1 h3
  · rintro ⟨h1, h2, h3⟩ p hp
    rcases (hmem p).1 hp with (rfl | ⟨c, rfl⟩) | ⟨q, rfl⟩
    · simp only [map_sub, map_mul, aeval_X, map_one, hdet]
      exact sub_eq_zero.2 h1
    · rw [map_sub, hX, h2 c, sub_eq_zero]
      split_ifs <;> simp
    · simp only [map_sub, map_sum, map_mul, hX]
      exact sub_eq_zero.2 (h3 _ _ _)

theorem lift_coord {m : ℕ} {n : Fin m → ℕ} (G : Type) [Group G] [Fintype G]
    (F : G →* Blocks n) (f : MonoidAlgebra ℂ G) (i : Fin m) (j k : Fin (n i)) :
    (MonoidAlgebra.lift ℂ (Blocks n) G F f) i j k = ∑ a, f.coeff a * F a i j k := by
  have h : MonoidAlgebra.lift ℂ (Blocks n) G F f = ∑ a, f.coeff a • F a := by
    rw [MonoidAlgebra.lift_apply]
    exact Finsupp.sum_fintype _ _ (fun a => zero_smul _ _)
  rw [h]
  simp [Finset.sum_apply, Matrix.sum_apply]

end OMA.Aux377

open OMA.S_mo_377254 OMA.Aux377 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_377254.main := by
  intro m n
  constructor
  · rintro ⟨G, _, _, ⟨φ⟩⟩
    let _ : Fintype G := Fintype.ofFinite G
    let coord : Blocks n ≃ₗ[ℂ] (Entry n → ℂ) :=
      { toFun := fun B c => B c.1 c.2.1 c.2.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v i => Matrix.of fun j k => v ⟨i, (j, k)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let L : (G → ℂ) ≃ₗ[ℂ] (Entry n → ℂ) :=
      (Finsupp.linearEquivFunOnFinite ℂ ℂ G).symm ≪≫ₗ
        (MonoidAlgebra.coeffLinearEquiv ℂ).symm ≪≫ₗ φ.toLinearEquiv ≪≫ₗ coord
    have hcard : Fintype.card (Entry n) = Fintype.card G := (card_eq_of_linearEquiv ℂ L).symm
    let σ : Entry n ≃ G := Fintype.equivOfCardEq hcard
    let L' : MonoidAlgebra ℂ G ≃ₗ[ℂ] (Entry n → ℂ) := φ.toLinearEquiv ≪≫ₗ coord
    let M : Matrix (Entry n) (Entry n) ℂ := fun a => L' (MonoidAlgebra.single (σ a) 1)
    have hunit : IsUnit M := by
      rw [← Matrix.linearIndependent_rows_iff_isUnit]
      have hli := ((MonoidAlgebra.basis G ℂ).linearIndependent.comp σ σ.injective).map'
        L'.toLinearMap L'.ker
      exact hli
    have hdet : M.det ≠ 0 := by
      have := (Matrix.isUnit_iff_isUnit_det M).1 hunit
      exact this.ne_zero
    let x : Vars n → ℂ := fun v => v.elim (M.det)⁻¹ (fun p => M p.1 p.2)
    have hpt : pt x = M := rfl
    refine ⟨σ.symm 1, fun a b => σ.symm (σ a * σ b), ?_, ?_⟩
    · intro a
      exact ⟨σ.symm (σ a)⁻¹, by simp⟩
    · have hzero := (eqs_iff n (σ.symm 1) (fun a b => σ.symm (σ a * σ b)) x).2 (by
        rw [hpt]
        refine ⟨inv_mul_cancel₀ hdet, ?_, ?_⟩
        · intro c
          show (φ (MonoidAlgebra.single (σ (σ.symm 1)) 1)) c.1 c.2.1 c.2.2 = _
          rw [Equiv.apply_symm_apply, ← MonoidAlgebra.one_def, map_one]
          simp [Matrix.one_apply]
        · intro a b c
          show (φ (MonoidAlgebra.single (σ (σ.symm (σ a * σ b))) 1)) c.1 c.2.1 c.2.2 =
            ∑ k : Fin (n c.1), (φ (MonoidAlgebra.single (σ a) 1)) c.1 c.2.1 k *
              (φ (MonoidAlgebra.single (σ b) 1)) c.1 k c.2.2
          have hs : MonoidAlgebra.single (σ a * σ b) (1 : ℂ) =
              MonoidAlgebra.single (σ a) 1 * MonoidAlgebra.single (σ b) 1 := by
            rw [MonoidAlgebra.single_mul_single, one_mul]
          rw [Equiv.apply_symm_apply, hs, map_mul, Pi.mul_apply, Matrix.mul_apply])
      intro htop
      have h1 : (1 : MvPolynomial (Vars n) ℚ) ∈
          Ideal.span (equations n (σ.symm 1) (fun a b => σ.symm (σ a * σ b))) := by
        rw [htop]; exact Submodule.mem_top
      have hker : Ideal.span (equations n (σ.symm 1) (fun a b => σ.symm (σ a * σ b))) ≤
          RingHom.ker (aeval x : MvPolynomial (Vars n) ℚ →ₐ[ℚ] ℂ) :=
        Ideal.span_le.2 (fun p hp => (RingHom.mem_ker).2 (hzero p hp))
      have h2 := (RingHom.mem_ker).1 (hker h1)
      rw [map_one] at h2
      exact one_ne_zero h2
  · rintro ⟨e, t, hinv, hI⟩
    obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal _ hI
    obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hPmax
    have hzero : ∀ p ∈ equations n e t, aeval x p = 0 := by
      intro p hp
      have hpP : p ∈ P := hIP (Ideal.subset_span hp)
      rw [hx] at hpP
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).1 hpP
    obtain ⟨h1, h2, h3⟩ := (eqs_iff n e t x).1 hzero
    have hdet : (pt x).det ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      exact zero_ne_one h1
    have hunit : IsUnit (pt x) :=
      (Matrix.isUnit_iff_isUnit_det (pt x)).2 (isUnit_iff_ne_zero.2 hdet)
    have hrow_inj : Function.Injective (row (pt x)) := by
      intro a b hab
      by_contra hne
      have hrows : pt x a = pt x b := by
        funext c
        exact congrFun (congrFun (congrFun hab c.1) c.2.1) c.2.2
      exact hdet (Matrix.det_zero_of_row_eq hne hrows)
    have hrow_one : row (pt x) e = 1 := by
      funext i
      ext j k
      show pt x e ⟨i, (j, k)⟩ = _
      rw [h2]
      simp [Matrix.one_apply]
    have hrow_mul : ∀ a b, row (pt x) (t a b) = row (pt x) a * row (pt x) b := by
      intro a b
      funext i
      ext j k
      show pt x (t a b) ⟨i, (j, k)⟩ = _
      rw [h3, Pi.mul_apply, Matrix.mul_apply]
      rfl
    let iMul : Mul (Entry n) := ⟨t⟩
    let iOne : One (Entry n) := ⟨e⟩
    let iInv : Inv (Entry n) := ⟨fun a => Classical.choose (hinv a)⟩
    let grp : Group (Entry n) := Group.ofLeftAxioms
      (fun a b c => hrow_inj (by
        show row (pt x) (t (t a b) c) = row (pt x) (t a (t b c))
        rw [hrow_mul, hrow_mul, hrow_mul, hrow_mul, mul_assoc]))
      (fun a => hrow_inj (by
        show row (pt x) (t e a) = row (pt x) a
        rw [hrow_mul, hrow_one, one_mul]))
      (fun a => Classical.choose_spec (hinv a))
    let F : Entry n →* Blocks n :=
      { toFun := row (pt x)
        map_one' := hrow_one
        map_mul' := hrow_mul }
    have hform : ∀ (f : MonoidAlgebra ℂ (Entry n)) (i : Fin m) (j k : Fin (n i)),
        (MonoidAlgebra.lift ℂ (Blocks n) (Entry n) F f) i j k
          = ∑ a, f.coeff a * pt x a ⟨i, (j, k)⟩ := fun f i j k => lift_coord (Entry n) F f i j k
    refine ⟨Entry n, grp, inferInstance,
      ⟨AlgEquiv.ofBijective (MonoidAlgebra.lift ℂ (Blocks n) (Entry n) F) ⟨?_, ?_⟩⟩⟩
    · rw [injective_iff_map_eq_zero]
      intro f hf
      apply MonoidAlgebra.coeff_injective
      have hv : Matrix.vecMul (⇑f.coeff) (pt x) = Matrix.vecMul 0 (pt x) := by
        funext c
        have := congrFun (congrFun (congrFun hf c.1) c.2.1) c.2.2
        rw [hform] at this
        rw [Matrix.zero_vecMul]
        exact this
      have := Matrix.vecMul_injective_of_isUnit hunit hv
      ext a
      exact congrFun this a
    · intro B
      let v : Entry n → ℂ := fun c => B c.1 c.2.1 c.2.2
      let w : Entry n → ℂ := Matrix.vecMul v (pt x)⁻¹
      have hw : Matrix.vecMul w (pt x) = v := by
        show Matrix.vecMul (Matrix.vecMul v (pt x)⁻¹) (pt x) = v
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit),
          Matrix.vecMul_one]
      refine ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm w), ?_⟩
      funext i
      ext j k
      rw [hform]
      exact congrFun hw ⟨i, (j, k)⟩
