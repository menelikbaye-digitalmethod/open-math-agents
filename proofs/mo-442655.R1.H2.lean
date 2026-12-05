import OMAReductions.R_mo_442655_R1

namespace OMA.P_mo_442655

open Matrix OMA.S_mo_442655
open scoped InnerProductSpace

theorem exists_neg_fixed {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (J : G →ₗ[ℝ] G) (hJ : ∀ x, ‖J x‖ = ‖x‖)
    (hdet : LinearMap.det J = -1) : ∃ x : G, x ≠ 0 ∧ J x = -x := by
  let Ji : G →ₗᵢ[ℝ] G := { toLinearMap := J, norm_map' := hJ }
  have hinner : ∀ x y, ⟪J x, J y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => Ji.inner_map_map x y
  have h1 : LinearMap.adjoint J * J = 1 := by
    ext x
    refine ext_inner_right ℝ fun y => ?_
    rw [Module.End.mul_apply, LinearMap.adjoint_inner_left, hinner, Module.End.one_apply]
  have h2 : J * LinearMap.adjoint J = 1 := mul_eq_one_comm.1 h1
  have hadj : ∀ f : G →ₗ[ℝ] G, (LinearMap.adjoint f).det = f.det := by
    intro f
    let b := stdOrthonormalBasis ℝ G
    rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis,
      LinearMap.toMatrix_adjoint b b, Matrix.det_conjTranspose]
    simp
  have e : J + 1 = J * LinearMap.adjoint (J + 1) := by
    rw [map_add, LinearMap.adjoint_one, mul_add, h2, mul_one, add_comm]
  have hd : (J + 1).det = 0 := by
    have : (J + 1).det = -(J + 1).det := by
      conv_lhs => rw [e]
      rw [map_mul, hadj, hdet, neg_one_mul]
    linarith
  obtain ⟨x, hx, hx0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.bot_lt_ker_of_det_eq_zero hd).ne'
  refine ⟨x, hx0, ?_⟩
  rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply] at hx
  exact eq_neg_of_add_eq_zero_left hx

theorem unit_norm {n : ℕ} (W : Mat n) (hW : W ∈ unitaryGroup (Fin n) ℂ)
    (y : EuclideanSpace ℂ (Fin n)) : ‖toEuclideanLin W y‖ = ‖y‖ := by
  have h1 : ⟪toEuclideanLin W y, toEuclideanLin W y⟫_ℂ = ⟪y, y⟫_ℂ := by
    have hc : toEuclideanLin Wᴴ (toEuclideanLin W y) = y := by
      show WithLp.toLp 2 (Wᴴ *ᵥ (W *ᵥ WithLp.ofLp y)) = y
      rw [mulVec_mulVec, ← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem hW,
        one_mulVec]
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hc]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖toEuclideanLin W y‖ ^ 2 = ‖y‖ ^ 2 := by exact_mod_cast h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

theorem euclid_mulVec {n : ℕ} (W : Mat n) (hW : W ∈ unitaryGroup (Fin n) ℂ) (v : Fin n → ℂ) :
    euclid (W *ᵥ v) = euclid v :=
  unit_norm W hW (WithLp.toLp 2 v)

theorem euclid_star {n : ℕ} (v : Fin n → ℂ) : euclid (star v) = euclid v := by
  simp [euclid, EuclideanSpace.norm_eq]

theorem odd_case {n : ℕ} (hn : Odd n) (W : Mat n) (hW : W ∈ unitaryGroup (Fin n) ℂ) :
    ∃ x : Fin n → ℂ, x ≠ 0 ∧ W *ᵥ star x = -x := by
  let eF : EuclideanSpace ℂ (Fin n) ≃ₗ[ℝ] (Fin n → ℂ) := WithLp.linearEquiv 2 ℝ (Fin n → ℂ)
  let Cpi : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) :=
    LinearMap.pi (fun i => Complex.conjAe.toLinearEquiv.toLinearMap ∘ₗ LinearMap.proj i)
  let C : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n) :=
    eF.symm.toLinearMap ∘ₗ Cpi ∘ₗ eF.toLinearMap
  let A : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n) :=
    (toEuclideanLin W).restrictScalars ℝ
  let J := A ∘ₗ C
  have hJapp : ∀ y, J y = WithLp.toLp 2 (W *ᵥ star (WithLp.ofLp y)) := fun y => rfl
  have hdetC : LinearMap.det C = (-1) ^ n := by
    have := LinearMap.det_conj Cpi eF.symm
    rw [LinearEquiv.symm_symm] at this
    rw [show C = (eF.symm : (Fin n → ℂ) →ₗ[ℝ] _) ∘ₗ Cpi ∘ₗ (eF : _ →ₗ[ℝ] (Fin n → ℂ)) from rfl,
      this, LinearMap.det_pi]
    simp [Complex.det_conjAe]
  have hdetA : LinearMap.det A = 1 := by
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
    show Complex.normSq (LinearMap.det
      (Matrix.toLin (PiLp.basisFun 2 ℂ (Fin n)) (PiLp.basisFun 2 ℂ (Fin n)) W)) = 1
    rw [LinearMap.det_toLin]
    have hd := Matrix.det_of_mem_unitary hW
    rw [Unitary.mem_iff] at hd
    have h3 : (Complex.normSq (det W) : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]; exact hd.1
    exact_mod_cast h3
  have hdet : LinearMap.det J = -1 := by
    rw [LinearMap.det_comp, hdetA, hdetC, one_mul, hn.neg_one_pow]
  have hnorm : ∀ y, ‖J y‖ = ‖y‖ := by
    intro y
    rw [hJapp]
    exact (euclid_mulVec W hW _).trans (euclid_star _)
  obtain ⟨y, hy0, hy⟩ := exists_neg_fixed J hnorm hdet
  refine ⟨WithLp.ofLp y, fun h => hy0 ?_, ?_⟩
  · rw [← WithLp.toLp_ofLp (p := 2) y, h]; rfl
  · have := congrArg WithLp.ofLp hy
    rw [hJapp] at this
    simpa using this

end OMA.P_mo_442655

open OMA.P_mo_442655 OMA.S_mo_442655 Matrix in
theorem OMA.solution : OMA.R_mo_442655_R1.H2 := by
  intro n hn m ⟨hm0, U, V, hUV⟩
  set W : Mat n := star (U : Mat n) * (V : Mat n) with hWdef
  have hW : W ∈ unitaryGroup (Fin n) ℂ := Submonoid.mul_mem _ (Unitary.star_mem U.2) V.2
  have hUW : (U : Mat n) * W = V := by
    rw [hWdef, ← mul_assoc, Unitary.mul_star_self_of_mem U.2, one_mul]
  have key : ∀ x, euclid (x - W *ᵥ star x) ≤ m * euclid x := by
    intro x
    have h := hUV x
    have e : (U : Mat n) *ᵥ x - (V : Mat n) *ᵥ star x = (U : Mat n) *ᵥ (x - W *ᵥ star x) := by
      rw [mulVec_sub, mulVec_mulVec, hUW]
    rwa [e, euclid_mulVec _ U.2] at h
  have epos : ∀ x : Fin n → ℂ, x ≠ 0 → 0 < euclid x := by
    intro x hx
    refine norm_pos_iff.2 fun h => hx ?_
    rw [← WithLp.ofLp_toLp 2 x, h]; rfl
  split_ifs with he
  · let x : Fin n → ℂ := Pi.single ⟨0, hn⟩ 1
    have hx0 : x ≠ 0 := by
      intro h
      have := congrFun h ⟨0, hn⟩
      simp [x] at this
    have h1 := key x
    have h2 := key (Complex.I • x)
    have e2 : Complex.I • x - W *ᵥ star (Complex.I • x) = Complex.I • (x + W *ᵥ star x) := by
      rw [star_smul, mulVec_smul, Complex.star_def, Complex.conj_I, smul_add, neg_smul, sub_neg_eq_add]
    have hsm : ∀ v : Fin n → ℂ, euclid (Complex.I • v) = euclid v := by
      intro v
      simp only [euclid, WithLp.toLp_smul, norm_smul, Complex.norm_I, one_mul]
    rw [e2, hsm] at h2
    rw [hsm] at h2
    have hb : euclid (W *ᵥ star x) = euclid x := (euclid_mulVec W hW _).trans (euclid_star _)
    have par := parallelogram_law_with_norm ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))
      (WithLp.toLp 2 (W *ᵥ star x))
    rw [← WithLp.toLp_add, ← WithLp.toLp_sub] at par
    change euclid _ ^ 2 + euclid _ ^ 2 = 2 * (euclid x ^ 2 +
      euclid (W *ᵥ star x) ^ 2) at par
    rw [hb] at par
    have hp := epos x hx0
    have n1 : 0 ≤ euclid (x + W *ᵥ star x) := norm_nonneg _
    have n2 : 0 ≤ euclid (x - W *ᵥ star x) := norm_nonneg _
    have hsq : 2 ≤ m ^ 2 := by
      by_contra hc
      push Not at hc
      have a1 : euclid (x + W *ᵥ star x) * euclid (x + W *ᵥ star x) ≤ (m * euclid x) ^ 2 := by
        nlinarith
      have a2 : euclid (x - W *ᵥ star x) * euclid (x - W *ᵥ star x) ≤ (m * euclid x) ^ 2 := by
        nlinarith
      nlinarith [mul_lt_mul_of_pos_right hc (pow_pos hp 2)]
    calc Real.sqrt 2 ≤ Real.sqrt (m ^ 2) := Real.sqrt_le_sqrt hsq
      _ = m := Real.sqrt_sq hm0
  · obtain ⟨x, hx0, hx⟩ := odd_case (Nat.not_even_iff_odd.1 he) W hW
    have h := key x
    rw [hx, sub_neg_eq_add, ← two_smul ℂ x] at h
    have e : euclid ((2 : ℂ) • x) = 2 * euclid x := by
      simp only [euclid, WithLp.toLp_smul, norm_smul]
      norm_num
    rw [e] at h
    have hp := epos x hx0
    nlinarith
