import OMAStatements.S_mo_334576

open OMA.S_mo_334576
open scoped Matrix BigOperators

private def quad (A : Mat₃) (v : Vec₃) : ℝ := v ⬝ᵥ A *ᵥ v

private theorem scale_quad (A : Mat₃) (v : Vec₃) (t : ℝ) :
    quad A (t • v) = t ^ 2 * quad A v := by
  simp only [quad, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private theorem shift_quad (A : Mat₃) (v : Vec₃) (ell : ℝ) :
    quad (ell • (1 : Mat₃) - A) v = ell * (v ⬝ᵥ v) - quad A v := by
  simp [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]

private theorem scatter_quad {n : ℕ} (p : Fin n → Vec₃) (u : Vec₃) :
    quad (scatter p) u = ∑ i, (u ⬝ᵥ (p i - centroid p)) ^ 2 := by
  rw [quad, scatter, Matrix.sum_mulVec, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul]
  simp [MulOpposite.smul_eq_mul_unop, dotProduct_comm (p i - centroid p), pow_two]

private theorem centered_sum {n : ℕ} (p : Fin n → Vec₃) (hn : 0 < n) :
    (∑ i, (p i - centroid p)) = (0 : Vec₃) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  ext j
  simp only [centroid, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]
  field_simp
  ring

private theorem residual_split {n : ℕ} (p : Fin n → Vec₃) (hn : 0 < n)
    (u : Vec₃) (d : ℝ) :
    leastSquares p u d =
      quad (scatter p) u + (n : ℝ) * (u ⬝ᵥ centroid p - d) ^ 2 := by
  let c := u ⬝ᵥ centroid p - d
  let r (i : Fin n) := u ⬝ᵥ (p i - centroid p)
  have he (i : Fin n) : (u ⬝ᵥ p i - d) ^ 2 = r i ^ 2 + r i * (2 * c) + c ^ 2 := by
    dsimp [r, c]
    rw [dotProduct_sub]
    ring
  have hzero : (∑ i, r i) = 0 := by
    dsimp [r]
    rw [← dotProduct_sum, centered_sum p hn, dotProduct_zero]
  rw [leastSquares, scatter_quad]
  simp_rw [he, Finset.sum_add_distrib, ← Finset.sum_mul, hzero, zero_mul,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

private theorem inertia_hermitian {n : ℕ} (p : Fin n → Vec₃) : (inertia p).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp [inertia, scatter, Matrix.sum_apply, Matrix.vecMulVec, Matrix.one_apply, mul_comm, eq_comm]

private theorem rayleigh_axis (A : Mat₃) (hA : A.IsHermitian) (u : Vec₃) (hu : u ⬝ᵥ u = 1) :
    (∀ v : Vec₃, v ⬝ᵥ v = 1 → quad A v ≤ quad A u) ↔
      ∃ ell : ℝ, A *ᵥ u = ell • u ∧ (ell • (1 : Mat₃) - A).PosSemidef := by
  constructor
  · intro hm
    let ell := quad A u
    let M := ell • (1 : Mat₃) - A
    have hM : M.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((Matrix.isHermitian_one.smul (by simp : star ell = ell)).sub hA) (fun v => by
        change 0 ≤ quad M v
        rw [show M = ell • (1 : Mat₃) - A by rfl, shift_quad]
        by_cases hv : v = 0
        · subst v
          simp [quad]
        have hvpos : 0 < v ⬝ᵥ v := by
          exact Matrix.dotProduct_self_star_pos_iff.mpr hv
        let r := Real.sqrt (v ⬝ᵥ v)
        have hr : r ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
        have hrsq : r ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hvpos.le
        have hunit : (r⁻¹ • v) ⬝ᵥ (r⁻¹ • v) = 1 := by
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hrsq]
          field_simp
        have h := hm (r⁻¹ • v) hunit
        rw [scale_quad, inv_pow, mul_comm, ← div_eq_mul_inv] at h
        have hc : 0 < r ^ 2 := sq_pos_of_ne_zero hr
        have h' := (div_le_iff₀ hc).mp h
        change quad A v ≤ ell * r ^ 2 at h'
        rw [← hrsq]
        linarith)
    refine ⟨ell, ?_, hM⟩
    have hz : star u ⬝ᵥ M *ᵥ u = 0 := by
      change quad M u = 0
      rw [show M = ell • (1 : Mat₃) - A by rfl, shift_quad, hu, mul_one, sub_self]
    have hzero := (hM.dotProduct_mulVec_zero_iff u).mp hz
    dsimp [M] at hzero
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hzero
    exact (sub_eq_zero.mp hzero).symm
  · rintro ⟨ell, he, hM⟩ v hv
    have hu' : quad A u = ell := by
      rw [quad, he, dotProduct_smul, hu, smul_eq_mul, mul_one]
    rw [hu']
    have hv' : 0 ≤ quad (ell • (1 : Mat₃) - A) v := hM.dotProduct_mulVec_nonneg v
    rw [shift_quad, hv, mul_one] at hv'
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_334576.main := by
  intro n p u d hn
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have cr (v : Vec₃) (hv : v ⬝ᵥ v = 1) :
      quad (inertia p) v = (scatter p).trace - quad (scatter p) v := by
    rw [inertia, shift_quad, hv, mul_one]
  constructor
  · rintro ⟨hu, hopt⟩
    have hd : d = u ⬝ᵥ centroid p := by
      have hh := hopt u (u ⬝ᵥ centroid p) hu
      rw [residual_split p hn u d, residual_split p hn u (u ⬝ᵥ centroid p)] at hh
      simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hh
      by_contra hne
      have hpos : 0 < (n : ℝ) * (u ⬝ᵥ centroid p - d) ^ 2 :=
        mul_pos hnr (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))
      linarith
    refine ⟨hu, hd, (rayleigh_axis (inertia p) (inertia_hermitian p) u hu).mp ?_⟩
    intro v hv
    have hh := hopt v (v ⬝ᵥ centroid p) hv
    rw [hd, residual_split p hn, residual_split p hn] at hh
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hh
    rw [cr v hv, cr u hu]
    linarith
  · rintro ⟨hu, hd, haxis⟩
    refine ⟨hu, fun v b hv => ?_⟩
    have hr := (rayleigh_axis (inertia p) (inertia_hermitian p) u hu).mpr haxis v hv
    rw [cr v hv, cr u hu] at hr
    rw [hd, residual_split p hn, residual_split p hn]
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
    have hnon := mul_nonneg hnr.le (sq_nonneg (v ⬝ᵥ centroid p - b))
    linarith
