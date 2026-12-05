import OMAStatements.S_mo_40802

open OMA.S_mo_40802

private lemma group_inv_formula {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (v u : n → R)
    (hv : A.mulVec v = 0) (hu : Matrix.vecMul u A = 0) (huv : dotProduct u v = 1)
    (hdet : IsUnit (A + Matrix.vecMulVec v u).det) :
    let E := Matrix.vecMulVec v u
    let X := (A + E)⁻¹ - E
    IsGroupInverse A X ∧ ∀ Y, IsGroupInverse A Y → Y = X := by
  intro E X
  have hAE : A * E = 0 := by
    rw [Matrix.mul_vecMulVec, hv]
    ext i j
    simp [Matrix.vecMulVec_apply]
  have hEA : E * A = 0 := by
    rw [Matrix.vecMulVec_mul, hu]
    ext i j
    simp [Matrix.vecMulVec_apply]
  have hEE : E * E = E := by
    ext i j
    simp only [E, Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc
      ∑ k, v i * u k * (v k * u j)
          = v i * (∑ k, u k * v k) * u j := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = v i * u j := by
            have hdot : (∑ k, u k * v k) = 1 := huv
            rw [hdot, mul_one]
  set B := A + E
  have hBBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hdet
  have hBinvB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdet
  have hBE : B * E = E := by simp [B, add_mul, hAE, hEE]
  have hEB : E * B = E := by simp [B, mul_add, hEA, hEE]
  have hBinvE : B⁻¹ * E = E := by
    calc
      B⁻¹ * E = B⁻¹ * (B * E) := by rw [hBE]
      _ = (B⁻¹ * B) * E := by rw [Matrix.mul_assoc]
      _ = E := by rw [hBinvB, Matrix.one_mul]
  have hEBinv : E * B⁻¹ = E := by
    calc
      E * B⁻¹ = (E * B) * B⁻¹ := by rw [hEB]
      _ = E * (B * B⁻¹) := by rw [Matrix.mul_assoc]
      _ = E := by rw [hBBinv, Matrix.mul_one]
  have hAeq : A = B - E := by simp [B]
  have hAX : A * X = 1 - E := by
    calc
      A * X = (B - E) * (B⁻¹ - E) := by rw [hAeq]
      _ = B * B⁻¹ - B * E - E * B⁻¹ + E * E := by noncomm_ring
      _ = 1 - E := by rw [hBBinv, hBE, hEBinv, hEE]; abel
  have hXA : X * A = 1 - E := by
    calc
      X * A = (B⁻¹ - E) * (B - E) := by rw [hAeq]
      _ = B⁻¹ * B - B⁻¹ * E - E * B + E * E := by noncomm_ring
      _ = 1 - E := by rw [hBinvB, hBinvE, hEB, hEE]; abel
  have hAXA : A * X * A = A := by
    rw [hAX, sub_mul, Matrix.one_mul, hEA, sub_zero]
  have hXAX : X * A * X = X := by
    calc
      X * A * X = X * (A * X) := by rw [Matrix.mul_assoc]
      _ = (B⁻¹ - E) * (1 - E) := by rw [hAX]
      _ = B⁻¹ * 1 - B⁻¹ * E - E * 1 + E * E := by noncomm_ring
      _ = B⁻¹ - E := by simp only [Matrix.mul_one, hBinvE, hEE]; abel
  have hX : IsGroupInverse A X := ⟨hAXA, hXAX, hAX.trans hXA.symm⟩
  refine ⟨hX, fun Y ⟨hAYA, hYAY, hAY⟩ => ?_⟩
  have hAX_eq_AY : A * X = A * Y := by
    calc
      A * X = (A * Y * A) * X := by rw [hAYA]
      _ = (Y * A) * (A * X) := by rw [hAY, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = Y * A * (X * A) := by rw [hAX.trans hXA.symm, Matrix.mul_assoc]
      _ = Y * (A * X * A) := by simp only [Matrix.mul_assoc]
      _ = Y * A := by rw [hAXA]
      _ = A * Y := hAY.symm
  calc
    Y = Y * A * Y := hYAY.symm
    _ = (A * Y) * Y := by rw [hAY]
    _ = (A * X) * Y := by rw [← hAX_eq_AY]
    _ = X * (A * Y) := by rw [hAX.trans hXA.symm, Matrix.mul_assoc]
    _ = X * (A * X) := by rw [← hAX_eq_AY]
    _ = X := by rw [← Matrix.mul_assoc, hXAX]

private lemma unit_det_of_ker_dim_one {n K : Type} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) (v u : n → K)
    (hker : ∀ x, A.mulVec x = 0 → ∃ c : K, x = c • v)
    (hu : Matrix.vecMul u A = 0) (huv : dotProduct u v = 1) :
    IsUnit (A + Matrix.vecMulVec v u).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  rw [Matrix.add_mulVec, Matrix.vecMulVec_mulVec] at hx
  have hux : dotProduct u x = 0 := by
    have hdot := congr_arg (dotProduct u) hx
    simp only [dotProduct_zero, dotProduct_add, dotProduct_smul] at hdot
    have huAx : dotProduct u (A.mulVec x) = 0 := by
      rw [Matrix.dotProduct_mulVec, hu, zero_dotProduct]
    rw [huAx, zero_add, huv] at hdot
    simpa [op_smul_eq_mul] using hdot
  rw [hux, MulOpposite.op_zero, zero_smul, add_zero] at hx
  obtain ⟨c, rfl⟩ := hker x hx
  have hcu : c = 0 := by
    have := hux
    rw [dotProduct_smul, smul_eq_mul, huv, mul_one] at this
    exact this
  exact hx0 (by rw [hcu, zero_smul])

theorem OMA.solution : type_of% @OMA.S_mo_40802.main := by
  refine ⟨fun n R _ _ _ A v u hv hu huv hdet => group_inv_formula A v u hv hu huv hdet,
    fun n K _ _ _ A v u _ hker hu huv => unit_det_of_ker_dim_one A v u hker hu huv,
    fun m P lam v u hv hu huv hker => ?_⟩
  intro A E X
  have hAv : A.mulVec v = 0 := by
    simp [A, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv]
  have huA : Matrix.vecMul u A = 0 := by
    simp [A, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, hu]
  have hkerA : ∀ x, A.mulVec x = 0 → ∃ c : ℝ, x = c • v := by
    intro x hx
    apply hker x
    have hx' : lam • x - P.mulVec x = 0 := by
      simpa [A, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hx
    exact (sub_eq_zero.mp hx').symm
  have hdet := unit_det_of_ker_dim_one A v u hkerA huA huv
  exact ⟨hdet, group_inv_formula A v u hAv huA huv hdet⟩
