import OMAStatements.S_arxiv_2610_16723

open Matrix OMA.S_arxiv_2610_16723

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_16723.main := by
  intro n x y v w A hxy hw C K hK₁ hK₂ hn z lam
  have hentry (i j : Fin n) : K i j = v i * C i j * w j := by
    simp [K, transform, C, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hCK (a : Fin n → ℂ) : a ᵥ* K =
      fun j => (Cᵀ *ᵥ (fun i => v i * a i)) j * w j := by
    funext j
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, transpose_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hentry]
    ring
  have hv : v ᵥ* K = w := by
    rw [hCK]
    simp_rw [← pow_two, hn, one_mul]
  have hv' : Kᵀ *ᵥ v = w := by
    simpa only [Matrix.mulVec_transpose] using hv
  have hzK (j : Fin n) : (z ᵥ* K) j = lam j * w j :=
    congrFun (hCK z) j
  have hprod (i j : Fin n) : (x i - y j) * K i j = v i * w j := by
    rw [hentry]
    change (x i - y j) * (v i * (x i - y j)⁻¹ * w j) = _
    field_simp [sub_ne_zero.mpr (hxy i j)]
  let X := diagonal x
  let Y := diagonal y
  have hshift : X * K = K * Y + vecMulVec v w := by
    ext i j
    simpa only [X, Y, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
      Matrix.vecMulVec_apply, sub_mul, mul_comm (y j), sub_eq_iff_eq_add, add_comm] using hprod i j
  have hleft : (X * A - A * X) * K =
      X * (A * K) - (A * K) * Y - vecMulVec z w := by
    rw [sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hshift, Matrix.mul_add,
      Matrix.mul_vecMulVec, sub_add_eq_sub_sub, ← Matrix.mul_assoc A K Y]
  have hright : (vecMulVec v z - vecMulVec z v) * K =
      vecMulVec v (z ᵥ* K) - vecMulVec z w := by
    rw [sub_mul, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, hv]
  have back {M N : Mat n} (h : M * K = N * K) : M = N := by
    have eq := congrArg (fun B => B * Kᵀ) h
    simpa only [Matrix.mul_assoc, hK₂, Matrix.mul_one] using eq
  have hdisp : X * A - A * X = vecMulVec v z - vecMulVec z v ↔
      X * (A * K) - (A * K) * Y = vecMulVec v (z ᵥ* K) := by
    constructor
    · intro h
      have he := congrArg (fun B => B * K) h
      rw [hleft, hright] at he
      exact sub_left_inj.mp he
    · intro h
      apply back
      rw [hleft, hright, h]
  have hdiag : X * (A * K) - (A * K) * Y = vecMulVec v (z ᵥ* K) ↔
      A * K = K * diagonal lam := by
    simp only [← Matrix.ext_iff]
    simp only [X, Y, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.vecMulVec_apply, hzK]
    constructor <;> intro h i j
    · apply mul_left_cancel₀ (sub_ne_zero.mpr (hxy i j))
      calc
        (x i - y j) * (A * K) i j = v i * (lam j * w j) := by
          simpa only [sub_mul, mul_comm (y j)] using h i j
        _ = (v i * w j) * lam j := by ring
        _ = ((x i - y j) * K i j) * lam j := congrArg (· * lam j) (hprod i j).symm
        _ = (x i - y j) * (K i j * lam j) := mul_assoc _ _ _
    · rw [h]
      calc
        x i * (K i j * lam j) - K i j * lam j * y j =
            ((x i - y j) * K i j) * lam j := by ring
        _ = v i * (lam j * w j) := by rw [hprod]; ring
  have hμ (μ : Fin n → ℂ) (h : A = K * diagonal μ * Kᵀ) : μ = lam := by
    have hvec : z = K *ᵥ (fun i => μ i * w i) := by
      change A *ᵥ v = _
      rw [h, ← Matrix.mulVec_mulVec, hv', ← Matrix.mulVec_mulVec]
      congr 1
      funext j
      exact Matrix.mulVec_diagonal _ _ _
    funext j
    have hzk : z ᵥ* K = fun i => μ i * w i := by
      rw [hvec, Matrix.vecMul_mulVec, hK₁, Matrix.vecMul_one]
    apply mul_right_cancel₀ (hw j)
    exact (congrFun hzk j).symm.trans (hzK j)
  refine ⟨?_, hμ⟩
  change (∃ μ, A = K * diagonal μ * Kᵀ) ↔ X * A - A * X = _
  rw [hdisp, hdiag]
  constructor
  · rintro ⟨μ, h⟩
    rw [hμ μ h] at h
    rw [h, Matrix.mul_assoc _ Kᵀ K, hK₁, Matrix.mul_one]
  · intro h
    refine ⟨lam, ?_⟩
    have he := congrArg (fun B => B * Kᵀ) h
    simpa only [Matrix.mul_assoc A K Kᵀ, hK₂, Matrix.mul_one] using he
