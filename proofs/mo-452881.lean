import OMAStatements.S_mo_452881

open Matrix
open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_452881.main := by
  intro m n s r c H S hH hS
  let d := fun p : Fin n × Fin m => if r p.2 = c p.1 then (1 : ℝ) else 0
  let D := diagonal d
  let K := S ⊗ₖ H
  let block (x : Fin n × Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
    fun i j => if r i = c j then x (j,i) else 0
  have hright (x) : D *ᵥ x = (block x).vec := by
    funext ⟨j,i⟩
    change (diagonal d *ᵥ x) (j,i) = if r i = c j then x (j,i) else 0
    rw [Matrix.mulVec_diagonal]
    by_cases h : r i = c j <;> simp [d,h]
  have hleft (x) : x ᵥ* D = (block x).vec := by
    rw [← hright]
    funext p
    exact (Matrix.vecMul_diagonal x d p).trans ((mul_comm _ _).trans (Matrix.mulVec_diagonal d x p).symm)
  have hquad (x) : x ⬝ᵥ ((D * K * D) *ᵥ x) =
      ((block x).transpose * H * block x * S).trace := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hleft, hright]
    change (block x).vec ⬝ᵥ ((S ⊗ₖ H) *ᵥ (block x).vec) = _
    rw [Matrix.kronecker_mulVec_vec, Matrix.vec_dotProduct_vec, hS]
    simp only [Matrix.mul_assoc]
  have hK : K.IsSymm := by
    ext ⟨i,j⟩ ⟨i',j'⟩
    change S i' i * H j' j = S i i' * H j j'
    rw [hS.apply i i', hH.apply j j']
  have hHerm : (D * K * D).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    change (D * K * D).transpose = _
    simp only [Matrix.transpose_mul, show D.transpose = D from diagonal_transpose _, show K.transpose = K from hK,
      Matrix.mul_assoc]
  change _ ↔ (D * K * D).PosSemidef
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨hHerm, fun x => ?_⟩
    rw [star_trivial, hquad]
    exact h (block x) (fun i j hij => by simp [block,hij])
  · rintro ⟨_, hx⟩ A hA
    have hb : block A.vec = A := by
      ext i j
      by_cases hij : r i = c j
      · simp [block, hij, Matrix.vec]
      · simp [block, hij, hA i j hij]
    have h := hx A.vec
    rwa [star_trivial, hquad, hb] at h
