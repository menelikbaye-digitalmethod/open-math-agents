import OMAStatements.S_mo_358566
import Mathlib
open OMA.S_mo_358566
private def col (j : Fin 2) : M := Matrix.of fun i k => if i = j ∧ k = 0 then 1 else 0
private theorem colprod (X : M) (j : Fin 2) : X * col j = X 0 j • col 0 + X 1 j • col 1 := by
  ext i k
  fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [col, Matrix.mul_apply, Fin.sum_univ_two]
private theorem inner_aux (D : Module.End ℚ M) (h : ∀ X Y : M, D (X*Y) = D X * Y + X * D Y) :
    ∃ B : M, ∀ X, D X = B * X - X * B := by
  let B : M := Matrix.of fun i j => D (col j) i 0
  refine ⟨B, fun X => Matrix.ext fun i j => ?_⟩
  have t := h X (col j)
  rw [colprod, map_add, map_smul, map_smul] at t
  have s := congrArg (fun T : M => T i 0) t
  fin_cases j <;> simp [B, col, Matrix.mul_apply, Fin.sum_univ_two] at s ⊢ <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_358566.main := by
  intro D
  constructor
  · intro h
    obtain ⟨B, hb⟩ := inner_aux D h
    let A : M := B - (B.trace / 2) • 1
    have ta : A.trace = 0 := by simp [A, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_fin_two]
    have ha (X : M) : D X = A * X - X * A := by
      rw [hb]; simp [A, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    refine ⟨⟨A, ta⟩, ha, ?_⟩
    intro C hc
    apply Subtype.ext
    have ht := C.property
    rw [Matrix.trace_fin_two] at ht ta
    have hzero := (hc (col 0)).symm.trans (ha (col 0))
    have hone := (hc (col 1)).symm.trans (ha (col 1))
    have f := congrArg (fun T : M => T 0 1) hzero
    have g := congrArg (fun T : M => T 1 0) hzero
    have k := congrArg (fun T : M => T 1 0) hone
    simp [col, Matrix.mul_apply, Fin.sum_univ_two] at f g k
    change C.val = A
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;> linarith
  · rintro ⟨A, ha, _⟩ X Y
    rw [ha, ha, ha]; noncomm_ring
