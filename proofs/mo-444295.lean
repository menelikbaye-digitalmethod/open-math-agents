import OMAStatements.S_mo_444295
import Mathlib

open OMA.S_mo_444295

private def A : Matrix (Fin 3) (Fin 6) ℤ := !![1,0,0,1,1,-1; 0,1,0,1,1,0; 0,0,1,0,-1,1]
private def c : Fin 9 ↪ Fin 36 := ⟨![22,19,2,6,1,26,12,31,34], by decide +kernel⟩
private def L : Matrix (Fin 9) (Fin 9) ℤ :=
  !![1,0,0,0,0,0,0,0,0; 1,1,0,0,0,0,0,0,0; -1,0,1,0,0,0,0,0,0; 1,0,0,1,0,0,0,0,0; 1,1,0,0,-1,0,0,0,0;
     -1,0,0,0,0,1,0,0,0; 0,0,0,0,0,0,1,0,0; 0,0,0,0,0,0,0,1,0; 0,0,0,0,0,-1,0,0,-2]
private def U : Matrix (Fin 9) (Fin 9) ℤ :=
  !![1,0,0,0,0,0,0,0,-1; 0,1,0,0,1,0,0,-1,0; 0,0,1,0,0,1,0,0,0; 0,0,0,1,0,0,0,0,1; 0,0,0,0,1,0,0,-1,-1;
     0,0,0,0,0,1,0,0,-1; 0,0,0,0,0,0,1,0,1; 0,0,0,0,0,0,0,1,1; 0,0,0,0,0,0,0,0,1]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444295.main) := by
  intro h
  have hm : ∀ i j k : Fin 6, smallDet (A 0 i * A 1 j * A 2 k - A 0 i * A 1 k * A 2 j - A 0 j * A 1 i * A 2 k +
      A 0 j * A 1 k * A 2 i + A 0 k * A 1 i * A 2 j - A 0 k * A 1 j * A 2 i) := by unfold smallDet; decide +kernel
  have h1 := h 3 6 (by decide) A (fun e => Matrix.det_fin_three (A.submatrix id e) ▸ hm (e 0) (e 1) (e 2)) c
  rw [show (tensorSquare A).submatrix id c = L * U by decide +kernel, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular L (by decide +kernel), Matrix.det_of_isUpperTriangular (M := U) (by decide +kernel)] at h1
  revert h1; unfold smallDet; decide +kernel
