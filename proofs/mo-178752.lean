import OMAStatements.S_mo_178752
import Mathlib

open Matrix OMA.S_mo_178752
noncomputable section

private abbrev K := AlgebraicClosure (ZMod 2)
private abbrev M := Matrix (Fin 4) (Fin 4) K
private def x : M := !![0,0,0,1; 0,1,1,0; 0,0,1,0; 0,0,0,0]
private def d : M := !![0,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,0]
private def s : M := !![0,0,1,0; 0,1,0,1; 0,0,1,0; 0,0,0,0]
private def n : M := !![0,0,1,1; 0,0,1,1; 0,0,0,0; 0,0,0,0]
private def p : M := !![1,0,1,0; 0,1,0,1; 0,0,1,0; 0,0,0,1]
private def j : M := !![0,0,0,1; 0,0,1,0; 0,1,0,0; 1,0,0,0]

private theorem charTwo : (1 : K) + 1 = 0 := by
  exact_mod_cast (CharP.cast_eq_zero K 2 : ((2 : ℕ) : K) = 0)

private theorem form_eq : form 2 K = j := by
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

private theorem hx : inLie 2 K x := by
  unfold inLie
  rw [form_eq]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [x, j, Matrix.mul_apply, Fin.sum_univ_four, charTwo]

private theorem hs : toral 2 K s := by
  refine ⟨p, d, ?_, ?_, ?_, ?_⟩
  · unfold sympl
    rw [form_eq]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [p, j, Matrix.mul_apply, Fin.sum_univ_four, charTwo]
  · unfold inLie
    rw [form_eq]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [d, j, Matrix.mul_apply, Fin.sum_univ_four, charTwo]
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [d]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [s, p, d, Matrix.mul_apply, Fin.sum_univ_four, charTwo]

private theorem hn : nilpotentLie 2 K n := by
  refine ⟨1, n, ?_, ?_, ?_, by simp⟩
  · simp [sympl]
  · unfold inLie
    rw [form_eq]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [n, j, Matrix.mul_apply, Fin.sum_univ_four, charTwo]
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [n]

private theorem hsum : x = s + n := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [x, s, n, charTwo]

private theorem xd : x * x = d := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [x, d, Matrix.mul_apply, Fin.sum_univ_four, charTwo]

private theorem field_square_one (a : K) (h : a * a = 1) : a = 1 := by
  have h' : (a + 1) * (a + 1) = 0 := by
    calc
      (a + 1) * (a + 1) = a*a + a*(1+1) + 1 := by ring
      _ = 0 := by simp [h, charTwo]
  rcases mul_eq_zero.mp h' with h0 | h0 <;>
    calc a = (a + 1) + 1 := by rw [add_assoc, charTwo, add_zero]
         _ = 1 := by simp [h0]

private theorem hcentral (g : M) (hg : sympl 2 K g) (hgx : g * x = x * g) :
    g * s = s * g := by
  have hgd : g * d = d * g := by
    rw [← xd, ← mul_assoc, hgx, mul_assoc, hgx, mul_assoc]
  have e (a b : Fin 4) := congrArg (fun t : M => t a b) hgd
  have z01 : g 0 1 = 0 := by simpa [d, Matrix.mul_apply, Fin.sum_univ_four] using e 0 1
  have z02 : g 0 2 = 0 := by simpa [d, Matrix.mul_apply, Fin.sum_univ_four] using e 0 2
  have z10 : g 1 0 = 0 := by simpa [d, Matrix.mul_apply, Fin.sum_univ_four, eq_comm] using e 1 0
  have z13 : g 1 3 = 0 := by simpa [d, Matrix.mul_apply, Fin.sum_univ_four, eq_comm] using e 1 3
  have z20 : g 2 0 = 0 := by simpa [d, Matrix.mul_apply, Fin.sum_univ_four, eq_comm] using e 2 0
  have z23 : g 2 3 = 0 := by simpa [d, Matrix.mul_apply, Fin.sum_univ_four, eq_comm] using e 2 3
  have z31 : g 3 1 = 0 := by simpa [d, Matrix.mul_apply, Fin.sum_univ_four] using e 3 1
  have z32 : g 3 2 = 0 := by simpa [d, Matrix.mul_apply, Fin.sum_univ_four] using e 3 2
  have f (a b : Fin 4) := congrArg (fun t : M => t a b) hgx
  have z30 : g 3 0 = 0 := by simpa [x, Matrix.mul_apply, Fin.sum_univ_four, eq_comm] using f 0 0
  have z21 : g 2 1 = 0 := by
    have hh : g 1 1 + 0 = g 1 1 + g 2 1 := by
      simpa [x, Matrix.mul_apply, Fin.sum_univ_four] using f 1 1
    exact (add_left_cancel hh).symm
  have a03 : g 0 0 = g 3 3 := by simpa [x, Matrix.mul_apply, Fin.sum_univ_four] using f 0 3
  have a12 : g 1 1 = g 2 2 := by
    have hh : g 1 1 + g 1 2 = g 1 2 + g 2 2 := by
      simpa [x, Matrix.mul_apply, Fin.sum_univ_four] using f 1 2
    exact add_right_cancel (hh.trans (add_comm _ _))
  unfold sympl at hg
  rw [form_eq] at hg
  have q (a b : Fin 4) := congrArg (fun t : M => t a b) hg
  have a00 : g 0 0 = 1 := by
    apply field_square_one
    simpa [j, Matrix.mul_apply, Fin.sum_univ_four, z10, z20, z30, ← a03] using q 0 3
  have a11 : g 1 1 = 1 := by
    apply field_square_one
    simpa [j, Matrix.mul_apply, Fin.sum_univ_four, z01, z21, z31, ← a12] using q 1 2
  have a22 : g 2 2 = 1 := a12.symm.trans a11
  have a33 : g 3 3 = 1 := a03.symm.trans a00
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [s, Matrix.mul_apply, Fin.sum_univ_four, z01, z02, z10, z13, z20, z23,
      z31, z32, z30, z21, a00, a11, a22, a33]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178752.main) := by
  intro h
  have he := h K 2 x s n hx hs hn hsum hcentral
  have hh := congrArg (fun t : M => t 0 2) he
  simpa [s, n, Matrix.mul_apply, Fin.sum_univ_four] using hh
end
