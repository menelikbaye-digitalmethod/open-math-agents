import OMAStatements.S_mo_125277
import Mathlib

open Polynomial

open OMA.S_mo_125277 in
theorem OMA.solution : type_of% @OMA.S_mo_125277.main := by
  intro n d B _
  let P : Matrix (Fin n) (Fin n) (Polynomial ℂ) := Matrix.of fun i j =>
    C ((Matrix.diagonal d i j : ℝ) : ℂ) + X * C (Complex.I * (B i j : ℂ))
  refine ⟨P.det, P.adjugate, fun t => ?_⟩
  have h : (evalRingHom (t:ℂ)).mapMatrix P = pencil d B t := by
    ext i j
    simp [P, pencil]
  have hd : P.det.eval (t:ℂ) = (pencil d B t).det := by
    rw [← h, ← RingHom.map_det, coe_evalRingHom]
  refine ⟨hd, fun _ i j => ?_⟩
  have ha : (evalRingHom (t:ℂ)).mapMatrix P.adjugate = (pencil d B t).adjugate := by
    rw [RingHom.map_adjugate, h]
  have hij : (P.adjugate i j).eval (t:ℂ) = (pencil d B t).adjugate i j :=
    congrFun (congrFun ha i) j
  rw [hij, hd, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
