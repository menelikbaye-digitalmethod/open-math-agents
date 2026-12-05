import OMAStatements.S_mo_216251
import Mathlib

open OMA.S_mo_216251

private lemma AddTerm.eval_eq_affine {m : ℕ}
    (t : AddTerm m) (x : Fin m → ℤ) :
    t.eval x = t.constant + ∑ j, t.coeffs j * x j := by
  induction t with
  | atom i =>
      simp [AddTerm.eval, AddTerm.constant, AddTerm.coeffs]
  | integer z =>
      simp [AddTerm.eval, AddTerm.constant, AddTerm.coeffs]
  | plus u v hu hv =>
      simp only [AddTerm.eval, AddTerm.constant, AddTerm.coeffs, hu, hv]
      simp only [add_mul, Finset.sum_add_distrib]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_216251.main := by
  intro n m s hn F G
  refine ⟨(fun i => (F i).constant), (fun i => (G i).constant),
    (fun i => (F i).coeffs), (fun i => (G i).coeffs), ?_, ?_⟩
  · intro x
    simp_rw [AddTerm.eval_eq_affine]
  · simp_rw [AddTerm.eval_eq_affine]
