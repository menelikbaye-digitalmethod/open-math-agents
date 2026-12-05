-- Credit: @zhibuzhibu
import OMAStatements.S_mo_83766
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

namespace OMA.Work

open scoped BigOperators

lemma trace_square_two {R : Type*} [CommRing R] [CharP R 2]
    (B : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (B ^ 2) = B 0 0 ^ 2 + B 1 1 ^ 2 := by
  simp only [pow_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  calc
    _ = (B 0 0 * B 0 0 + B 1 1 * B 1 1) +
        (B 0 1 * B 1 0 + B 0 1 * B 1 0) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

lemma square_coeff_one {R : Type*} [CommRing R] [CharP R 2]
    (p : Polynomial R) : (p ^ 2).coeff 1 = 0 := by
  rw [pow_two, Polynomial.mul_coeff_one,
    mul_comm (p.coeff 1) (p.coeff 0), CharTwo.add_self_eq_zero]

lemma trace_square_coeff_one {R : Type*} [CommRing R] [CharP R 2]
    (B : Matrix (Fin 2) (Fin 2) (Polynomial R)) :
    (Matrix.trace (B ^ 2)).coeff 1 = 0 := by
  rw [trace_square_two, Polynomial.coeff_add, square_coeff_one, square_coeff_one,
    zero_add]

noncomputable def witness (R : Type*) [CommRing R] :
    Matrix (Fin 2) (Fin 2) (Polynomial R) :=
  Matrix.diagonal (fun i => if i = 0 then Polynomial.X else 0)

lemma trace_witness {R : Type*} [CommRing R] :
    Matrix.trace (witness R) = Polynomial.X := by
  simp [witness]

lemma witness_not_sum_squares {R : Type*} [CommRing R] [CharP R 2] [Nontrivial R]
    (B : Fin 7 → Matrix (Fin 2) (Fin 2) (Polynomial R)) :
    witness R ≠ ∑ b : Fin 7, B b ^ 2 := by
  intro h
  have hcoeff := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) (Polynomial R) =>
      (Matrix.trace M).coeff 1) h
  have hbad : (1 : R) = 0 := by
    simpa only [trace_witness, Polynomial.coeff_X_one, Matrix.trace_sum,
      Polynomial.finsetSum_coeff, trace_square_coeff_one, Finset.sum_const_zero]
      using hcoeff
  exact one_ne_zero hbad

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83766.main) := by
  rintro ⟨generate, _, hcorrect⟩
  have h := hcorrect 2 2 (by decide) (by decide)
    (Polynomial (ULift (ZMod 2))) (OMA.Work.witness _)
  exact OMA.Work.witness_not_sum_squares _ h
