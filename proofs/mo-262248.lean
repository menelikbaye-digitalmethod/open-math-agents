import OMAStatements.S_mo_262248
import Mathlib

open OMA.S_mo_262248

noncomputable section

private def diagonalPoint (t : ℂ) (ij : Fin 2 × Fin 2) : ℂ :=
  if ij.1 = ij.2 then t else 0

private def ev (t : ℂ) : P →+* ℂ :=
  MvPolynomial.eval₂Hom (RingHom.id ℂ) (diagonalPoint t)

private theorem ev_relations (t : ℂ) (ht : t * t = 1) :
    Ideal.span relations ≤ RingHom.ker (ev t) := by
  apply Ideal.span_le.mpr
  intro p hp
  rw [relations, Set.mem_insert_iff, Set.mem_range] at hp
  change ev t p = 0
  rcases hp with rfl | ⟨⟨i,j⟩, rfl⟩
  · simp [Matrix.det_fin_two, U, ev, diagonalPoint, ht]
  · fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, U, J, ev, diagonalPoint, ht]

private abbrev q : P →+* coordinateRing := Ideal.Quotient.mk _

private theorem eval_q_zero {p : P} {t : ℂ} (ht : t * t = 1)
    (hp : q p = 0) : ev t p = 0 :=
  ev_relations t ht (Ideal.Quotient.eq_zero_iff_mem.mp hp)

theorem OMA.solution : type_of% @OMA.S_mo_262248.main := by
  intro h
  letI : IsDomain coordinateRing := h
  have hre : U 0 0 * U 0 0 - 1 ∈ Ideal.span relations := by
    apply Ideal.subset_span
    apply Set.mem_insert_of_mem
    refine ⟨(0,0), ?_⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two, J]
  have hz : q (U 0 0 - 1) * q (U 0 0 + 1) = 0 := by
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    convert hre using 1 <;> ring
  rcases eq_zero_or_eq_zero_of_mul_eq_zero hz with h₁ | h₂
  · have he := eval_q_zero (t := -1) (by norm_num) h₁
    norm_num [ev, U, diagonalPoint] at he
  · have he := eval_q_zero (t := 1) (by norm_num) h₂
    norm_num [ev, U, diagonalPoint] at he

end
