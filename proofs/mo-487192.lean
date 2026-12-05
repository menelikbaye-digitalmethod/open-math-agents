import OMAStatements.S_mo_487192
import Mathlib

-- Independent compression of our previously archived counterexample (not Lean-checked).
-- Cornelius Lytollis (@con123-gif), assisted by ChatGPT.
-- Source: Mare, MathOverflow 487192; Steinberg's comments concern positive real cases.
-- Existing first-solver and improvement credit preserved.
noncomputable section
open OMA.S_mo_487192
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487192.main) := by
  intro h
  let N : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 1; 1, -Complex.I]
  let A := 1 + N
  have hs : N * N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [N, Matrix.mul_apply, Fin.sum_univ_succ]
  have ht : N.transpose = N := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hA : A.transpose = A := by simp [A, ht]
  let R := jointCentralizer ℂ A
  letI : IsSemisimpleRing R := h.2.2 ℂ 2 (by decide) A
    (IsNilpotent.isUnit_one_add ⟨2, by simpa only [pow_two] using hs⟩)
  let x : R := ⟨N, by
    apply (Subalgebra.mem_centralizer_iff ℂ).mpr
    intro g hg
    have hgA : g = A := by simpa [hA] using hg
    subst g
    dsimp [A]
    noncomm_ring⟩
  have hsq : x * x = 0 := Subtype.ext hs
  have hc (t : R) : x * t = t * x := by
    apply Subtype.ext
    have hx := (Subalgebra.mem_centralizer_iff ℂ).mp t.property A (by simp)
    change A * (t : Matrix (Fin 2) (Fin 2) ℂ) = (t : Matrix (Fin 2) (Fin 2) ℂ) * A at hx
    change N * (t : Matrix (Fin 2) (Fin 2) ℂ) = (t : Matrix (Fin 2) (Fin 2) ℂ) * N
    simpa only [A, add_mul, mul_add, one_mul, mul_one, add_left_cancel_iff] using hx
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent
    (Ideal.span ({x} : Set R))
  have hem : e ∈ Ideal.span ({x} : Set R) := by
    rw [hI]
    exact Ideal.mem_span_singleton_self e
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hem
  have he0 : e * e = 0 := by
    rw [← ht, ← pow_two, (show Commute t x from (hc t).symm).mul_pow, pow_two x, hsq, mul_zero]
  have hx : x ∈ Ideal.span ({x} : Set R) := Ideal.mem_span_singleton_self x
  rw [hI, (show e * e = e from he).symm.trans he0] at hx
  have hx0 : x = 0 := by simpa using hx
  have hn : N = 0 := congrArg (fun y : R => (y : Matrix (Fin 2) (Fin 2) ℂ)) hx0
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hn
  norm_num [N] at h01
