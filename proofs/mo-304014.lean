import OMAStatements.S_mo_304014
import Mathlib

open OMA.S_mo_304014

private def e0 : BeilinsonKoszulDual ℂ 1 :=
  ⟨Matrix.of (fun i j => if i = 0 ∧ j = 0 then 1 else 0), by
    intro i j
    constructor
    · intro hji
      simp [Matrix.of_apply]
      intro hi hj
      subst hi hj
      exact absurd hji (lt_irrefl 0)
    · intro hij
      simp only [Matrix.of_apply]
      split_ifs with h
      · obtain ⟨hi, hj⟩ := h
        subst hi hj
        simp only [Nat.sub_self]
        rw [exteriorPiece, pow_zero, Submodule.one_eq_span]
        exact Submodule.mem_span_singleton_self 1
      · exact Submodule.zero_mem _⟩

private lemma e0_mul_e0 : e0 * e0 = e0 := by
  ext i j
  simp [e0, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

private lemma e0_ne_zero : e0 ≠ 0 := by
  intro h
  have := congr_arg (fun M : BeilinsonKoszulDual ℂ 1 => M.1 0 0) h
  simp [e0] at this

private lemma e0_ne_one : e0 ≠ 1 := by
  intro h
  have := congr_arg (fun M : BeilinsonKoszulDual ℂ 1 => M.1 1 1) h
  simp [e0] at this

private lemma e0_mem_deg0 : e0 ∈ beilinsonKoszulDualPiece ℂ 1 0 := by
  intro i j hij
  simp only [Nat.add_zero] at hij
  simp only [e0, Matrix.of_apply]
  split_ifs with h
  · exfalso
    apply hij
    rw [h.1, h.2]
  · rfl

private lemma exteriorPiece_zero (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V] [Module k V]
    (y : ExteriorAlgebra k V) (hy : y ∈ exteriorPiece k V 0) :
    ∃ c : k, y = algebraMap k (ExteriorAlgebra k V) c := by
  rw [exteriorPiece, pow_zero, Submodule.one_eq_span] at hy
  rw [Submodule.mem_span_singleton] at hy
  obtain ⟨c, rfl⟩ := hy
  exact ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩

private lemma exteriorAlgebra_algebraMap_injective (k : Type*) [CommRing k] (V : Type*)
    [AddCommGroup V] [Module k V] :
    Function.Injective (algebraMap k (ExteriorAlgebra k V)) := by
  intro a b hab
  let φ : ExteriorAlgebra k V →ₐ[k] k :=
    ExteriorAlgebra.lift k ⟨0, fun _ => by simp only [LinearMap.zero_apply, mul_zero]⟩
  have h := congr_arg φ hab
  simpa [φ, AlgHom.commutes] using h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304014.main) := by
  intro h
  obtain ⟨e, he⟩ := h 1 le_rfl
  have h0 : e e0 ∈ exteriorPiece ℂ (Fin 2 → ℂ) 0 := he 0 e0 e0_mem_deg0
  obtain ⟨c, hc⟩ := exteriorPiece_zero ℂ (Fin 2 → ℂ) (e e0) h0
  have hidem : e e0 * e e0 = e e0 := by
    rw [← map_mul, e0_mul_e0]
  rw [hc, ← map_mul] at hidem
  have hcc : c * c = c := exteriorAlgebra_algebraMap_injective ℂ (Fin 2 → ℂ) hidem
  have h01 : c = 0 ∨ c = 1 := by
    have : c * (c - 1) = 0 := by linear_combination hcc
    exact eq_zero_or_eq_zero_of_mul_eq_zero this |>.imp id sub_eq_zero.mp
  rcases h01 with rfl | rfl
  · rw [map_zero] at hc
    exact e0_ne_zero (e.injective (hc.trans (map_zero e).symm))
  · rw [map_one] at hc
    exact e0_ne_one (e.injective (hc.trans (map_one e).symm))
