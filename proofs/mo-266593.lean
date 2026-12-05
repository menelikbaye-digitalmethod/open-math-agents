import OMAStatements.S_mo_266593
import Mathlib
open OMA.S_mo_266593 WeierstrassCurve

theorem OMA.solution : type_of% @OMA.S_mo_266593.main := by
  classical
  let t : R := Polynomial.X
  let W : WeierstrassCurve.Affine R := ⟨0,0,0,1,t^2⟩
  have good : (W.map sp).Δ ≠ 0 := by
    norm_num [W, Affine.map, WeierstrassCurve.map, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, t, sp]
  refine ⟨W,0,t,0,-t, ?_, good, ?_⟩
  · rw [WeierstrassCurve.map_Δ] at good ⊢
    apply (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2
    exact fun h => good (by rw [h, map_zero])
  · have ns {L : Type} [Field L] (f : R →+* L) : (W.map f).Nonsingular (f 0) (f t) ∧ (W.map f).Nonsingular (f 0) (f (-t)) := by
      simp [Affine.nonsingular_iff, Affine.equation_iff, W, Affine.map, WeierstrassCurve.map]
    refine ⟨(ns gen).1,(ns gen).2,(ns sp).1,(ns sp).2, ?_, ?_⟩
    · simp only [ne_eq, Affine.Point.some.injEq, true_and, map_neg, eq_self]
      intro he
      have hh : (2:F) * gen t = 0 := by linear_combination he
      exact (mul_ne_zero (by norm_num) (by simpa [gen,t] using (RatFunc.X_ne_zero (K := K)))) hh
    · simp [Affine.Point.some.injEq, sp, t]
