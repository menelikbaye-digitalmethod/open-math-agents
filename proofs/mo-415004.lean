import OMAStatements.S_mo_415004
import Mathlib

namespace MO415004

open BoundedContinuousFunction

abbrev E := ℕ →ᵇ ℂ

noncomputable def e (j : ℕ) : E :=
  ofNormedAddCommGroupDiscrete (fun n => if n = j then (1 : ℂ) else 0) 1
    (fun n => by split_ifs <;> simp)

@[simp] lemma e_apply (j n : ℕ) : e j n = if n = j then 1 else 0 := rfl

noncomputable def T (k : ℕ) : E →L[ℂ] E := 1 + (evalCLM ℂ k).smulRight (e 0)

lemma T_apply (k : ℕ) (x : E) : T k x = x + x k • e 0 := by
  simp [T]

lemma T_inj (k : ℕ) : Function.Injective (T (k + 1)) := by
  intro x y hxy
  rw [T_apply, T_apply] at hxy
  have hk : x (k + 1) = y (k + 1) := by
    have := congrArg (fun f : E => f (k + 1)) hxy
    simpa using this
  rw [hk] at hxy
  exact add_right_cancel hxy

noncomputable def L : (E →L[ℂ] E) →ₗ[ℂ] (ℕ → ℂ) where
  toFun A := fun j => A (e (j + 1)) 0
  map_add' A B := by ext j; simp
  map_smul' c A := by ext j; simp

lemma L_T (k : ℕ) : L (T (k + 1)) = fun j => if j = k then (1 : ℂ) else 0 := by
  ext j
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, T_apply]
  simp
  split_ifs <;> simp_all

lemma li : LinearIndependent ℂ (fun k : ℕ => T (k + 1)) := by
  apply LinearIndependent.of_comp L
  rw [linearIndependent_iff']
  intro s g hg i hi
  have := congrFun hg i
  simp only [Function.comp_apply, L_T, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at this
  simpa [hi] using this

theorem disproof : ¬ (type_of% @OMA.S_mo_415004.main) := by
  intro h
  obtain ⟨W, hW, hS⟩ := h E (Set.range fun k : ℕ => T (k + 1))
    (by rintro _ ⟨k, rfl⟩; exact T_inj k)
    (fun x => ⟨Submodule.span ℂ {x, e 0},
      FiniteDimensional.span_of_finite ℂ (Set.toFinite _), by
        rintro _ ⟨k, rfl⟩
        rw [T_apply]
        exact Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩)
  let f : ℕ → W := fun k => ⟨T (k + 1), hS ⟨k, rfl⟩⟩
  have hf : LinearIndependent ℂ f := LinearIndependent.of_comp W.subtype li
  have : Finite ℕ := hf.finite
  exact not_finite ℕ

end MO415004

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415004.main) := MO415004.disproof
