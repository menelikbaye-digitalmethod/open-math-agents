import OMAStatements.S_mo_365300
import Mathlib
open OMA.S_mo_365300
open scoped Manifold ContDiff
theorem OMA.solution : type_of% @OMA.S_mo_365300.main := by
  intro E _ _ H _ I P _ _ _
  constructor
  · intro g
    exact ⟨rfl, fun f hf x => hf (g x), fun f h => rfl⟩
  · let T : Forms I P → Forms I P := fun f => ⟨fun x => f x ^ 3, f.contMDiff.pow 3⟩
    refine ⟨T, ⟨?_, ?_, ?_⟩, ?_⟩
    · ext x
      change (1:ℝ)^3 = 1
      norm_num
    · intro f hf x
      exact pow_ne_zero _ (hf x)
    · intro f h
      ext x
      change (f x * h x)^3 = f x ^ 3 * h x ^ 3
      exact mul_pow _ _ _
    · intro g he
      let x : P := Classical.choice inferInstance
      have hh := congrArg (fun (S : Forms I P → Forms I P) => S (ContMDiffMap.const 2) x) he
      change (2:ℝ)^3 = 2 at hh
      norm_num at hh
