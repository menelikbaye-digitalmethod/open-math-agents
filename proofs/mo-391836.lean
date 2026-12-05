import OMAStatements.S_mo_391836
import Mathlib

open OMA.S_mo_391836

theorem OMA.solution : type_of% @OMA.S_mo_391836.main := by
  intro G I E _ _ _ _ _ _ a b χ j J hj₀ hj himm s D hs₀ hs hinv
  classical
  have heq (g : G) : J.comp (D g) = (chartAct a b g).comp J := by
    have hj' : HasFDerivAt j J (s g 0) := by simpa [hs₀] using hj
    exact (hj'.comp 0 (hs g)).unique (((chartAct a b g).hasFDerivAt.comp 0 hj).congr_of_eventuallyEq (hinv g))
  have supp (x : weightSpace D χ) (i : I) (h : J x i ≠ 0) : b i = χ * a := by
    ext g
    have he := congrArg (fun f : E →L[ℂ] (I → ℂ) => f x i) (heq g)
    change J (D g x) i = ((b i g : ℂ) / (a g : ℂ)) * J x i at he
    rw [x.property g, map_smul] at he
    change (χ g : ℂ) * J x i = _ at he
    have hc := mul_right_cancel₀ h he
    exact (div_eq_iff (Units.ne_zero (a g))).mp hc.symm
  let F : weightSpace D χ →ₗ[ℂ] ({i : I // b i = χ * a} → ℂ) :=
    LinearMap.pi fun i => ((LinearMap.proj i.val).comp J.toLinearMap).comp (weightSpace D χ).subtype
  have hi : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    apply himm
    funext i
    by_cases h : b i = χ * a
    · exact congrFun hxy ⟨i,h⟩
    · rw [not_not.mp (mt (supp x i) h), not_not.mp (mt (supp y i) h)]
  simpa [F, Nat.card_eq_fintype_card] using LinearMap.finrank_le_finrank_of_injective hi
