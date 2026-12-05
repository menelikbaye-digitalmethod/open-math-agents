import Mathlib

/-! # Weights of finite abelian group actions on submanifolds/subvarieties
Source: https://mathoverflow.net/questions/391836

Use homogeneous eigencoordinates adapted to the fixed line. Its coordinate has
character `a`, and the remaining coordinates have characters `b i`. In the
projective chart obtained by dividing by the line coordinate the action is `chartAct`.
`j` is the local parametrization of the invariant smooth locus, centered at the
fixed point, and `s` is the action in its intrinsic coordinates. Only their
germs are needed. The bound counts ambient directions with the specified weight.
-/
namespace OMA.S_mo_391836

open Filter Topology

noncomputable def chartAct {G I : Type*} [CommGroup G] [Fintype I]
    (a : G →* ℂˣ) (b : I → G →* ℂˣ) (g : G) : (I → ℂ) →L[ℂ] (I → ℂ) :=
  ContinuousLinearMap.pi fun i => ((b i g : ℂ) / (a g : ℂ)) • ContinuousLinearMap.proj i

def weightSpace {G E : Type*} [CommGroup G] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : G → E →L[ℂ] E) (χ : G →* ℂˣ) : Submodule ℂ E where
  carrier := {v | ∀ g, D g v = (χ g : ℂ) • v}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy g; rw [map_add, hx g, hy g, smul_add]
  smul_mem' := by intro c x hx g; rw [map_smul, hx g, smul_comm]

theorem main : ∀ {G I E : Type*} [CommGroup G] [Finite G] [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (a : G →* ℂˣ) (b : I → G →* ℂˣ) (χ : G →* ℂˣ)
    (j : E → I → ℂ) (J : E →L[ℂ] (I → ℂ)) (hj₀ : j 0 = 0)
    (hj : HasFDerivAt j J 0) (himm : Function.Injective J)
    (s : G → E → E) (D : G → E →L[ℂ] E) (hs₀ : ∀ g, s g 0 = 0)
    (hs : ∀ g, HasFDerivAt (s g) (D g) 0)
    (hinv : ∀ g, (j ∘ s g) =ᶠ[𝓝 0] (chartAct a b g ∘ j)),
    Module.finrank ℂ (weightSpace D χ) ≤ Nat.card {i : I // b i = χ * a} := by sorry

end OMA.S_mo_391836
