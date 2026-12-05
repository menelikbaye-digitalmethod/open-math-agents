import Mathlib

/-!
# Question about the regular representation of a compact group

Source: https://mathoverflow.net/questions/339538
Credit: @Aryan-Poonacha

Constantin K asks for the continuous self-adjoint convolution idempotent
whose range is the cyclic finite-dimensional subrepresentation, and for
its squared L² norm. I use probability Haar measure. The integral defining
convolution takes values in continuous functions, so evaluation at x yields
the integral of h(y) f(y⁻¹x). There are no other asks. The source had no
accepted answer on 2026-11-29. Cowling, Haagerup and Howe stated the claim
in 1988. Venkataramana pointed to David Speyer's related answer on
2019-08-31. Only the Lean formalization is this submission's own.
-/

namespace OMA.S_mo_339538
open MeasureTheory MeasureTheory.Measure Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

noncomputable abbrev H := Lp ℂ 2 μ

noncomputable def translate (g : G) : H μ →ₗᵢ[ℂ] H μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => g⁻¹ * x) (measurePreserving_mul_left μ g⁻¹)

noncomputable def cyclic (v : H μ) : Submodule ℂ (H μ) :=
  Submodule.span ℂ (range fun g : G => translate μ g v)

noncomputable def leftC (g : G) (f : C(G,ℂ)) : C(G,ℂ) :=
  ⟨fun x => f (g⁻¹ * x), f.continuous.comp (continuous_const.mul continuous_id)⟩

noncomputable def conv (h f : C(G,ℂ)) : C(G,ℂ) :=
  ∫ y, h y • leftC y f ∂μ

def kernelFor (V : Submodule ℂ (H μ)) (f : C(G,ℂ)) : Prop :=
  conv μ f f = f ∧ (∀ x, f x = star (f x⁻¹)) ∧
  ∀ w : H μ, w ∈ V ↔ ∃ h : C(G,ℂ), ContinuousMap.toLp 2 μ ℂ (conv μ h f) = w

theorem main : ∀ (v : H μ) [FiniteDimensional ℂ (cyclic μ v)],
    ∃ f : C(G,ℂ), kernelFor μ (cyclic μ v) f ∧
      (∀ h : C(G,ℂ), kernelFor μ (cyclic μ v) h → h = f) ∧
      (Module.finrank ℂ (cyclic μ v) : ℝ) = ‖ContinuousMap.toLp 2 μ ℂ f‖ ^ 2 := by
  sorry

end OMA.S_mo_339538
