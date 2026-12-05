import OMAStatements.S_mo_341476

namespace OMA.R_mo_341476_R1
open OMA.S_mo_341476
open MeasureTheory Filter
open scoped Topology
def H1 : Prop := ∀ f : E → ℂ, test f → (∀ x, Integrable (core f x)) ∧ ∀ n : ℕ, AEStronglyMeasurable (reg n f) volume
def H2 : Prop := ∃ K : NNReal, ∀ f : E → ℂ, test f → ∀ n : ℕ, eLpNorm (reg n f) 4 volume ≤ K*eLpNorm f (4/3) volume
def H3 : Prop := ∀ f : E → ℂ, ∀ x : E, Integrable (core f x) → Tendsto (fun n => reg n f x) atTop (𝓝 (out f x))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_341476.main := by
  rintro h1 ⟨K,hK⟩ h3
  refine ⟨K,?_⟩
  intro f hf
  exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall (hK f hf)) (h1 f hf).2
    (ae_of_all _ fun x => h3 f x ((h1 f hf).1 x))

end OMA.R_mo_341476_R1
