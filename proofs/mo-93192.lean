import OMAStatements.S_mo_93192
import Mathlib

open Filter Set
open scoped Topology

namespace OMA.S_mo_93192

private lemma hasDirectionalDerivative_pi_iff
    {E ι : Type} [AddCommGroup E] [Module ℝ E]
    (U : Set E) (f : E → ι → ℝ) (df : E × E → ι → ℝ) :
    HasDirectionalDerivative U f df ↔
      ∀ i : ι, HasDirectionalDerivative U (fun x => f x i) (fun p => df p i) := by
  unfold HasDirectionalDerivative
  constructor
  · intro h i x hx v
    have h1 := (tendsto_pi_nhds.1 (h x hx v)) i
    simpa [Pi.smul_apply, Pi.sub_apply] using h1
  · intro h x hx v
    rw [tendsto_pi_nhds]
    intro i
    simpa [Pi.smul_apply, Pi.sub_apply] using h i x hx v

private lemma bastiani_pi_iff :
    ∀ (k : ℕ) {E ι : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      (U : Set E) (f : E → ι → ℝ),
      Bastiani k U f ↔ ∀ i : ι, Bastiani k U (fun x => f x i) := by
  intro k
  induction k with
  | zero =>
    intro E ι _ _ _ U f
    exact continuousOn_pi
  | succ k ih =>
    intro E ι _ _ _ U f
    simp only [Bastiani]
    constructor
    · rintro ⟨hcont, df, hdf, hbk⟩ i
      refine ⟨(continuousOn_pi.1 hcont) i, fun p => df p i,
        (hasDirectionalDerivative_pi_iff U f df).1 hdf i,
        (ih (Prod.fst ⁻¹' U) df).1 hbk i⟩
    · intro hall
      refine ⟨continuousOn_pi.2 fun i => (hall i).1, ?_⟩
      let df : E × E → ι → ℝ := fun p i => Classical.choose (hall i).2 p
      refine ⟨df, ?_, ?_⟩
      · rw [hasDirectionalDerivative_pi_iff]
        intro i
        exact (Classical.choose_spec (hall i).2).1
      · rw [ih (Prod.fst ⁻¹' U) df]
        intro i
        exact (Classical.choose_spec (hall i).2).2

private theorem main_proof :
    ∀ (E ι : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
      (U : Set E) (_ : IsOpen U) (f : E → ι → ℝ),
      (∀ k : ℕ, Bastiani k U f) ↔
        ∀ i : ι, ∀ k : ℕ, Bastiani k U (fun x => f x i) := by
  intro E ι _ _ _ _ _ _ U _ f
  constructor
  · intro h i k
    exact (bastiani_pi_iff k U f).1 (h k) i
  · intro h k
    exact (bastiani_pi_iff k U f).2 fun i => h i k

end OMA.S_mo_93192

theorem OMA.solution : type_of% @OMA.S_mo_93192.main := OMA.S_mo_93192.main_proof
