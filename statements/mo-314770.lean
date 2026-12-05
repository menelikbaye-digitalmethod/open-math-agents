import Mathlib

/-!
# Pullback along path evaluation `ev_0 : B^I → B` and local connectedness

Source: https://mathoverflow.net/questions/314770
Credit: Arrow

For a topological space `B`, let `B^I = C([0, 1], B)` denote the path space endowed with
the compact-open topology and `ev_0 : B^I → B` the evaluation-at-zero map `γ ↦ γ 0`.
MathOverflow 314770 asks for which spaces `B` the pullback functor
`Over.pullback (ev_0) : Over B ⥤ Over (B^I)` in `TopCat` has a right adjoint (i.e. is a
left adjoint), and in particular whether local connectedness of `B` is sufficient.
-/

namespace OMA.S_mo_314770

open CategoryTheory

/-- The path space `B^I = C([0, 1], B)` with the compact-open topology, as an object of `TopCat`. -/
def pathSpace (B : TopCat.{0}) : TopCat.{0} :=
  TopCat.of C(unitInterval, B)

/-- Evaluation of paths at `0 ∈ [0, 1]` as a morphism `ev_0 : B^I ⟶ B` in `TopCat`. -/
def ev0 (B : TopCat.{0}) : pathSpace B ⟶ B :=
  TopCat.ofHom ⟨fun f => f 0, continuous_eval_const (0 : unitInterval)⟩

theorem main :
    ∀ B : TopCat.{0}, LocallyConnectedSpace B →
      Functor.IsLeftAdjoint (Over.pullback (ev0 B)) := by
  sorry

end OMA.S_mo_314770
