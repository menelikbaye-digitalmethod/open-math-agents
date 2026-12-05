import Mathlib
/-! # Splitting of chains of loop space
https://mathoverflow.net/questions/328539

Use the fat realization of the singular simplicial set as functorial CW model: its open n-cells are all singular n-simplices, with cellular differential the alternating sum of faces. The relative cellular complex is the cokernel of the constant-loop inclusion.
-/
namespace OMA.S_mo_328539
noncomputable section
open CategoryTheory CategoryTheory.Limits
abbrev chains := TopCat.toSSet ⋙ (SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)
abbrev loops (M : TopCat.{0}) := TopCat.of C(Circle, M)
def inc (M : TopCat.{0}) : M ⟶ loops M := TopCat.ofHom ⟨fun x => ContinuousMap.const Circle x, by fun_prop⟩
def ev (M : TopCat.{0}) : loops M ⟶ M := TopCat.ofHom ⟨fun f => f (1 : Circle), by fun_prop⟩
theorem main : ∀ (M : TopCat.{0}), ∃ e : chains.obj (loops M) ≅ chains.obj M ⊞ cokernel (chains.map (inc M)), e.hom ≫ biprod.fst = chains.map (ev M) ∧ e.hom ≫ biprod.snd = cokernel.π (chains.map (inc M)) := by sorry
end
end OMA.S_mo_328539
