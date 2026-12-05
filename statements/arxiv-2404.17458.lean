import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace OMA.S_arxiv_2404_17458

open scoped BigOperators

/-- The coefficient of an edge in the logarithmic shear: in each oriented
incident face take the preceding edge minus the following edge. -/
def shear {F E : Type*} (edge : F × Fin 3 ≃ E × Bool) (a : E → ℝ) (e : E) : ℝ :=
  ∑ side : Bool,
    let p := edge.symm (e, side)
    a (edge (p.1, p.2 + 2)).1 - a (edge (p.1, p.2 + 1)).1

def faceForm {F E : Type*} [Fintype F] (edge : F × Fin 3 ≃ E × Bool)
    (a b : E → ℝ) : ℝ :=
  -2 * ∑ f : F, ∑ j : Fin 3,
    a (edge (f, j)).1 * (b (edge (f, j + 1)).1 - b (edge (f, j + 2)).1)

/-- Lam, Corollary 3.2. The incidence equivalence indexes the two occurrences
of each edge among the oriented faces of the triangulation. -/
theorem main : ∀ {F E : Type*} [Fintype F] [Fintype E]
    (edge : F × Fin 3 ≃ E × Bool) (a b : E → ℝ),
    faceForm edge a b = 2 * ∑ e : E, a e * shear edge b e ∧
    faceForm edge a b = -2 * ∑ e : E, b e * shear edge a e := by
  sorry

end OMA.S_arxiv_2404_17458
