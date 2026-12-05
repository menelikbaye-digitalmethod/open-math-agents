import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

namespace OMA.S_arxiv_2009_07614

open scoped BigOperators

noncomputable def wedge {V : Type*} [AddCommGroup V] [Module ℚ V] (a b : V) :
    ExteriorAlgebra ℚ V :=
  ExteriorAlgebra.ι ℚ a * ExteriorAlgebra.ι ℚ b

def pair {G V : Type*} [AddCommGroup G] [AddCommGroup V] (g : G → V) (a b : G) : V :=
  g (a + b) + g (a - b)

noncomputable def phi {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℚ V]
    (g : G → V) (x y z : G) : ExteriorAlgebra ℚ V :=
  wedge (pair g z x) (pair g y x) + wedge (pair g y x) (pair g z y) +
    wedge (pair g z y) (pair g z x)

/-- Brunault, Lemma 3.5, in additive notation for the Siegel units and with rational
coefficients. The cancellation works for any even family indexed by a finite abelian group. -/
theorem main : ∀ {G V : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup V] [Module ℚ V]
    (g : G → V), (∀ x, g (-x) = g x) → ∀ (y z : G),
    ∑ x : G, phi g x y z = 0 := by sorry

end OMA.S_arxiv_2009_07614
