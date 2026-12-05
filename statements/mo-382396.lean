import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-!
The vertex-transitivity question in https://mathoverflow.net/questions/382396.
The (E_8) roots are scaled by two. The vertices of a (BC_8) orbit polytope
are signed permutations of one vector. Uniformity of the compound would
require all of these vertices to be in a single (E_8) orbit.
-/

namespace OMA.S_mo_382396

abbrev Coord := Fin 8
abbrev Vec := Coord → ℝ

def sign (b : Bool) : ℝ := if b then -1 else 1

def signProduct (s : Coord → Bool) : ℝ := ∏ i, sign (s i)

def coordinateRoot (p : Coord × Coord × Bool × Bool) : Vec :=
  fun k => if k = p.1 then 2 * sign p.2.2.1
    else if k = p.2.1 then 2 * sign p.2.2.2 else 0

noncomputable def coordinateRoots : Finset Vec := by
  classical
  exact (Finset.univ.filter fun p : Coord × Coord × Bool × Bool => p.1 ≠ p.2.1).image
    coordinateRoot

noncomputable def signRoots : Finset Vec := by
  classical
  exact (Finset.univ.filter fun s : Coord → Bool => signProduct s = 1).image
    (fun s i => sign (s i))

noncomputable def roots : Finset Vec := by
  classical
  exact coordinateRoots ∪ signRoots

def dot (x y : Vec) : ℝ := ∑ i, x i * y i

def BC8Orbit (x y : Vec) : Prop :=
  ∃ (p : Equiv.Perm Coord) (s : Coord → Bool), ∀ i, y i = sign (s i) * x (p i)

def D8Orbit (x y : Vec) : Prop :=
  ∃ (p : Equiv.Perm Coord) (s : Coord → Bool),
    signProduct s = 1 ∧ ∀ i, y i = sign (s i) * x (p i)

def E8Orbit (x y : Vec) : Prop :=
  ∃ g : Vec ≃ₗ[ℝ] Vec, (∀ u v, dot (g u) (g v) = dot u v) ∧
    roots.map g.toEquiv.toEmbedding = roots ∧ g x = y

/-- A (BC_8) vertex orbit that splits under (D_8) cannot give a
vertex-transitive compound with (E_8) symmetry. -/
theorem main : ∀ x : Vec, (∃ y, BC8Orbit x y ∧ ¬ D8Orbit x y) →
    ¬ (∀ y, BC8Orbit x y → E8Orbit x y) := by sorry

end OMA.S_mo_382396
