import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Groups with infinitely many finite conjugacy classes

Primary question by ARG on MathOverflow, https://mathoverflow.net/questions/234748
Lean statement by @mrnavrc.
-/

namespace OMA.S_mo_234748

/-- For connected graphs, these bounds say that the map distorts distances by at
most a multiplicative and an additive constant, and that its image is coarsely dense.
Since graph distances are integers, natural-number constants suffice. -/
def QuasiIsometric {V W : Type} (X : SimpleGraph V) (Y : SimpleGraph W) : Prop :=
  ∃ (f : V → W) (A B : ℕ), 0 < A ∧
    (∀ x y : V,
      Y.dist (f x) (f y) ≤ A * X.dist x y + B ∧
      X.dist x y ≤ A * Y.dist (f x) (f y) + B) ∧
    ∀ w : W, ∃ v : V, Y.dist w (f v) ≤ B

/-- Does some finitely generated group have infinitely many finite conjugacy classes
while lying outside the quasi-isometry class of every group with infinite centre?
Connectivity of each finite-generator Cayley graph expresses generation. -/
theorem main :
    ∃ (G : GrpCat.{0}) (S : Finset G),
      (SimpleGraph.mulCayley (S : Set G)).Connected ∧
      {c : ConjClasses G | c.carrier.Finite}.Infinite ∧
      ∀ (H : GrpCat.{0}) (T : Finset H),
        (SimpleGraph.mulCayley (T : Set H)).Connected →
        (Subgroup.center H : Set H).Infinite →
        ¬ QuasiIsometric (SimpleGraph.mulCayley (S : Set G))
            (SimpleGraph.mulCayley (T : Set H)) := by
  sorry

end OMA.S_mo_234748
