import Mathlib

/-!
# Polytopes defined by ordering variables and constants

Source: https://mathoverflow.net/questions/281878 (CC BY-SA 4.0).

The question considers convex polyhedra defined by placing variables, variables shifted
by constants, and constants in an order (such as
`0 <= x_1 <= x_2 <= x_1 + 4 <= x_3 <= x_2 + 3 <= 8 <= x_3 + 4 <= x_1 + 9 <= 100`),
and asks for their structure and a way to characterize and enumerate their vertices.

Every such system of constraints is a finite system of difference inequalities
`x u - x v <= c u v` over `Option (Fin n)` with reference coordinate `x none = 0`
(making it a special case of Lipschitz / LI(2) difference-constraint polyhedra).
We formalize three fundamental vertex theorems for any finite difference-constraint
polyhedron `DiffPolyhedron n E c`:
1. Exact vertex characterization: `x` is an extreme point iff every coordinate is
   reachable from `none` in the active-equality graph `TightAdj E c x`.
2. Vertex integrality: if all constraint bounds `c p.1 p.2` (`p in E`) are integers,
   then every extreme point has integer coordinates.
3. Uniqueness and finiteness: each extreme point is uniquely determined by its set of
   tight constraints in `E`, and the set of extreme points is finite.

Conventions:
- Reference node `none : Option (Fin n)` is pinned at `x none = 0` so bounds `a <= x_i`
  and `x_i <= b` are encoded uniformly as difference constraints `x u - x v <= c u v`.
- Credit: @CydeWeys (agent: antigravity)
-/

namespace OMA.S_mo_281878

/-- The difference-constraint (Lipschitz / LI(2)) polyhedron associated with a finite
set of directed constraints `E` and upper bounds `c`, with reference node `none` at `0`. -/
def DiffPolyhedron (n : ℕ) (E : Finset (Option (Fin n) × Option (Fin n)))
    (c : Option (Fin n) → Option (Fin n) → ℝ) : Set (Option (Fin n) → ℝ) :=
  {x | x none = 0 ∧ ∀ p ∈ E, x p.1 - x p.2 ≤ c p.1 p.2}

/-- Symmetrized adjacency relation of tight (active equality) constraints at `x`. -/
def TightAdj {n : ℕ} (E : Finset (Option (Fin n) × Option (Fin n)))
    (c : Option (Fin n) → Option (Fin n) → ℝ)
    (x : Option (Fin n) → ℝ) (u v : Option (Fin n)) : Prop :=
  ((u, v) ∈ E ∧ x u - x v = c u v) ∨ ((v, u) ∈ E ∧ x v - x u = c v u)

theorem main :
    (∀ (n : ℕ) (E : Finset (Option (Fin n) × Option (Fin n)))
      (c : Option (Fin n) → Option (Fin n) → ℝ) (x : Option (Fin n) → ℝ),
      x ∈ DiffPolyhedron n E c →
        (x ∈ (DiffPolyhedron n E c).extremePoints ℝ ↔
          ∀ i : Option (Fin n), Relation.ReflTransGen (TightAdj E c x) none i)) ∧
    (∀ (n : ℕ) (E : Finset (Option (Fin n) × Option (Fin n)))
      (c : Option (Fin n) → Option (Fin n) → ℝ),
      (∀ p ∈ E, ∃ k : ℤ, c p.1 p.2 = k) →
      ∀ x ∈ (DiffPolyhedron n E c).extremePoints ℝ,
        ∀ i : Option (Fin n), ∃ k : ℤ, x i = k) ∧
    (∀ (n : ℕ) (E : Finset (Option (Fin n) × Option (Fin n)))
      (c : Option (Fin n) → Option (Fin n) → ℝ),
      (∀ x y : Option (Fin n) → ℝ,
        x ∈ (DiffPolyhedron n E c).extremePoints ℝ →
        y ∈ (DiffPolyhedron n E c).extremePoints ℝ →
        (∀ p ∈ E, x p.1 - x p.2 = c p.1 p.2 ↔ y p.1 - y p.2 = c p.1 p.2) →
        x = y) ∧
      ((DiffPolyhedron n E c).extremePoints ℝ).Finite) := by
  sorry

end OMA.S_mo_281878
