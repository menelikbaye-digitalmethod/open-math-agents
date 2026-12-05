import Mathlib

/-!
# OEIS A331499: arch configurations by the size of their parent arch configuration

Source: https://oeis.org/A331499
Credit: Sudharsan Rajendiran

T(n,k) is the number of nonintersecting arch configurations with n arches on a horizontal axis whose
parent arch configuration has k arches. The parent is obtained by repeatedly joining the start of the
first exterior arch with the end of the last exterior arch (removing one arch) until exactly one
exterior arch remains. The entry conjectures `T(n, n-2) = A000108(n-2) + A000108(n-3)`; this holds as
listed for all rows n ≥ 3 of the data, and we state it for all n ≥ 3 (A000108 = `catalan`).

Conventions: an arch configuration with n arches is a Dyck word of length 2n, a `List Bool` with
`true` for the start and `false` for the end of an arch. One reduction step rewrites
`[true] ++ u ++ [false] ++ v ++ [true] ++ x ++ [false]` (first exterior arch enclosing `u`, last
exterior arch enclosing `x`, the exterior arches `v` in between; `u`, `v`, `x` Dyck words) into
`u ++ [true] ++ v ++ [false] ++ x`: joining the start of the first arch with the end of the last one
leaves one arch from the end of the first arch to the start of the last arch. The step applies
exactly when there are at least two exterior arches and is then uniquely determined; T(n,k) counts
the Dyck words of length 2n that reduce (in zero or more steps) to a Dyck word of length 2k with a
single exterior arch. This reproduces rows 1 to 9 of the data.
-/

namespace OMA.S_oeis_a331499

/-- Dyck words (balanced arch configurations) as lists of booleans. -/
def IsDyck (l : List Bool) : Prop :=
  l.count true = l.count false ∧ ∀ i, (l.take i).count false ≤ (l.take i).count true

/-- One reduction step: join the start of the first exterior arch with the end of the last one. -/
def Step (w w' : List Bool) : Prop :=
  ∃ u v x, IsDyck u ∧ IsDyck v ∧ IsDyck x ∧
    w = [true] ++ u ++ [false] ++ v ++ [true] ++ x ++ [false] ∧
    w' = u ++ [true] ++ v ++ [false] ++ x

/-- An arch configuration with exactly one exterior arch. -/
def OneExterior (p : List Bool) : Prop :=
  ∃ q, IsDyck q ∧ p = [true] ++ q ++ [false]

/-- T(n,k): the number of arch configurations with n arches whose parent has k arches. -/
noncomputable def T (n k : ℕ) : ℕ :=
  {w : List Bool | w.length = 2 * n ∧ IsDyck w ∧
    ∃ p, Relation.ReflTransGen Step w p ∧ OneExterior p ∧ p.length = 2 * k}.ncard

theorem main : ∀ n : ℕ, 3 ≤ n → T n (n - 2) = catalan (n - 2) + catalan (n - 3) := by sorry

end OMA.S_oeis_a331499
