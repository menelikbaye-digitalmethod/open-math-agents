import Mathlib

/-!
# The Jacobson radical of a linear Nakayama algebra as a bimodule

Source: https://mathoverflow.net/questions/361361

Credit: Mare (René Marczinzik)

Question 1: for a Nakayama algebra `A` with a linear quiver corresponding to a Dyck path `D` (via its
Auslander–Reiten quiver), is the number of indecomposable direct summands of the Jacobson radical `J`
of `A`, as an `A`-`A`-bimodule, equal to the number of points where `D` touches the x-axis, the
origin excluded?

Model. For a Dyck path `p` of semilength `s` the quiver is `0 → 1 → ⋯ → s`. The indecomposable
module with composition factors `S_a, …, S_b` (`a ≤ b`) sits at the point `(a + b, b - a)` of the
Auslander–Reiten quiver, and it exists (equivalently, the path from `a` to `b` is nonzero in `A`)
exactly when this point lies on or below `p`. Hence `A` is the algebra with a basis `E (a, b)`
indexed by these nonzero paths, multiplied by concatenation: `E (a, b) * E (b, c) = E (a, c)` when
`(a, c)` is again a nonzero path, and every other product of two basis elements is `0`.
Every linear Nakayama algebra over a field `k` arises in this way, for exactly one Dyck path.

Sub-bimodules of `A` are the `k`-subspaces closed under multiplication by `A` on both sides, and a
decomposition of `J` into indecomposable bimodules is an independent family of nonzero
sub-bimodules, none of which is the direct sum of two nonzero sub-bimodules, with supremum `J`.

Claim: such decompositions exist with exactly as many summands as touch points, and every such
decomposition has that number of summands (so the count is well defined).
-/

namespace OMA.S_mo_361361

universe u v

/-- Height of the Dyck path `p` after its first `x` steps. -/
def height (p : DyckWord) (x : ℕ) : ℤ :=
  ((p.toList.take x).count DyckStep.U : ℤ) - (p.toList.take x).count DyckStep.D

/-- Number of points where `p` touches the x-axis, the origin excluded. -/
def touchPoints (p : DyckWord) : ℕ :=
  ((Finset.range p.toList.length).filter fun x => height p (x + 1) = 0).card

/-- The vertices `0, 1, …, s` of the linear quiver attached to `p`, where `s` is the semilength. -/
abbrev Vertex (p : DyckWord) := Fin (p.semilength + 1)

/-- The path from `a` to `b` is nonzero in the Nakayama algebra of `p`: `a ≤ b` and the
Auslander–Reiten quiver point `(a + b, b - a)` lies on or below `p`. -/
abbrev IsPath (p : DyckWord) (a b : Vertex p) : Prop :=
  a ≤ b ∧ (b : ℤ) - a ≤ height p ((a : ℕ) + b)

/-- The nonzero paths, which index a basis of the Nakayama algebra. -/
abbrev Paths (p : DyckWord) := {q : Vertex p × Vertex p // IsPath p q.1 q.2}

/-- `E` is a basis of `A` by the nonzero paths, and the multiplication of `A` is concatenation of
paths (`0` when the paths do not compose, or compose to a zero path). -/
def IsNakayamaBasis (p : DyckWord) (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A]
    (E : Module.Basis (Paths p) k A) : Prop :=
  ∀ q r : Paths p, E q * E r =
    if h : q.1.2 = r.1.1 ∧ IsPath p q.1.1 r.1.2 then E ⟨(q.1.1, r.1.2), h.2⟩ else 0

/-- A sub-bimodule of `A`: a `k`-subspace closed under multiplication by `A` on both sides. -/
def IsSubBimodule {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]
    (N : Submodule k A) : Prop :=
  ∀ a x : A, x ∈ N → a * x ∈ N ∧ x * a ∈ N

/-- An indecomposable sub-bimodule: nonzero, and not the direct sum of two nonzero sub-bimodules. -/
def IsIndecomposable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]
    (N : Submodule k A) : Prop :=
  N ≠ ⊥ ∧ ∀ P Q : Submodule k A, IsSubBimodule P → IsSubBimodule Q → Disjoint P Q →
    P ⊔ Q = N → P = ⊥ ∨ Q = ⊥

/-- `N` decomposes the Jacobson radical of `A`, as a bimodule, into indecomposable summands. -/
def IsIndecompDecomposition {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A] {m : ℕ}
    (N : Fin m → Submodule k A) : Prop :=
  (∀ i, IsSubBimodule (N i) ∧ IsIndecomposable (N i)) ∧ iSupIndep N ∧
    ⨆ i, N i = (Ring.jacobson A).restrictScalars k

theorem main : ∀ (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] (p : DyckWord)
    (E : Module.Basis (Paths p) k A), IsNakayamaBasis p k A E →
    (∃ N : Fin (touchPoints p) → Submodule k A, IsIndecompDecomposition N) ∧
    ∀ (m : ℕ) (N : Fin m → Submodule k A), IsIndecompDecomposition N → m = touchPoints p := by
  sorry

end OMA.S_mo_361361
