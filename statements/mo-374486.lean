import Mathlib

/-!
# Thin indecomposable representations of bound quivers

MathOverflow 374486, https://mathoverflow.net/questions/374486.

A thin representation is in scalar coordinates: the vertex support records the
one-dimensional spaces, and a weight is zero exactly when its arrow map is zero.
Relations for a quotient of the path algebra are linear combinations of parallel
directed paths. For each connected support, fix a root and paths from it to the
other vertices, traversing nonzero arrows in either direction. Each isomorphism
class has a unique representative with transport equal to one on those paths.
For a finite quiver this reduces finiteness to the finiteness of the normalized
solution sets of the path equations, one for each connected vertex and arrow
support.
-/

namespace OMA.S_mo_374486

variable {K V E : Type} [Field K]

inductive Path (s t : E → V) : V → V → Type
  | nil (v : V) : Path s t v v
  | snoc {u : V} (e : E) : Path s t u (s e) → Path s t u (t e)

inductive Walk (s t : E → V) (B : Set E) : V → V → Type
  | nil (v : V) : Walk s t B v v
  | fwd {u : V} (e : E) : e ∈ B → Walk s t B u (s e) → Walk s t B u (t e)
  | rev {u : V} (e : E) : e ∈ B → Walk s t B u (t e) → Walk s t B u (s e)

def pathWeight {s t : E → V} (w : E → K) {u v : V} : Path s t u v → K
  | .nil _ => 1
  | .snoc e p => pathWeight w p * w e

def transport {s t : E → V} {B : Set E} (w : E → K) {u v : V} :
    Walk s t B u v → K
  | .nil _ => 1
  | .fwd e _ p => transport w p * w e
  | .rev e _ p => transport w p * (w e)⁻¹

def Valid (s t : E → V) (A : Set V) (B : Set E)
    (R : ∀ u v : V, Set (Path s t u v →₀ K)) (w : E → K) : Prop :=
  (∀ e, w e ≠ 0 ↔ e ∈ B) ∧
  (∀ e ∈ B, s e ∈ A ∧ t e ∈ A) ∧
  (∀ u ∈ A, ∀ v, ∀ r ∈ R u v, r.sum (fun p c => c * pathWeight w p) = 0)

def Isomorphic (s t : E → V) (w z : E → K) : Prop :=
  ∃ g : V → K, (∀ v, g v ≠ 0) ∧ ∀ e, z e = g (t e) * w e / g (s e)

/-- Each Boolean function constant along the nonzero arrows describes a direct
sum decomposition by partitioning the one-dimensional vertex spaces. A
nonzero representation is indecomposable when every such partition is trivial. -/
def Indecomposable (s t : E → V) (A : Set V) (B : Set E) : Prop :=
  A.Nonempty ∧ ∀ f : V → Bool, (∀ e ∈ B, f (s e) = f (t e)) →
    ∀ u ∈ A, ∀ v ∈ A, f u = f v

theorem main :
    ∀ (K V E : Type) [Field K] (s t : E → V) (A : Set V) (B : Set E)
      (R : ∀ u v : V, Set (Path s t u v →₀ K)) (w : E → K),
      Valid s t A B R w →
      (Indecomposable s t A B ↔ ∃ r : A, ∀ v : A, Nonempty (Walk s t B r v)) ∧
      (∀ (r : A) (p : ∀ v : A, Walk s t B r v), p r = .nil (r : V) →
        ∃! z : E → K, Valid s t A B R z ∧ Isomorphic s t w z ∧
          ∀ v : A, transport z (p v) = 1) := by
  sorry

end OMA.S_mo_374486
