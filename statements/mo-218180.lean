import Mathlib

/-!
# Exponential vertex-query lower bound for convex minimization on a cube

Source: https://mathoverflow.net/questions/218180
Credit: @marcusbuffett
-/

namespace OMA.S_mo_218180

def vertex {n : ℕ} (v : Fin n → Bool) : Fin n → ℝ :=
  fun i => if v i then 1 else -1

noncomputable def objective {n : ℕ} (v : Fin n → Bool) (x : Fin n → ℝ) : ℝ :=
  ‖x - vertex v‖

/-- On this family each vertex query reports either a hit (value zero) or a
miss (value two). A deterministic adaptive algorithm is a binary query tree. -/
inductive QueryTree (V : Type)
  | answer (v : V)
  | query (v : V) (hit miss : QueryTree V)

def QueryTree.run {V : Type} [DecidableEq V] (hidden : V) : QueryTree V → V
  | .answer v => v
  | .query v hit miss => if v = hidden then hit.run hidden else miss.run hidden

def QueryTree.misses {V : Type} : QueryTree V → List V × V
  | .answer v => ([], v)
  | .query v _ miss => (v :: miss.misses.1, miss.misses.2)

theorem main : ∀ n : ℕ,
    (∀ v : Fin n → Bool, ConvexOn ℝ Set.univ (objective v) ∧
      ∀ w, objective v (vertex w) = if w = v then 0 else 2) ∧
    (∀ t : QueryTree (Fin n → Bool), (∀ v, t.run v = v) →
      2^n - 1 ≤ t.misses.1.length) := by
  sorry

end OMA.S_mo_218180
