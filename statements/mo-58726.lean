import Mathlib

/-!
# Drawing a graph so that every induced cycle crosses itself

Source: https://mathoverflow.net/questions/58726
Credit: @petepp2

Given a finite graph `G`, can one place its vertices in the plane (straight-line drawing) so that
every induced cycle of length at least `4` has two edges that intersect? We require the drawing
to be in general position (distinct points, no three collinear), since otherwise putting all
vertices on a line makes the question degenerate. Two edges of a cycle count only if they are
non-incident (consecutive edges always share an endpoint).

The poser suspects the answer is negative; we state the positive form of the question.
-/

namespace OMA.S_mo_58726

/-- The cyclic successor of an index in `Fin k`. -/
def nxt {k : ℕ} (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩

/-- `v` lists the vertices of an induced cycle of `G`: distinct vertices, and two of them are
adjacent exactly when they are cyclically consecutive. -/
def IsInducedCycle {V : Type} (G : SimpleGraph V) {k : ℕ} (v : Fin k → V) : Prop :=
  Function.Injective v ∧ ∀ i j : Fin k, (G.Adj (v i) (v j) ↔ (j = nxt i ∨ i = nxt j))

/-- MathOverflow 58726: every finite graph has a general-position straight-line drawing in which
each induced cycle of length at least four has two crossing non-incident edges. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ p : Fin n → EuclideanSpace ℝ (Fin 2),
    Function.Injective p ∧
    (∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({p a, p b, p c} : Set _)) ∧
    ∀ (k : ℕ) (v : Fin k → Fin n), 4 ≤ k → IsInducedCycle G v →
      ∃ i j : Fin k, j ≠ i ∧ j ≠ nxt i ∧ nxt j ≠ i ∧
        (segment ℝ (p (v i)) (p (v (nxt i))) ∩ segment ℝ (p (v j)) (p (v (nxt j)))).Nonempty := by
  sorry

end OMA.S_mo_58726
