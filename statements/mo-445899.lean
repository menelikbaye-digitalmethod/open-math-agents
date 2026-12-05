import Mathlib
/-! # Complexity of finding solutions of trapdoored polynomial?
Source: https://mathoverflow.net/questions/445899

A reduction from 3-CNF satisfiability, also with an arbitrary number `N` of
explicit, distinct old solutions at each fixed public `y`. Use `N = 0` for
the first question. The public polynomial is explicitly constructed from the formula and `N`, not from a satisfying assignment. In the expanded monomial representation the construction is polynomial in the formula size and `N` (which also bounds the size of the list supplied in the second question). On satisfiable instances a satisfying assignment gives a trapdoor of the required shape whose common linear zero is a new point. Thus a polynomial-time new-root search on the promised yes instances, with or without the old points, would decide 3-SAT by running it for its polynomial bound and checking its output. This is worst-case, conditional hardness, not an average-case signature security claim. -/
namespace OMA.S_mo_445899
open MvPolynomial

def Satisfies {n k : ℕ} (clauses : Fin k → Fin 3 → Fin n × Bool) (a : Fin n → Bool) : Prop := ∀ j, ∃ r, a (clauses j r).1 = (clauses j r).2
abbrev Vars (n : ℕ) := Option (Fin n)
def encode {n : ℕ} (a : Fin n → Bool) : Vars n → ℚ | none => 0 | some i => if a i then 1 else 0
def oldPoint {n : ℕ} (j : ℕ) : Vars n → ℚ | none => (j : ℚ) + 1 | some _ => 0
noncomputable def publicPoly {n k : ℕ} (clauses : Fin k → Fin 3 → Fin n × Bool) (N : ℕ) : MvPolynomial (Vars n) ℚ :=
  let z : MvPolynomial (Vars n) ℚ := X none
  let v : Fin n → MvPolynomial (Vars n) ℚ := fun i => X (some i)
  let lit := fun l : Fin n × Bool => if l.2 then 1 - v l.1 else v l.1
  (z^2 + (∑ i, (v i * (v i - 1))^2) + (∑ j, (∏ r, lit (clauses j r))^2)) *
    ((∏ j ∈ Finset.range N, (z - C ((j : ℚ) + 1)))^2 + ∑ i, (v i)^2)

theorem main :
    ∀ (n k N m : ℕ) (clauses : Fin k → Fin 3 → Fin n × Bool),
    let F : MvPolynomial (Vars n ⊕ Fin m) ℚ := rename Sum.inl (publicPoly clauses N)
    (Function.Injective (oldPoint (n := n))) ∧
    (∀ (y : Fin m → ℚ) (x : Vars n → ℚ), eval (Sum.elim x y) F = 0 ↔ (∃ a, Satisfies clauses a ∧ x = encode a) ∨ ∃ j < N, x = oldPoint j) ∧
    (∀ (y : Fin m → ℚ), (∃ x : Vars n → ℚ, eval (Sum.elim x y) F = 0 ∧ ∀ j < N, x ≠ oldPoint j) ↔ ∃ a, Satisfies clauses a) ∧
    (∀ a, Satisfies clauses a → ∃ g : Vars n → MvPolynomial (Vars n ⊕ Fin m) ℚ, F = ∑ i, g i * (X (Sum.inl i) + C (-(encode a i))) ∧ ∀ (y : Fin m → ℚ) (x : Vars n → ℚ), (∀ i, eval (Sum.elim x y) (X (Sum.inl i) + C (-(encode a i))) = 0) ↔ x = encode a) := by sorry
end OMA.S_mo_445899
