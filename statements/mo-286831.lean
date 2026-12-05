import Mathlib

namespace OMA.S_mo_286831

/-- A triple (a,b,c) presents the relation ab = c. -/
abbrev Rule := ℕ × ℕ × ℕ

/-- A rule determines its output from its ordered pair of inputs, and
its ordered pair of inputs from its output. -/
def IsTreeLike (n : ℕ) (rules : List Rule) : Prop :=
  0 < n ∧
    (∀ r ∈ rules, r.1 < n ∧ r.2.1 < n ∧ r.2.2 < n) ∧
    ∀ r ∈ rules, ∀ s ∈ rules,
      (r.2.2 = s.2.2 ↔ r.1 = s.1 ∧ r.2.1 = s.2.1)

def relation {n : ℕ} (rules : List Rule) (u v : FreeSemigroup (Fin n)) : Prop :=
  ∃ a b c : Fin n, (a.val, b.val, c.val) ∈ rules ∧
    u = FreeSemigroup.of a * FreeSemigroup.of b ∧ v = FreeSemigroup.of c

/-- A nonempty word represents an idempotent exactly when its square is
congruent to the word under the defining relations. -/
def HasIdempotent (n : ℕ) (rules : List Rule) : Prop :=
  ∃ u : FreeSemigroup (Fin n), conGen (relation rules) (u * u) u

/-- MathOverflow 286831. Is idempotent existence decidable uniformly in a
finite tree-like semigroup presentation? -/
theorem main :
    ∃ decideIdempotent : ℕ × List Rule → Bool, Computable decideIdempotent ∧
      ∀ (n : ℕ) (rules : List Rule), IsTreeLike n rules →
        (decideIdempotent (n, rules) = true ↔ HasIdempotent n rules) := by
  sorry

end OMA.S_mo_286831
