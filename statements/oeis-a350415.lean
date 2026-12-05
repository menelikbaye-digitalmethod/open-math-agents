import Mathlib

/-!
# OEIS A350415: acyclic digraphs on n unlabeled nodes with a global source

Source: https://oeis.org/A350415
Credit: @max-otc

Conjecture (Kotesovec): a(n) ~ 2^(n*(n-1)/2) / c^n, where c is A245654, the smallest positive root of
lambda(x) = Sum_{n>=0} (-1)^n x^n / (2^(n(n-1)/2) n!).
Conventions: a(n) counts isomorphism classes of relations on Fin n that are acyclic (no v with a
nonempty path from v to v) and have exactly one node of in-degree zero. This is equivalent to having a global source.
The constant c is stated as an existential: c is the least positive root of lambda, so it is unique.
-/

namespace OMA.S_oeis_a350415

/-- Acyclic digraph on `Fin n` with exactly one node of in-degree zero. -/
def P (n : ℕ) (G : Fin n → Fin n → Prop) : Prop :=
  (∀ v, ¬ Relation.TransGen G v v) ∧ ∃! v, ∀ u, ¬ G u v

/-- The isomorphism class of `G` under relabeling by permutations. -/
def orbit (n : ℕ) (G : Fin n → Fin n → Prop) : Set (Fin n → Fin n → Prop) :=
  {H | ∃ σ : Equiv.Perm (Fin n), ∀ u v, H u v ↔ G (σ u) (σ v)}

/-- Number of isomorphism classes of such digraphs on n unlabeled nodes. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {s : Set (Fin n → Fin n → Prop) | ∃ G, P n G ∧ s = orbit n G}

/-- The function lambda(x). -/
noncomputable def lam (x : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n * x ^ n / ((2 : ℝ) ^ (n * (n - 1) / 2) * (n.factorial : ℝ))

theorem main : ∃ c : ℝ, IsLeast {x : ℝ | 0 < x ∧ lam x = 0} c ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (2 : ℝ) ^ (n * (n - 1) / 2) / c ^ n) := by
  sorry

end OMA.S_oeis_a350415
