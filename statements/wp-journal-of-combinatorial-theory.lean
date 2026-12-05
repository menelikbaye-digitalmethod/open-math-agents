import Mathlib

/-!
# Universality problem for C-free graphs

Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Model_theory_and_formal_languages
Credit: @rantech-za

The Wikipedia entry summarizes the problem studied by Cherlin and Shelah
(https://arxiv.org/abs/math/0512218). Their general decision problem restricts
the input to finite sets of finite connected graphs, as made explicit in
Problem 1 of https://ow3.math.rutgers.edu/~cherlin/Preprint/BlockPathv2.pdf.
-/

namespace OMA.S_wp_journal_of_combinatorial_theory

/-- A finite graph is encoded by its vertex count and a list of undirected edges. -/
abbrev GraphCode := ℕ × List (ℕ × ℕ)

/-- The labels are elements of `Fin c.1`. Adjacency uses either orientation of an
edge, and loops and out-of-range entries do not affect the decoded graph. -/
def decodeGraph (c : GraphCode) : SimpleGraph (Fin c.1) :=
  SimpleGraph.fromRel fun v w => (v.val, w.val) ∈ c.2

/-- A forbidden copy is an ordinary subgraph, so its homomorphism need only
preserve adjacency and be injective. -/
def isFree {V : Type} (C : List GraphCode) (G : SimpleGraph V) : Prop :=
  ∀ c ∈ C, ¬ ∃ f : (decodeGraph c →g G), Function.Injective f

/-- Strong universality requires an induced embedding of every countable
member of the class. The universal graph must itself be countable and C-free. -/
def hasStrongUniversal (C : List GraphCode) : Prop :=
  ∃ (V : Type) (G : SimpleGraph V), Countable V ∧ isFree C G ∧
    ∀ (W : Type) (H : SimpleGraph W), Countable W → isFree C H →
      Nonempty (H ↪g G)

/-- Is there an algorithm deciding which finite families of finite connected
graphs admit a countable strongly universal C-free graph? The list encodes
the family; its order and duplicate entries do not affect the predicate. -/
theorem main :
    ComputablePred (fun C : List GraphCode =>
      (∀ c ∈ C, (decodeGraph c).Connected) ∧ hasStrongUniversal C) := by
  sorry

end OMA.S_wp_journal_of_combinatorial_theory
