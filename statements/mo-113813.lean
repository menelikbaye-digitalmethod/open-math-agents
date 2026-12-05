import Mathlib

/-!
# Nesin's conjecture on Zassenhaus groups of finite Morley rank

Source: https://mathoverflow.net/questions/113813

This states Conjecture 5 from Nesin's survey. An infinite Zassenhaus permutation group
of finite Morley rank should be isomorphic to `PSL₂(K)` over an algebraically closed
field, with its given action identified with the action on the projective line.
Finite Morley rank is expressed by the usual recursion on definable subsets in
elementary extensions. The group, multiplication, point set and action are definable
with parameters in the same first-order structure.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_113813

open FirstOrder
open scoped MatrixGroups

universe u

/-- A formula with one distinguished variable and finitely many assigned parameters. -/
structure UnaryFormula (L : FirstOrder.Language.{u, u}) (M : Type u) where
  arity : ℕ
  formula : L.Formula (Option (Fin arity))
  parameters : Fin arity → M

/-- The subset defined by a unary formula with its chosen parameters. -/
def UnaryFormula.realize {L : FirstOrder.Language.{u, u}} {M : Type u} [L.Structure M]
    (φ : UnaryFormula L M) : Set M :=
  {x | φ.formula.Realize (fun i => i.elim x φ.parameters)}

/-- Change the parameter values by an elementary embedding. -/
def UnaryFormula.map {L : FirstOrder.Language.{u, u}} {M N : Type u}
    (φ : UnaryFormula L M) (e : M → N) : UnaryFormula L N :=
  ⟨φ.arity, φ.formula, e ∘ φ.parameters⟩

/-- Morley rank is at least the next natural number if some elementary extension
has infinitely many pairwise disjoint definable subsets of at least the previous rank. -/
def HasMorleyRankAtLeast (L : FirstOrder.Language.{u, u}) :
    ℕ → ∀ {M : Type u} [L.Structure M], UnaryFormula L M → Prop
  | 0, _, _, φ => φ.realize.Nonempty
  | n + 1, M, _, φ =>
    ∃ (N : Type u) (_ : L.Structure N) (e : M ↪ₑ[L] N) (ψ : ℕ → UnaryFormula L N),
      (∀ i, (ψ i).realize ⊆ (φ.map e).realize ∧ HasMorleyRankAtLeast L n (ψ i)) ∧
        Pairwise (fun i j => Disjoint (ψ i).realize (ψ j).realize)

/-- A definable permutation action whose group sort has finite Morley rank. -/
def HasFiniteMorleyRank (G X : Type u) [Group G] [MulAction G X] : Prop :=
  ∃ (L : FirstOrder.Language.{u, u}) (M : Type u) (_ : L.Structure M)
    (ι : G ↪ M) (η : X ↪ M) (φ : UnaryFormula L M) (n : ℕ),
      Set.range ι = φ.realize ∧ ¬ HasMorleyRankAtLeast L n φ ∧
      (Set.univ : Set M).Definable₁ L (Set.range η) ∧
      (Set.univ : Set M).Definable L
        {v : Fin 3 → M | ∃ a b : G, v = ![ι a, ι b, ι (a * b)]} ∧
      (Set.univ : Set M).Definable L
        {v : Fin 3 → M | ∃ (a : G) (x : X), v = ![ι a, η x, η (a • x)]}

/-- A Zassenhaus action is doubly transitive, with nontrivial two-point stabilizers
and trivial three-point stabilizers. -/
def IsZassenhaus (G X : Type u) [Group G] [MulAction G X] : Prop :=
  (∀ a b c d : X, a ≠ b → c ≠ d → ∃ g : G, g • a = c ∧ g • b = d) ∧
  (∀ a b : X, a ≠ b → ∃ g : G, g ≠ 1 ∧ g • a = a ∧ g • b = b) ∧
  (∀ (a b c : X) (g : G), a ≠ b → a ≠ c → b ≠ c →
    g • a = a → g • b = b → g • c = c → g = 1)

theorem main :
    ∀ (G X : Type u) [Group G] [MulAction G X] [Infinite G] [Infinite X],
      IsZassenhaus G X → HasFiniteMorleyRank G X →
      ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K)
        (e : G ≃* PSL(2, K))
        (p : X ≃ Projectivization K (Fin 2 → K)),
          ∀ (g : G) (x : X), p (g • x) = e g • p x := by
  sorry

end OMA.S_mo_113813
