import Mathlib

/-!
# Groups covered by finitely many algebraic sets

Source: https://mathoverflow.net/questions/428515

A subset `A` of a semigroup `X` is algebraic if `A = {x ∈ X : a_0 x a_1 x ⋯ x a_n = b}` for some
`n ≥ 1`, `b ∈ X` and `a_0, ..., a_n ∈ X ∪ {1}`, and `cov(𝒜_X)` is the smallest cardinality of a
cover of `X` by algebraic sets. Problem 1 of the post asks whether `cov(𝒜_X) ∈ {1, 𝔠}` for every
zero-dimensional compact metrizable group `X`; the answer is yes under `cov(ℳ) = 𝔠`. For a
commutative group `X` with torsion part `T`, `cov(𝒜_X) ∈ {1, ω, |X/T|}`.

Problem 2 of the post, formalized here: is there a group `X` with `1 < cov(𝒜_X) < ω`, that is, a
group that is the union of finitely many algebraic sets but is not itself an algebraic set? `main`
states the answer yes. A disproof shows that every group covered by finitely many algebraic sets is
an algebraic set.

Formalization: in a group the adjoined unit acts as the identity of `X`, so the coefficients range
over `X`. `polyEval n a x` is `a_0 x a_1 x ⋯ a_{n-1} x a_n`, with `n` occurrences of `x`, and
algebraic sets require `n ≥ 1`. A group is nonempty, so `cov(𝒜_X) > 1` says that no algebraic set
is all of `X`, and `cov(𝒜_X) < ω` says that finitely many algebraic sets cover `X`. Groups range
over `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_428515

def polyEval {X : Type} [Group X] (n : ℕ) (a : Fin (n + 1) → X) (x : X) : X :=
  (List.ofFn fun i : Fin n => a i.castSucc * x).prod * a (Fin.last n)

def IsAlgebraicSet {X : Type} [Group X] (A : Set X) : Prop :=
  ∃ (n : ℕ) (a : Fin (n + 1) → X) (b : X), 1 ≤ n ∧ A = {x | polyEval n a x = b}

theorem main : ∃ (X : Type) (_ : Group X), (∀ A : Set X, IsAlgebraicSet A → A ≠ Set.univ) ∧
    ∃ (k : ℕ) (A : Fin k → Set X), (∀ i, IsAlgebraicSet (A i)) ∧ ∀ x : X, ∃ i, x ∈ A i := by
  sorry

end OMA.S_mo_428515
