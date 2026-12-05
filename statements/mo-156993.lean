import Mathlib

/-!
# About subposet of Levy collapse

Source: https://mathoverflow.net/questions/156993

Question (quoted): "Let $\lambda>\kappa$ and $\operatorname{Coll}(\kappa, \lambda)$ be the poset
collapsing $\lambda$ to $\kappa$. Pick a subposet $P$ which is $\lt\kappa$-closed and of size
$\lambda$. Can we say that $P$ is forcing equivalent to $\operatorname{Coll}(\kappa,\lambda)$?"

Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Model: combinatorial forcing, no metatheory. Reading choices:
* `κ` and `μ` (the asker's `λ`, a Lean keyword) are cardinals in `Cardinal.{0}` with
  `ℵ₀ ≤ κ`, `κ` regular and `κ < μ`; the underlying sets are `κ.out` and `μ.out`.
* `Coll κ μ` is the Levy collapse: partial functions `κ.out → μ.out` (as
  `κ.out → Option μ.out`) whose domain has cardinality `< κ`, ordered by
  `p ≤ q` (`p` stronger) iff `p` agrees with `q` on the domain of `q`.
* A subposet `P` is a subset of `Coll κ μ` with the induced order; compatibility in `P` is
  computed inside `P` (a common extension lying in `P`).
* "`<κ`-closed": every chain `C ⊆ P` with `#C < κ` has a lower bound in `P`. This is at least
  as strong as closure under decreasing sequences of length `< κ`.
* "Forcing equivalent": there is a preorder `R` with dense embeddings (in Kunen's sense:
  order preserving, incompatibility preserving, dense range) of both posets into `R`. This
  is equivalent to the posets having isomorphic Boolean completions.
* `main` is the asker's claim for all such `κ, μ, P`; "which are the minimal conditions" is
  not formalized.
-/

open Cardinal

namespace OMA.S_mo_156993

/-- Domain (support) of a partial function coded as `α → Option β`. -/
def supp {α β : Type} (p : α → Option β) : Set α := {x | p x ≠ none}

/-- The Levy collapse `Coll(κ, μ)`: partial functions of size `< κ` from `κ` to `μ`. -/
def Coll (κ μ : Cardinal.{0}) : Type := {p : κ.out → Option μ.out // #(supp p) < κ}

/-- `p ≤ q` (`p` is stronger): `p` extends `q`. -/
def CollLE {κ μ : Cardinal.{0}} (p q : Coll κ μ) : Prop := ∀ x, q.1 x ≠ none → p.1 x = q.1 x

/-- The induced order on a subset `P` of `Coll κ μ`. -/
def SubLE {κ μ : Cardinal.{0}} (P : Set (Coll κ μ)) (a b : P) : Prop := CollLE a.1 b.1

/-- Compatibility with respect to an order relation `r` (stronger = smaller). -/
def Compat {A : Type} (r : A → A → Prop) (a b : A) : Prop := ∃ c, r c a ∧ r c b

/-- Kunen-style dense embedding: preserves order, preserves incompatibility, dense range. -/
def IsDenseEmb {A B : Type} (rA : A → A → Prop) (rB : B → B → Prop) (e : A → B) : Prop :=
  (∀ a b, rA a b → rB (e a) (e b)) ∧
  (∀ a b, ¬ Compat rA a b → ¬ Compat rB (e a) (e b)) ∧
  (∀ r, ∃ a, rB (e a) r)

/-- Forcing equivalence: both posets densely embed into a common preorder `R`. -/
def ForcingEquiv {A B : Type} (rA : A → A → Prop) (rB : B → B → Prop) : Prop :=
  ∃ (R : Type) (rR : R → R → Prop), Reflexive rR ∧ Transitive rR ∧
    ∃ (e : A → R) (f : B → R), IsDenseEmb rA rR e ∧ IsDenseEmb rB rR f

/-- `<κ`-closure: every chain of size `< κ` has a lower bound. -/
def LtClosed (κ : Cardinal.{0}) {A : Type} (r : A → A → Prop) : Prop :=
  ∀ C : Set A, IsChain r C → #C < κ → ∃ b, ∀ c ∈ C, r b c

/-- The asker's claim: every `<κ`-closed subposet of `Coll(κ, λ)` of size `λ` is forcing
equivalent to `Coll(κ, λ)`. -/
theorem main : ∀ κ μ : Cardinal.{0}, ℵ₀ ≤ κ → κ.IsRegular → κ < μ →
    ∀ P : Set (Coll κ μ), LtClosed κ (SubLE P) → #P = μ →
      ForcingEquiv (SubLE P) (@CollLE κ μ) := by
  sorry

end OMA.S_mo_156993
