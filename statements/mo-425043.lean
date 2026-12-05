import Mathlib

/-!
Source: https://mathoverflow.net/questions/425043
Credit: @joaonevess

> I'm hoping to (prove that one cannot) find an infinite first-order
> $\mathcal{M}$ that is:
>
> Minimal (All definable subsets of $\mathcal{M}$ are finite or cofinite)
>
> IP (has the independence property)

The model has a single home sort. Minimality tests all unary formulas
with any finite tuple of parameters. Each unary definable set uses
only finitely many parameters. IP means a single formula in two
finite tuples of variables shatters finite families of arbitrarily
large size, as in the question. By first-order compactness this
condition is equivalent to IP for the theory of the model.

The sole answer suggests using disjoint finite Boolean algebras.
The proof here uses finite Boolean cubes with the ternary interval
relation, which is invariant under translations of the cube. A
subsequence with stable finite quantifier profiles makes all distant
blocks agree on any fixed unary formula with parameters. The same
interval relation shatters the coordinate directions in each block.
No numerical source data are given.
-/

namespace OMA.S_mo_425043

open FirstOrder Set

def IsMinimal (L : Language) (M : Type) [L.Structure M] : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin n ⊕ Unit)) (p : Fin n → M),
    let s : Set M := {x | φ.Realize (Sum.elim p (fun _ => x))}
    s.Finite ∨ sᶜ.Finite

def HasIP (L : Language) (M : Type) [L.Structure M] : Prop :=
  ∃ (n m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)), ∀ k : ℕ,
    ∃ (a : Fin k → Fin n → M) (b : Set (Fin k) → Fin m → M),
      ∀ i S, φ.Realize (Sum.elim (a i) (b S)) ↔ i ∈ S


theorem main :
    ∃ (L : FirstOrder.Language.{0, 0}) (M : Type) (s : L.Structure M), letI := s
      Infinite M ∧ IsMinimal L M ∧ HasIP L M := by
  sorry

end OMA.S_mo_425043
