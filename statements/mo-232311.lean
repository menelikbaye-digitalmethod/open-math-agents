import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Bounds.Basic

/-!
# Counting Boolean functions with prescribed shortest DNF and minimum literal count

Source: https://mathoverflow.net/questions/232311
Credit: @davidNbreslauer

A Boolean function is identified with the finite set of inputs on which it is true.
A conjunction is given by its optional required bit at each coordinate. Its literal count
is the number of coordinates fixed. A DNF is a finite set of these terms, with semantics
by union. Removing duplicate terms/literals or contradictory terms cannot improve either
minimum. Both quantities are minimized over all DNFs for the function, as clarified in
comments on the source. The empty conjunction is true and the empty disjunction is false.

The comments propose `2^n` from experiments. This gives the count for `n ≥ 2` and includes
the single-variable boundary case separately. The parameter `n` is positive, so the
specified shortest length `2^(n-1)` is an integer with its usual exponent.
-/

namespace OMA.S_mo_232311

abbrev Vertex (n : ℕ) := Fin n → Bool
abbrev Term (n : ℕ) := Fin n → Option Bool
abbrev DNF (n : ℕ) := Finset (Term n)

def Term.denote {n : ℕ} (t : Term n) : Finset (Vertex n) := by
  classical
  exact Finset.univ.filter fun x => ∀ i, t i = none ∨ t i = some (x i)

def Term.literals {n : ℕ} (t : Term n) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => t i ≠ none).card

def DNF.denote {n : ℕ} (d : DNF n) : Finset (Vertex n) := by
  classical
  exact d.biUnion Term.denote

def DNF.literals {n : ℕ} (d : DNF n) : ℕ := ∑ t ∈ d, Term.literals t

def Qualifies (n : ℕ) (s : Finset (Vertex n)) : Prop :=
  IsLeast {k | ∃ d : DNF n, DNF.denote d = s ∧ d.card = k} (2^(n-1)) ∧
    IsLeast {k | ∃ d : DNF n, DNF.denote d = s ∧ DNF.literals d = k} (n*(2^(n-1)-1))

theorem main : ∀ n : ℕ, 0 < n →
    Nat.card {s : Finset (Vertex n) // Qualifies n s} = if n = 1 then 1 else 2^n := by
  sorry

end OMA.S_mo_232311
