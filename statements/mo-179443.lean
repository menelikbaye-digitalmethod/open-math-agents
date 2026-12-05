import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Basic

/-!
# Multi-dimensional permanent of structured tensor

Source: https://mathoverflow.net/questions/179443

The inputs are complex square matrices `M` and `T` of arbitrary common size, with `T`
Hermitian and with diagonal entries one. The target is exactly the double-permutation sum
for the tensor with entries `M j l * conj (M k l) * T k j`.

The question asks for an exact algorithm faster than the stated arithmetic benchmark
`n² 4ⁿ`. We use arithmetic circuits with shared registers, constructed from the size alone.
A gate can copy a register, supply zero, add, negate, multiply, or conjugate. Finite sums
and products are charged one operation per input, including the accumulator operation on
the first input. Wires and index manipulation do not count as complex arithmetic.
The bound in `main` says that the operation count is little-o of the benchmark, expressed
using integer multiples to avoid division and to compare only at sufficiently large sizes.
-/

namespace OMA.S_mo_179443

open scoped BigOperators

abbrev Entry (n : ℕ) := Fin n × Fin n
abbrev Input (n : ℕ) := Entry n ⊕ Entry n

/-- The input registers contain the two matrices entry by entry. -/
def inputs {n : ℕ} (M T : Matrix (Fin n) (Fin n) ℂ) : Input n → ℂ
  | .inl (i, j) => M i j
  | .inr (i, j) => T i j

/-- The structured tensor permanent in the original index order. -/
noncomputable def tensorPermanent {n : ℕ} (M T : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ ρ : Equiv.Perm (Fin n),
    ∏ j : Fin n, M j (ρ j) * star (M (σ j) (ρ j)) * T (σ j) j

/-- A gate can use only named registers from the preceding stage. -/
inductive Gate (α : Type) where
  | copy (source : α)
  | zero
  | add (left right : α)
  | neg (source : α)
  | conj (source : α)
  | sum (sources : List α)
  | prod (sources : List α)

/-- Size-independent arithmetic semantics for a gate. -/
noncomputable def Gate.eval {α : Type} (x : α → ℂ) : Gate α → ℂ
  | .copy i => x i
  | .zero => 0
  | .add i j => x i + x j
  | .neg i => -x i
  | .conj i => star (x i)
  | .sum is => (is.map x).sum
  | .prod is => (is.map x).prod

/-- Number of arithmetic operations performed by a gate. -/
def Gate.cost {α : Type} : Gate α → ℕ
  | .copy _ | .zero => 0
  | .add _ _ | .neg _ | .conj _ => 1
  | .sum is | .prod is => is.length

/-- Stages share their computed registers. Wires reindex them, `keep` carries registers
past a circuit, and `batch` runs independent copies of one circuit. -/
inductive Circuit : Type → Type → Type 1 where
  | wire {α β : Type} (select : β → α) : Circuit α β
  | stage {α β : Type} (indices : Fintype β) (gate : β → Gate α) : Circuit α β
  | seq {α β γ : Type} (first : Circuit α β) (second : Circuit β γ) : Circuit α γ
  | keep {α β γ : Type} (body : Circuit α β) : Circuit (γ ⊕ α) (γ ⊕ β)
  | batch {ι α β : Type} (indices : Fintype ι) (body : Circuit α β) :
      Circuit (ι × α) (ι × β)

/-- Evaluate an arithmetic circuit on its input registers. -/
noncomputable def Circuit.eval {α β : Type} (c : Circuit α β) (x : α → ℂ) : β → ℂ :=
  match c with
  | .wire select => fun i => x (select i)
  | .stage _ gate => fun i => (gate i).eval x
  | .seq first second => second.eval (first.eval x)
  | .keep body => Sum.elim (fun i => x (.inl i)) (body.eval (fun i => x (.inr i)))
  | .batch _ body => fun (i, j) => body.eval (fun k => x (i, k)) j

/-- Number of arithmetic operations performed when each gate is evaluated once. -/
noncomputable def Circuit.cost {α β : Type} : Circuit α β → ℕ
  | .wire _ => 0
  | .stage indices gate => @Finset.sum _ _ _ indices.elems (fun i => (gate i).cost)
  | .seq first second => first.cost + second.cost
  | .keep body => body.cost
  | .batch indices body => indices.elems.card * body.cost

/-- A uniform exact algorithm for the structured permanent with an asymptotic improvement
in arithmetic operations over the stated two-subset inclusion–exclusion benchmark. -/
theorem main :
    ∃ algorithm : (n : ℕ) → Circuit (Input n) Unit,
      (∀ n (M T : Matrix (Fin n) (Fin n) ℂ),
        (∀ j k, T k j = star (T j k)) → (∀ j, T j j = 1) →
        (algorithm n).eval (inputs M T) () = tensorPermanent M T) ∧
      (∀ multiplier : ℕ, ∃ threshold : ℕ, ∀ n ≥ threshold,
        multiplier * (algorithm n).cost ≤ n ^ 2 * 4 ^ n) := by sorry

end OMA.S_mo_179443
