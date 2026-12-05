import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Which tuples are maximum-degree deletion sequences of loopless multigraphs?

Source: https://mathoverflow.net/questions/253185
Credit: @sachii-z

The question asks for a complete description. We formulate a uniform kind of answer:
for each fixed vertex count a finite-state test on the binary digits of the tuple.
All edge multiplicities are arbitrary natural numbers.
-/

namespace OMA.S_mo_253185

/-- An unordered pair of distinct vertices, represented in increasing order. -/
abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

/-- A permutation assigns each vertex its deletion time. Each edge contributes its
entire multiplicity to the degree at the earlier of its two endpoint times. -/
def profile {n : ℕ} (w : Edge n → ℕ) (p : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  ∑ e : Edge n, if min (p e.val.1) (p e.val.2) = i then w e else 0

/-- No first differing coordinate of the left tuple exceeds the right one. -/
def lexLE {n : ℕ} (a b : Fin n → ℕ) : Prop :=
  ∀ i, (∀ j, j < i → a j = b j) → a i ≤ b i

/-- Taking the lexicographically greatest deletion profile implements the recursive
tie rule: maximize the first degree, then the second among orders attaining the
first, and so on. Every ordering of the remaining vertices is available. -/
def Graphic {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∃ w : Edge n → ℕ, (∃ p, profile w p = d) ∧ ∀ q, lexLE (profile w q) d

abbrev Column (n : ℕ) := Fin n → Fin 2

/-- Columns are stored least significant first. Leading zeroes are allowed. -/
def decode {n : ℕ} : List (Column n) → Fin n → ℕ
  | [] => fun _ => 0
  | b :: bs => fun i => 2 * decode bs i + (b i).val

/-- A single finite deterministic digit test for all multiplicities at a given
vertex count. Folding from the right reads the most significant column first. -/
structure DigitTest (n : ℕ) where
  State : Type
  finite_state : Finite State
  start : State
  step : Column n → State → State
  accept : State → Bool

/-- Every tuple has a binary encoding, and the same finite test decides graphicity
for every encoding, of every length. -/
theorem main : ∀ n : ℕ, ∃ t : DigitTest n,
    (∀ d : Fin n → ℕ, ∃ bs : List (Column n), decode bs = d) ∧
    ∀ bs : List (Column n),
      Graphic (decode bs) ↔ t.accept (bs.foldr t.step t.start) = true := by
  sorry

end OMA.S_mo_253185
