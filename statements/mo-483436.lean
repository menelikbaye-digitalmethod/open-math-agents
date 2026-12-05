import Mathlib

/-!
# Three-state one-way cellular automata (MathOverflow 483436)

A synchronous cell reads itself and its right neighbour. We use weak Turing
universality: the input is a finite perturbation between two periodic tails.
A fixed computable preparation encodes a program and argument; a fixed computable
word code reports its output by the appearance of the word anywhere in spacetime.
Outputs are required to be sound as well as complete, including on divergent runs.

-/
namespace OMA.S_mo_483436

abbrev Letter := Fin 3
abbrev Rule := Letter → Letter → Letter
abbrev Seed := List Letter × List Letter × List Letter

/-- Left and right periods are read away from the finite centre. An empty
period denotes a constant zero tail. The centre begins at position zero. -/
def start (s : Seed) (i : ℤ) : Letter :=
  if i < 0 then s.1[((-i-1).toNat % s.1.length)]?.getD 0
  else if i.toNat < s.2.1.length then s.2.1[i.toNat]?.getD 0
  else s.2.2[((i.toNat - s.2.1.length) % s.2.2.length)]?.getD 0

def cell (f : Rule) (s : Seed) : ℕ → ℤ → Letter
  | 0, i => start s i
  | t+1, i => f (cell f s t i) (cell f s t (i+1))

def occurs (f : Rule) (s : Seed) (w : List Letter) : Prop :=
  ∃ (t : ℕ) (i : ℤ), ∀ j : Fin w.length, cell f s t (i + j.val) = w[j]

def Universal (f : Rule) : Prop :=
  ∃ (prepare : ℕ × ℕ → Seed) (output : ℕ → List Letter),
    Computable prepare ∧ Computable output ∧ (∀ y, output y ≠ []) ∧
    ∀ e n y : ℕ, y ∈ (Nat.Partrec.Code.ofNatCode e).eval n ↔
      occurs f (prepare (e,n)) (output y)

theorem main : ∃ f : Rule, Universal f := by
  sorry

end OMA.S_mo_483436
