import Mathlib

/-!
# Kripke frames as classes of partitions

Source: https://mathoverflow.net/questions/199748
Credit: @pankajarm

What is stated: the first listed question (is there a snappier description of tameness) is
answered by an exact characterisation. For a finite reflexive Kripke frame `(K, R)`, a partition
of `K` (given as an equivalence relation `s`) is tame, i.e. it is the partition into classes of
modal equivalence for some finite set `P` of propositional letters and some valuation `V`, if and
only if `s` is a bisimulation equivalence: whenever `u` and `v` lie in the same block and `u` sees
`u'`, the world `v` sees some `v'` in the block of `u'`.
Reading choices: a Kripke frame is a finite type `K` with a reflexive relation `R` (the asker's
convention). Modal sentences (`Form P`) are built from the letters by falsum, negation,
conjunction and box; `Sat R V φ w` is the usual Kripke semantics with box meaning every world seen
satisfies the sentence. A partition is a `Setoid K`; `Tame R s` says that for some finite `P` and
valuation `V : P → K → Prop`, two worlds are `s`-related exactly when they satisfy the same modal
sentences over `P`. The condition on the right is stated in one direction only; since `s` is
symmetric this is the full back-and-forth condition.
Asks left out: the questions about when two frames have the same tame partitions, about the
number of tame partitions and its complexity, about random frames, and whether this has been
studied before.
How it is settled: proved in the proof file. Modal equivalence is a bisimulation on a finite frame
(the Hennessy-Milner argument, with a finite conjunction of distinguishing sentences), and
conversely a bisimulation equivalence is the modal equivalence of the valuation that uses its own
blocks as letters.
-/

namespace OMA.S_mo_199748

/-- Modal sentences over a set `P` of propositional letters. -/
inductive Form (P : Type) : Type
  | var : P → Form P
  | fls : Form P
  | neg : Form P → Form P
  | and : Form P → Form P → Form P
  | box : Form P → Form P

/-- Kripke semantics: truth of a modal sentence at a world, for accessibility relation `R` and
valuation `V`. -/
def Sat {K P : Type} (R : K → K → Prop) (V : P → K → Prop) : Form P → K → Prop
  | Form.var p, w => V p w
  | Form.fls, _ => False
  | Form.neg φ, w => ¬ Sat R V φ w
  | Form.and φ ψ, w => Sat R V φ w ∧ Sat R V ψ w
  | Form.box φ, w => ∀ w', R w w' → Sat R V φ w'

/-- A partition (equivalence relation `s`) of the frame `(K, R)` is tame if it is the modal
equivalence relation of some valuation over some finite set of letters. -/
def Tame {K : Type} (R : K → K → Prop) (s : Setoid K) : Prop :=
  ∃ (P : Type) (_ : Finite P) (V : P → K → Prop),
    ∀ u v : K, s.r u v ↔ ∀ φ : Form P, (Sat R V φ u ↔ Sat R V φ v)

theorem main : ∀ (K : Type) [Finite K] (R : K → K → Prop), (∀ w, R w w) →
    ∀ s : Setoid K, Tame R s ↔
      ∀ u v u' : K, s.r u v → R u u' → ∃ v', R v v' ∧ s.r u' v' := by sorry

end OMA.S_mo_199748
