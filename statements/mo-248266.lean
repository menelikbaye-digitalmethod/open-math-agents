import Mathlib

/-!
# L-spaces without convergent sequences

Source: https://mathoverflow.net/questions/248266

An L-space is a regular hereditarily Lindelöf space that is not hereditarily separable. J. T. Moore
constructed an L-space in ZFC (J. Amer. Math. Soc. 19, 2006), but his space is Fréchet-Urysohn and
has many convergent sequences. If a Sierpiński set exists (for instance under CH), a Sierpiński
subset of the real line with the density topology is an L-space in which every countable set is
closed and discrete, so it has no nontrivial convergent sequences; `MA_{ω_1}` rules out Sierpiński
sets.

Questions: is there in ZFC an L-space in which every countable set is closed and discrete? Is there
at least a ZFC example of an L-space without nontrivial convergent sequences? `main` states that an
L-space without nontrivial convergent sequences exists, the second question, which is the title of
the post; a proof has to construct one in ZFC. A negative answer is the consistency of the statement
that every L-space has a nontrivial convergent sequence.

Formalization: regular is taken as `T3Space` (regular and T0, hence Hausdorff); hereditarily
Lindelöf is Mathlib's `HereditarilyLindelofSpace`; hereditarily separable means that every subspace
is separable. A sequence is nontrivially convergent if it converges to a point without being
eventually equal to it. Spaces range over `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_248266

open Filter Topology

def IsLSpace (X : Type) [TopologicalSpace X] : Prop :=
  T3Space X ∧ HereditarilyLindelofSpace X ∧ ¬ ∀ s : Set X, TopologicalSpace.SeparableSpace s

def NoNontrivialConvergentSeq (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, u n = x

theorem main : ∃ (X : Type) (_ : TopologicalSpace X), IsLSpace X ∧ NoNontrivialConvergentSeq X := by
  sorry

end OMA.S_mo_248266
