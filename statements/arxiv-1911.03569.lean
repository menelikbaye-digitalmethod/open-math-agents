import Mathlib

/-!
# Circuits and supports in a tropicalized subspace

Rob Silversmith, *The matroid stratification of the Hilbert scheme of points on P^1*,
Lemma 2.7.
https://arxiv.org/abs/1911.03569

A dependent set of coordinates supports a nonzero vector of the subspace. This is
equivalent to the paper's rank criterion because the quotient of the coordinate space
by its intersection with the subspace then has smaller dimension. Circuits are the
minimal dependent sets, and a cycle is a union of circuits. Over an infinite field,
every cycle is also the support of a vector in the subspace.
-/

namespace OMA.S_arxiv_1911_03569

noncomputable def coordinateSupport {k E : Type*} [Field k] [Fintype E]
    (v : E → k) : Finset E := by
  classical
  exact Finset.univ.filter fun e ↦ v e ≠ 0

def dependent {k E : Type*} [Field k] [Fintype E]
    (V : Submodule k (E → k)) (S : Finset E) : Prop :=
  ∃ v ∈ V, v ≠ 0 ∧ coordinateSupport v ⊆ S

def circuit {k E : Type*} [Field k] [Fintype E]
    (V : Submodule k (E → k)) (S : Finset E) : Prop :=
  dependent V S ∧ ∀ T ⊂ S, ¬dependent V T

theorem main : ∀ {k E : Type*} [Field k] [Fintype E] (V : Submodule k (E → k)),
    (∀ S : Finset E, circuit V S → ∃ v ∈ V, S = coordinateSupport v) ∧
    (∀ v ∈ V, ∀ e ∈ coordinateSupport v,
      ∃ S : Finset E, circuit V S ∧ e ∈ S ∧ S ⊆ coordinateSupport v) ∧
    (Infinite k → ∀ S : Finset E,
      (∀ e ∈ S, ∃ C : Finset E, circuit V C ∧ e ∈ C ∧ C ⊆ S) →
      ∃ v ∈ V, coordinateSupport v = S) := by
  sorry

end OMA.S_arxiv_1911_03569
