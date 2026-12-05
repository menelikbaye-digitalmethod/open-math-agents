import Mathlib

/-!
# Weight lattice under Dynkin diagram folding

Edward Frenkel, David Hernandez, and Nicolai Reshetikhin,
*Folded quantum integrable models and deformed W-algebras*, Lemma 5.14
and its fundamental-weight description in Section 9.1.
https://arxiv.org/abs/2110.14600

In fundamental-weight coordinates the original lattice has one integer
coordinate per diagram vertex, and the Langlands-dual folded lattice has
one per orbit. The natural isomorphism repeats an orbit coordinate on
its vertices, sending each folded fundamental weight to its orbit sum.
-/

namespace OMA.S_arxiv_2110_14600

def orbitSetoid {V : Type} (σ : Equiv.Perm V) : Setoid V :=
  Relation.EqvGen.setoid fun i j => σ i = j

def invariantWeights {V : Type} (σ : Equiv.Perm V) : AddSubgroup (V → ℤ) where
  carrier := {w | ∀ i, w (σ i) = w i}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro a b ha hb i
    exact congrArg₂ (· + ·) (ha i) (hb i)
  neg_mem' := by
    intro a ha i
    exact congrArg Neg.neg (ha i)

theorem main : ∀ {V : Type} [Fintype V] (σ : Equiv.Perm V),
    (orderOf σ = 2 ∨ orderOf σ = 3) →
    ∃ e : (Quotient (orbitSetoid σ) → ℤ) ≃+ invariantWeights σ,
      ∀ w i, (e w : V → ℤ) i = w (Quotient.mk (orbitSetoid σ) i) := by
  sorry

end OMA.S_arxiv_2110_14600
