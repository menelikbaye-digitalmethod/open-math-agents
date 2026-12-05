import Mathlib

/-!
# Reductions of powers of a p-adic representation

Source: https://mathoverflow.net/questions/156871
Credit: @Aryan-Poonacha

Can we do better by taking powers of V? That is, does there exist an integer
n and a G-invariant lattice in Vⁿ whose reduction has a semisimple
subrepresentation which is a summand of at least n+1 simple objects?
In view of the request for the largest semisimple subrepresentation, I read
the last phrase as a direct sum of at least n+1 simples. I omit the request
for literature. The base field is the stated ℚ_p, without ramified extension.

I choose an integral basis of the original lattice. A basis of any other
full invariant lattice gives integral matrices rationally conjugate to the
action on the power, and conversely. A nonsplit extension of two simples has
a unique nonzero proper invariant subspace: any other one maps isomorphically
onto the quotient and splits it. Conversely, a unique such subspace and its
quotient are simple and the extension cannot split.

The question had no accepted answer on 2026-11-29. The answer and proof here
are this submission's own. I read the source comments.
-/
namespace OMA.S_mo_156871

def preservesSpace {k G I : Type*} [Field k] [Fintype I]
    (a : G → Matrix I I k) (W : Submodule k (I → k)) : Prop :=
  ∀ (g : G) (v : I → k), v ∈ W → (a g).mulVec v ∈ W

def simpleSpace {k G I : Type*} [Field k] [Fintype I]
    (a : G → Matrix I I k) (W : Submodule k (I → k)) : Prop :=
  W ≠ ⊥ ∧ preservesSpace a W ∧
    ∀ U : Submodule k (I → k), U ≤ W → preservesSpace a U → U = ⊥ ∨ U = W

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Fintype G]
        (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℤ_[p]),
      let rat := fun g : G => (ρ g).map (algebraMap ℤ_[p] ℚ_[p])
      let absRep := fun g : G => (rat g).map (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))
      let red := fun g : G => (ρ g).map (PadicInt.toZMod (p := p))
      (0 < d ∧ ∀ W : Submodule (AlgebraicClosure ℚ_[p]) (Fin d → AlgebraicClosure ℚ_[p]),
        preservesSpace absRep W → W = ⊥ ∨ W = ⊤) →
      (∃! W : Submodule (ZMod p) (Fin d → ZMod p),
        preservesSpace red W ∧ W ≠ ⊥ ∧ W ≠ ⊤) →
      ∃ (n : ℕ) (σ : G →* Matrix (Fin n × Fin d) (Fin n × Fin d) ℤ_[p])
          (P : (Matrix (Fin n × Fin d) (Fin n × Fin d) ℚ_[p])ˣ),
        0 < n ∧
        (∀ g : G, (P : Matrix (Fin n × Fin d) (Fin n × Fin d) ℚ_[p]) *
            Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℚ_[p]) (rat g) =
          (σ g).map (algebraMap ℤ_[p] ℚ_[p]) *
            (P : Matrix (Fin n × Fin d) (Fin n × Fin d) ℚ_[p])) ∧
        ∃ W : Fin (n + 1) → Submodule (ZMod p) ((Fin n × Fin d) → ZMod p),
          (∀ i, simpleSpace (fun g : G => (σ g).map (PadicInt.toZMod (p := p))) (W i)) ∧
          iSupIndep W := by
  sorry

end OMA.S_mo_156871
