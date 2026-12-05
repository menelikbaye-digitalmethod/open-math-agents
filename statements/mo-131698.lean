import Mathlib

/-!
# Topology of asymmetric symmetric products

Source: https://mathoverflow.net/questions/131698

The question: let `X_1, ..., X_m` be connected, simply-connected CW sub-complexes of a CW
complex `X`.  Let the symmetric group `S_m` act on `X^m` by permuting components, let
`P = X_1 × ⋯ × X_m ⊆ X^m`, and let `Y` be the smallest subspace of `X^m` that contains `P` and is
stable under this action (the saturation of `P`).  Is `Y / S_m` simply-connected?

`main` is the affirmative claim, for every CW complex `X`, every `m` and every family of
simply-connected subcomplexes.  This is the only precise yes/no claim of the question (the rest of
the post is the known special case `X_1 = ⋯ = X_m = X`, a pointer to a paper and a request for
references).

Conventions and reading choices.
* A CW complex `X` is a Hausdorff topological space `X` (a type in the lowest universe `Type`)
  carrying a Mathlib CW structure on the whole space, `Topology.CWComplex (Set.univ : Set X)`.  A CW sub-complex is a term of Mathlib's
  `Topology.CWComplex.Subcomplex (Set.univ : Set X)` (a closed union of open cells).
* Connected and simply-connected: Mathlib's `IsSimplyConnected` applied to the underlying set of the
  subcomplex with the subspace topology (`SimplyConnectedSpace` includes path-connectedness, in
  particular nonemptiness).
* `m` is an arbitrary natural number (for `m = 0` everything is a point), tuples are functions
  `Fin m → X`, and `X^m` carries the product topology.
* A permutation `σ : Equiv.Perm (Fin m)` sends the tuple `y` to `y ∘ σ`.  The saturation `Y` is
  written out explicitly as the set of tuples one of whose rearrangements lies in `P`; this is the
  union of the orbits of the points of `P`, i.e. the smallest stable set containing `P`.
* `Y` has the subspace topology and `Y / S_m` is the quotient of `Y` by the orbit equivalence
  relation (`permSetoid`), with the quotient topology.
-/

namespace OMA.S_mo_131698

open Topology

/-- The saturation `Y` of the box `P = E 0 × ⋯ × E (m - 1)` under the action of the symmetric
group permuting the components: the tuples `y` such that `y ∘ σ ∈ P` for some permutation `σ`. -/
def saturation {X : Type*} {m : ℕ} (E : Fin m → Set X) : Set (Fin m → X) :=
  {y | ∃ σ : Equiv.Perm (Fin m), ∀ i, y (σ i) ∈ E i}

/-- The orbit equivalence relation of the symmetric group acting on the saturation `Y` by
permuting the components: `y ∼ z` iff `z = y ∘ σ` for some permutation `σ`.  The quotient by this
relation is `Y / S_m`. -/
def permSetoid {X : Type*} {m : ℕ} (E : Fin m → Set X) : Setoid (saturation E) where
  r y z := ∃ σ : Equiv.Perm (Fin m), ∀ i, z.1 i = y.1 (σ i)
  iseqv :=
    { refl := fun _ => ⟨1, fun _ => rfl⟩
      symm := fun ⟨σ, h⟩ => ⟨σ⁻¹, fun i => by simp [h]⟩
      trans := fun ⟨σ, h⟩ ⟨τ, k⟩ => ⟨σ * τ, fun i => by rw [k, h, Equiv.Perm.mul_apply]⟩ }

theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (m : ℕ) (E : Fin m → CWComplex.Subcomplex (Set.univ : Set X)),
    (∀ i, IsSimplyConnected (E i : Set X)) →
    SimplyConnectedSpace (Quotient (permSetoid fun i => (E i : Set X))) := by sorry

end OMA.S_mo_131698
