import Mathlib

/-!
# A rationality question over skew-fields

Source: https://mathoverflow.net/questions/334834

Let `K` be a skew-field, `k` its center, and `V` a finite-dimensional left vector space over `K`.
Assume that `E` is a `k`-subalgebra of `End_K(V)`, and that `E` is a (commutative) field.
Question: can one always find a (commutative) field `L` with `k ⊆ L ⊆ K`, an `L`-vector space
`W` and an isomorphism of left `K`-vector spaces `V ≃ K ⊗_L W` such that `E` lies in the image
of the canonical map `End_L(W) → End_K(K ⊗_L W) ≃ End_K(V)`?

Conventions:
* `K` is a division ring, `V` a finite-dimensional left `K`-module and `End_K(V)` is
  `Module.End K V`. A `k`-subalgebra of `End_K(V)` is a subring containing the scalar maps
  `v ↦ c • v` for `c` in the center `k` of `K`; it is a field when it is commutative, nonzero and
  every nonzero element has an inverse in it.
* `L` is a subfield of `K` that is commutative and contains the center of `K`.
* Data `(W, V ≃ K ⊗_L W)` with `E` in the image of `End_L(W)` is encoded, equivalently, by a
  `K`-basis `b` of `V` (the image of an `L`-basis of `W`) such that the matrix of every `e ∈ E`
  in the basis `b` has all its entries in `L`: given such a basis, `W` is the `L`-span of `b`;
  conversely the image of an `L`-basis of `W` is such a basis (`dim_L W = dim_K V` is finite).
* `main` states that the answer is yes.
-/

namespace OMA.S_mo_334834

/-- `E` is a `k`-subalgebra of `End_K(V)` (`k` the center of `K`) which is a commutative field. -/
def IsCentralSubfield {K V : Type} [DivisionRing K] [AddCommGroup V] [Module K V]
    (E : Subring (Module.End K V)) : Prop :=
  (∀ c ∈ Subring.center K, ∃ e ∈ E, ∀ v : V, e v = c • v) ∧
  (1 : Module.End K V) ≠ 0 ∧
  (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧
  (∀ a ∈ E, a ≠ 0 → ∃ b ∈ E, a * b = 1)

/-- `L` is a commutative subfield of `K` containing the center of `K`. -/
def IsCommSubfield {K : Type} [DivisionRing K] (L : Subfield K) : Prop :=
  (Subring.center K : Set K) ⊆ L ∧ ∀ a ∈ L, ∀ b ∈ L, a * b = b * a

/-- There is an isomorphism `V ≃ K ⊗_L W` under which `E` lies in the image of `End_L(W)`:
some `K`-basis `b` of `V` is such that every `e ∈ E` has its matrix in `b` with entries in `L`. -/
def DescendsTo {K V : Type} [DivisionRing K] [AddCommGroup V] [Module K V]
    (L : Subfield K) (E : Subring (Module.End K V)) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) K V), ∀ e ∈ E, ∀ i : Fin n,
    ∃ c : Fin n → K, (∀ j, c j ∈ L) ∧ e (b i) = ∑ j, c j • b j

/-- Every commutative `k`-subalgebra field `E` of `End_K(V)` descends to a commutative subfield
`L` of `K` containing `k`. -/
theorem main :
    ∀ (K V : Type) [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (E : Subring (Module.End K V)),
      IsCentralSubfield E → ∃ L : Subfield K, IsCommSubfield L ∧ DescendsTo L E := by
  sorry

end OMA.S_mo_334834
