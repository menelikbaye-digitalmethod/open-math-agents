import Mathlib

/-!
# Monotonicity of the rank of finitely generated closed sublattices

Source: https://mathoverflow.net/questions/468398
Credit: @CydeWeys

Let `E` be a Banach lattice and let `F ⊆ E` be a closed (vector) sublattice. A subset
`G ⊆ F` generates `F` if `F` is the intersection of all closed sublattices of `E`
containing `G`. The sublattice `F` is finitely generated if it admits a finite generator `G`,
and its rank `rank F` is the minimum cardinality of such a generator.

The question asks whether `rank` is monotone under inclusion: for finitely generated closed
sublattices `F₁ ⊆ F₂` of `E`, does `rank F₁ ≤ rank F₂` always hold?
-/

namespace OMA.S_mo_468398

/-- A closed vector sublattice of a Banach lattice `E`: a topologically closed linear subspace
closed under `⊔` and `⊓`. -/
structure ClosedSublattice (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] where
  carrier : Set E
  isClosed' : IsClosed carrier
  zero_mem' : (0 : E) ∈ carrier
  add_mem' : ∀ {x y}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  smul_mem' : ∀ (c : ℝ) {x}, x ∈ carrier → c • x ∈ carrier
  sup_mem' : ∀ {x y}, x ∈ carrier → y ∈ carrier → x ⊔ y ∈ carrier
  inf_mem' : ∀ {x y}, x ∈ carrier → y ∈ carrier → x ⊓ y ∈ carrier

/-- A subset `G ⊆ F.carrier` generates `F` if `F` equals the intersection of all closed
sublattices of `E` containing `G`. -/
def IsGenerator {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    (F : ClosedSublattice E) (G : Set E) : Prop :=
  G ⊆ F.carrier ∧
    F.carrier = ⋂ (H : ClosedSublattice E) (_ : G ⊆ H.carrier), H.carrier

/-- A closed sublattice `F` is finitely generated if it has a finite generating set. -/
def IsFinitelyGenerated {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    (F : ClosedSublattice E) : Prop :=
  ∃ G : Finset E, IsGenerator F (G : Set E)

/-- The rank of a finitely generated closed sublattice `F` is the minimum cardinality of a
finite generator of `F`. -/
noncomputable def rank {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    (F : ClosedSublattice E) : ℕ :=
  sInf {k : ℕ | ∃ G : Finset E, G.card = k ∧ IsGenerator F (G : Set E)}

/-- MathOverflow 468398: monotonicity of the rank of finitely generated closed sublattices. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Lattice E]
      [IsOrderedAddMonoid E] [PosSMulMono ℝ E],
      (∀ x y : E, x ⊔ (-x) ≤ y ⊔ (-y) → ‖x‖ ≤ ‖y‖) →
      ∀ (F₁ F₂ : ClosedSublattice E),
        IsFinitelyGenerated F₁ → IsFinitelyGenerated F₂ → F₁.carrier ⊆ F₂.carrier →
        rank F₁ ≤ rank F₂ := by
  sorry

end OMA.S_mo_468398
