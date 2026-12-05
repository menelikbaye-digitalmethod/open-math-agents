import Mathlib
/-! # Orthogonality relation in irreducible representations
https://mathoverflow.net/questions/485420 -/
namespace OMA.S_mo_485420
open Matrix
variable {G K n : Type*} [Group G] [Fintype G] [Field K] [Fintype n] [DecidableEq n]
/-- Commutant of the embedded matrices in K-coordinates. -/
def commutes (T : G →* Matrix n n K) (A : Matrix n n K) : Prop := ∀ g, T g * A = A * T g
/-- The normalized entry correlations are determined by linear equations involving only the commutant, in any K-basis of the block realization. -/
theorem main : ∀ (T : G →* Matrix n n K), (Fintype.card G : K) ≠ 0 →
  (∀ U : Submodule K (n → K), (∀ g (v : n → K), v ∈ U → (T g).mulVec v ∈ U) → U = ⊥ ∨ U = ⊤) →
  ∀ (j l : n) (A : Matrix n n K),
    (∀ i k, A i k = (∑ g : G, T g i j * T g⁻¹ l k) / (Fintype.card G : K)) ↔
    commutes T A ∧ (∀ B, commutes T B → (A * B).trace = B l j) := by sorry
end OMA.S_mo_485420
