import Mathlib

/-!
# An entourage description of the final uniformity

Source: https://mathoverflow.net/questions/471104
Credit: @marcusbuffett

For any family of maps from uniform spaces to a set, the final
uniformity consists of the relations that contain the first term of a
sequence of symmetric, reflexive relations whose pullbacks are
entourages. The relational square of every successor term must be
contained in its predecessor.
-/

namespace OMA.S_mo_471104

open Filter
open scoped SetRel Uniformity

universe u v w

def IsEntourageChain {X : Type u} {I : Type v} {Y : I → Type w}
    (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X)
    (E : ℕ → SetRel X X) : Prop :=
  (∀ n x, (x, x) ∈ E n) ∧
  (∀ n x y, (x, y) ∈ E n → (y, x) ∈ E n) ∧
  (∀ n, E (n + 1) ○ E (n + 1) ⊆ E n) ∧
  ∀ n i, (fun p : Y i × Y i => (f i p.1, f i p.2)) ⁻¹' E n ∈ @uniformity (Y i) (U i)

theorem main :
    ∀ (X : Type u) (I : Type v) (Y : I → Type w)
      (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X),
      ∃ V : UniformSpace X,
        (∀ i, @UniformContinuous (Y i) X (U i) V (f i)) ∧
        (∀ W : UniformSpace X, (∀ i, @UniformContinuous (Y i) X (U i) W (f i)) →
          @uniformity X V ≤ @uniformity X W) ∧
        ∀ R : SetRel X X, R ∈ @uniformity X V ↔
          ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R := by
  sorry

end OMA.S_mo_471104
