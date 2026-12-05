import Mathlib

/-!
# MathOverflow 432388: Ordered-union ultrafilters inside ordered-union coideals

https://mathoverflow.net/questions/432388 asks whether under the continuum
hypothesis every ordered-union coideal contains an ordered-union ultrafilter.
-/

namespace OMA.S_mo_432388

abbrev FIN := {s : Finset ℕ // s.Nonempty}

def ordered (blocks : ℕ → FIN) : Prop :=
  ∀ i : ℕ, ∀ x ∈ (blocks i).val, ∀ y ∈ (blocks (i + 1)).val, x < y

def finiteUnions (blocks : ℕ → FIN) : Set FIN :=
  {s | ∃ ids : Finset ℕ, ids.Nonempty ∧ s.val = ids.biUnion (fun i => (blocks i).val)}

def coideal (H : Set (Set FIN)) : Prop :=
  H.Nonempty ∧
  (∀ X ∈ H, Set.Infinite X) ∧
  (∀ ⦃X Y⦄, X ∈ H → X ⊆ Y → Y ∈ H) ∧
  (∀ X Y : Set FIN, X ∪ Y ∈ H → X ∈ H ∨ Y ∈ H)

def unionBase (H : Set (Set FIN)) : Prop :=
  ∀ X ∈ H, ∃ blocks : ℕ → FIN, ordered blocks ∧
    finiteUnions blocks ∈ H ∧ finiteUnions blocks ⊆ X

theorem main :
    Cardinal.mk ℝ = Cardinal.aleph 1 →
      ∀ H : Set (Set FIN), coideal H → unionBase H →
        ∃ U : Ultrafilter FIN,
          (∀ X ∈ U.toFilter, X ∈ H) ∧ unionBase {X | X ∈ U.toFilter} := by
  sorry

end OMA.S_mo_432388
