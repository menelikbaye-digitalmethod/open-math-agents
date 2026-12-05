import Mathlib

/-!
# An infinite Δ-system lemma for meet semilattices

Source: https://mathoverflow.net/questions/326332

An infinite family in a meet semilattice has an infinite constant-meet subfamily
if its members' principal ideals are finite and uniformly bounded in size.
Send an element to its principal ideal: this is injective and carries meets to
intersections, so the finite-set Δ-system argument extends to this setting.
-/

namespace OMA.S_mo_326332

theorem main :
    ∀ (P : Type) [SemilatticeInf P] (F : Set P) (k : ℕ), F.Infinite →
      (∀ x ∈ F, ∃ s : Finset P, (s : Set P) = Set.Iic x ∧ s.card ≤ k) →
      ∃ T ⊆ F, T.Infinite ∧ ∃ r : P, T.Pairwise (fun x y => x ⊓ y = r) := by
  sorry

end OMA.S_mo_326332
