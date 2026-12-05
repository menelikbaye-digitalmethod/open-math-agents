import Mathlib

/-!
# Unordered configuration space with non-distinct points

Source: https://mathoverflow.net/questions/458240
Credit: @marcusbuffett
-/

namespace OMA.S_mo_458240

open scoped BigOperators

/-- Quotient by coordinate permutations, including configurations with
repeated coordinates. -/
def permutationSetoid (X : Type*) (n : ℕ) : Setoid (Fin n → X) where
  r x y := ∃ σ : Equiv.Perm (Fin n), ∀ i, x i = y (σ i)
  iseqv :=
    ⟨fun x => ⟨1, fun _ => rfl⟩,
      fun ⟨σ, h⟩ => ⟨σ.symm, fun i => by simpa using (h (σ.symm i)).symm⟩,
      fun ⟨σ, h⟩ ⟨τ, g⟩ => ⟨σ.trans τ, fun i => (h i).trans (g (σ i))⟩⟩

/-- A contraction of the underlying space descends to every symmetric
power. In particular the unordered configuration space of the plane,
with collisions allowed, is contractible and has trivial fundamental group. -/
theorem main : ∀ (n : ℕ) (_ : 0 < n),
    (∀ (X : Type*) [TopologicalSpace X] [ContractibleSpace X],
      ContractibleSpace (Quotient (permutationSetoid X n))) ∧
    (∀ x : Quotient (permutationSetoid (ℝ × ℝ) n),
      Subsingleton (FundamentalGroup _ x)) := by
  sorry

end OMA.S_mo_458240
