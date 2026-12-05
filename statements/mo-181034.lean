import Mathlib

namespace OMA.S_mo_181034

/-- https://mathoverflow.net/questions/181034
A periodic group whose finite subgroups all have order at most M has exponent
dividing M!. Indeed, each cyclic subgroup is finite and has bounded order.
This gives a necessary condition rather than constructing an example.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (G : Type*) [Group G] (M : ℕ),
    (∀ g : G, IsOfFinOrder g) →
    (∀ H : Subgroup G, (H : Set G).Finite → Nat.card H ≤ M) →
    ∀ g : G, g ^ M.factorial = 1 := by
  sorry

end OMA.S_mo_181034