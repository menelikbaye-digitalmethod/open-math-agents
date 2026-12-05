import Mathlib

namespace OMA.S_mo_250201

/-- A lattice is a finite positive power of the real chain exactly when finitely
many real lattice homomorphisms separate its points and realize all one- and
two-coordinate prescriptions. -/
theorem main : ∀ (L : Type*) [Lattice L],
    (∃ n : ℕ, Nonempty (L ≃o (Fin (n + 1) → ℝ))) ↔
    ∃ (n : ℕ) (f : Fin (n + 1) → LatticeHom L ℝ),
      Function.Injective (fun x i => f i x) ∧
      (∀ i, Function.Surjective (f i)) ∧
      ∀ i j, i ≠ j → ∀ a b : ℝ, ∃ x, f i x = a ∧ f j x = b := by
  sorry

end OMA.S_mo_250201
