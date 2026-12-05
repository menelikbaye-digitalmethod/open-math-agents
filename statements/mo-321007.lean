import Mathlib

/-! Explicit symmetry adapted basis for the symmetric square of the standard representation.
https://mathoverflow.net/questions/321007 -/
namespace OMA.S_mo_321007

abbrev Standard (n : ℕ) := LinearMap.ker (∑ i : Fin n, LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) i)

/-- Underlying coordinate space of the exterior square, in the wedge basis
of pairs of distinct standard basis vectors (from any ordered basis of the
standard module). The hook Specht module `(n-2,1,1)` is itself this exterior square. -/
abbrev WedgeCoords (n : ℕ) := {p : Fin (n-1) × Fin (n-1) // p.1 < p.2} → ℚ

/-- Necessary underlying vector-space isomorphism for the displayed adapted basis. -/
theorem main : ∀ n : ℕ, 4 ≤ n → Nonempty
    (TensorProduct ℚ (Standard n) (Standard n) ≃ₗ[ℚ]
      (WedgeCoords n × ℚ × Standard n × WedgeCoords n)) := by
  sorry
end OMA.S_mo_321007
