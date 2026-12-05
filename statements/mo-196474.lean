import Mathlib

/-! Source: https://mathoverflow.net/questions/196474 (odd primes). -/

namespace OMA.S_mo_196474

abbrev Lattice (p n : ℕ) [Fact p.Prime] := Submodule ℤ_[p] (Fin n → ℚ_[p])

def Full {p n : ℕ} [Fact p.Prime] (L : Lattice p n) : Prop :=
  Module.Finite ℤ_[p] L ∧ Submodule.span ℚ_[p] (L : Set (Fin n → ℚ_[p])) = ⊤

def Related {p n : ℕ} [Fact p.Prime] (u : Fin n → ℚ_[p]ˣ) (L L' : Lattice p n) : Prop :=
  ∀ x : Fin n → ℚ_[p], x ∈ L ↔ (fun i => (u i : ℚ_[p]) * x i) ∈ L'

theorem main : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ (n : ℕ) (L L' : Lattice p n),
    Full L → Full L' → (∀ u, Related u L L ↔ Related u L' L') →
    ∃ u, Related u L L' := by sorry

end OMA.S_mo_196474
