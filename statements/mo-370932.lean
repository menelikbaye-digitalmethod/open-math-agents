import Mathlib

/-! # A silly doubt on Log structures
https://mathoverflow.net/questions/370932

Use the explicit stalk description of the associated log structures. At any point,
with local ring R, the only chart element mapping to a unit is zero, so logification
adjoins the units as a direct factor. The same description and maps apply to the
charts themselves when the two ranks coincide. Rank one is written as ℕ^(Fin 1).
-/
namespace OMA.S_mo_370932

abbrev Log (R : Type*) [CommRing R] (r : ℕ) := Rˣ × Multiplicative (Fin r → ℕ)

noncomputable def alpha {R : Type*} [CommRing R] {r : ℕ} (x : Log R r) : R :=
  if x.2.toAdd = 0 then (x.1 : R) else 0

theorem main : ∀ (R : Type*) [CommRing R] [Nontrivial R] (r : ℕ), 0 < r →
    ( (∃ e : Log R 1 ≃* Log R r, ∀ x, alpha (e x) = alpha x) ↔ r = 1 ) := by sorry

end OMA.S_mo_370932
