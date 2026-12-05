import Mathlib

/-! # Riemann-Hilbert correspondence over nodal curve
https://mathoverflow.net/questions/284413

Local additive (de Rham) model: the two residues on the normalization are
opposite ordered compositions. In branch frames these are exactly the two
components of the cotangent moment map for the one-arrow quiver: the reverse
arrow pairs by trace with infinitesimal variations of the forward arrow.
-/
namespace OMA.S_mo_284413

open Matrix

theorem main : ∀ (m n : ℕ) [NeZero m] [NeZero n]
    (u : Matrix (Fin n) (Fin m) ℂ) (v : Matrix (Fin m) (Fin n) ℂ)
    (R : Matrix (Fin m) (Fin m) ℂ) (S : Matrix (Fin n) (Fin n) ℂ),
    (R = v * u ∧ S = -(u * v)) ↔
    ∀ (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ),
      (R * A).trace + (S * B).trace = (v * (u * A - B * u)).trace := by sorry

end OMA.S_mo_284413
