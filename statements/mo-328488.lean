import Mathlib

namespace OMA.S_mo_328488

open Complex Matrix

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def phase (n : ℕ) : ℂ := exp (2 * (Real.pi : ℂ) / n * I)

/-- Indices are residues modulo n, so residue 0 denotes index n. The proposed
Fourier characterization asks whether simultaneous unitary equivalence to the
clock and shift follows from the two families of nth-power identities. -/
theorem main :
    ∀ (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (U : Fin n → Square n),
      0 < r →
      (∀ k, U k ^ n = 1) →
      (∀ l : Fin n, ((exp ((Real.pi : ℂ) / r * I) /
        (Real.sqrt n : ℂ)) • (∑ k : Fin n, phase n ^ (k.val * l.val) • U k)) ^ n = 1) →
      ∃ P : Square n, Pᴴ * P = 1 ∧ P * Pᴴ = 1 ∧
        U ⟨1, by omega⟩ = P * diagonal (fun j => phase n ^ j.val) * Pᴴ ∧
        U ⟨2 % n, Nat.mod_lt _ (by omega)⟩ =
          P * of (fun i j => if j.val = (i.val + 1) % n then 1 else 0) * Pᴴ := by
  sorry

end OMA.S_mo_328488
