import Mathlib

/-!
# Do the displayed configurations exhaust the torus zeros of a Schur polynomial?

Source: https://mathoverflow.net/questions/280610
Credit: @tewald2024

The first question is stated in its angle coordinates, with both endpoints of
the interval included. The dual Jacobi–Trudi determinant evaluates the Schur
polynomial even when some coordinates coincide. Indices in Lean start at zero.
-/

namespace OMA.S_mo_280610

noncomputable section

def elementary {n : ℕ} (z : Fin n → ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k.toNat, ∏ j ∈ s, z j
  else 0

def columnHeight {n : ℕ} (l : Fin n → ℕ) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun j => i < l j).card

def schur {m : ℕ} (l : Fin (m+1) → ℕ) (z : Fin (m+1) → ℂ) : ℂ :=
  Matrix.det (fun i j : Fin (l 0) =>
    elementary z ((columnHeight l i.val : ℤ) - i.val + j.val))

def exponent {m : ℕ} (l : Fin (m+1) → ℕ) (i : Fin (m+1)) : ℕ :=
  l i + (m - i.val)

theorem main :
    ∀ (m : ℕ) (l : Fin (m+1) → ℕ), Antitone l → l (Fin.last m) = 0 →
      Finset.univ.gcd (exponent l) = 1 →
      ∀ θ : Fin (m+1) → ℝ, (∀ j, θ j ∈ Set.Icc 0 (2 * Real.pi)) →
        (schur l (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) = 0 ↔
          ∃ i : Fin (m+1), i.val + 1 ≤ l i ∧ ∀ k : Fin (m+1),
            θ k = 2 * Real.pi * (k.val + 1 : ℕ) / (exponent l i : ℝ)) := by
  sorry

end

end OMA.S_mo_280610
