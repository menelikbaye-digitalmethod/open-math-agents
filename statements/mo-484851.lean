import Mathlib

/-!
# Poisson summation formula for Dirichlet character on congruence class

Source: https://mathoverflow.net/questions/484851

Use the common period q r to separate the character and the congruence
condition, including when q and r are not coprime. For a Schwartz test
function, Poisson summation then gives one Fourier series for each
allowed residue, with the shift recorded by its Fourier phase.
-/

namespace OMA.S_mo_484851

open scoped SchwartzMap FourierTransform BigOperators

theorem main : ∀ (q r : ℕ) (_hq : 0 < q) (_hr : 0 < r)
    (b : ℤ) (χ : DirichletCharacter ℂ q) (F : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X),
    let L := q * r
    let c : ℝ := L / X
    let f : ℝ → ℂ := fun u => F (c * u)
    (∑' n : ℤ, if n % (r : ℤ) = b % (r : ℤ) then χ (n : ZMod q) * F (n / X) else 0) =
      ∑ a : Fin L, if (a : ℤ) % (r : ℤ) = b % (r : ℤ) then
        χ ((a : ℕ) : ZMod q) *
          ∑' k : ℤ, 𝓕 f k * fourier k ((((a : ℕ) : ℝ) / (L : ℝ)) : UnitAddCircle)
      else 0 := by
  sorry

end OMA.S_mo_484851
