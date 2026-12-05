import Mathlib

namespace OMA.S_mo_32775

open Polynomial

/-- Gaussian binomial coefficients, using the q-Pascal recurrence. -/
noncomputable def gaussian (q : ℂ) : ℕ → ℕ → ℂ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j + 1 => gaussian q n j + q ^ (j + 1) * gaussian q n (j + 1)

/-- Cigler's Rogers–Szegő example of an operator deformation of a polynomial family. -/
theorem main : ∀ s : ℂ, ∃ (p : ℕ → Polynomial ℂ)
    (B : ℂ → Module.End ℂ (Polynomial ℂ)),
    (∀ n, p n = (X + C s) ^ n) ∧
    (∀ f, B 1 f = X * f) ∧
    ∀ (q : ℂ) (n j : ℕ),
      ((aeval (B q) (p n)) (1 : Polynomial ℂ)).coeff j =
        gaussian q n j * s ^ (n - j) := by
  sorry

end OMA.S_mo_32775
