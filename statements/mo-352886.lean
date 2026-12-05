import Mathlib

/-!
# A large subset of ℤ_{p²}^4 whose dot products miss a residue

Source: https://mathoverflow.net/questions/352886
Credit: @t1c1

For a prime `p` let `ℤ_{p²}` be the residues modulo `p²`, and for `E ⊆ ℤ_{p²}^4` let
`Π(E) = {x · y : x, y ∈ E}` with `x · y = x₁y₁ + x₂y₂ + x₃y₃ + x₄y₄`. The question asks whether,
for `d = 4`, there is a subset `E ⊆ ℤ_{p²}^4` with `|E| > c p^7`, `c` a small positive constant,
such that `Π(E) ≠ ℤ_{p²}`. This file states that there is, with one constant `c > 0` for every
prime `p`.

Conventions: `c` does not depend on `p`; `p` ranges over all primes. The title writes `ℤ_p` and the
body `ℤ_{p²}`; the body is followed.
-/

namespace OMA.S_mo_352886

/-- `Π(E) = {x · y : x, y ∈ E}` for `E ⊆ ℤ_m^4`. -/
def dotSet {m : ℕ} (E : Finset (Fin 4 → ZMod m)) : Set (ZMod m) :=
  {t | ∃ x ∈ E, ∃ y ∈ E, ∑ i, x i * y i = t}

theorem main : ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime →
    ∃ E : Finset (Fin 4 → ZMod (p ^ 2)), c * (p : ℝ) ^ 7 < (E.card : ℝ) ∧ dotSet E ≠ Set.univ := by
  sorry

end OMA.S_mo_352886
