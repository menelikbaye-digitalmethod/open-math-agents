import Mathlib

namespace OMA.S_mo_223661

noncomputable def zernikePoch (a : ℝ) (k : ℕ) : ℝ :=
  Finset.prod (Finset.range k) (fun i => a + (i : ℝ))

noncomputable def zernikeHypergeom (a b c x : ℝ) (N : ℕ) : ℝ :=
  Finset.sum (Finset.range (N + 1))
    (fun k => (zernikePoch a k * zernikePoch b k /
        (zernikePoch c k * (Nat.factorial k : ℝ))) * x ^ k)

noncomputable def zernike4 (n l : ℕ) (ρ : ℝ) : ℝ :=
  if Even (n - l) then
    let α := (n - l) / 2
    let β := (n + l) / 2
    (-1 : ℝ) ^ α * Real.sqrt ((2 * n + 4 : ℕ) : ℝ) *
      (Nat.choose (β + 1) α : ℝ) * ρ ^ l *
      zernikeHypergeom (-(α : ℝ)) ((β : ℝ) + 2) ((l : ℝ) + 2) (ρ ^ 2) α
  else 0

noncomputable def zernike2 (n l : ℕ) (ρ : ℝ) : ℝ :=
  if Even (n - l) then
    let α := (n - l) / 2
    let β := (n + l) / 2
    (-1 : ℝ) ^ α * Real.sqrt ((2 * n + 2 : ℕ) : ℝ) *
      (Nat.choose β α : ℝ) * ρ ^ l *
      zernikeHypergeom (-(α : ℝ)) ((β : ℝ) + 1) ((l : ℝ) + 1) (ρ ^ 2) α
  else 0

theorem main :
    ∀ (n l : ℕ), l ≤ n → Even (n - l) → ∀ (ρ : ℝ), ρ ≠ 0 →
      zernike4 n l ρ = zernike2 (n + 1) (l + 1) ρ / ρ := by
  sorry

end OMA.S_mo_223661
