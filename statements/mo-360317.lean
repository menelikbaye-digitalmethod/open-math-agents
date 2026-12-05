import Mathlib

/-!
# The quarter bound for primorial moduli simplifies and is eventually worse

Source: https://mathoverflow.net/questions/360317.
The squarefree divisor of a primorial is indexed by its subset of primes.
The two factors in the divisor sum of bound (2) are written primewise.
-/
namespace OMA.S_mo_360317
open Finset Filter

noncomputable def density (s : Finset ℕ) : ℝ := ∏ p ∈ s, ((p : ℝ)-1) / p
noncomputable def modulus (s : Finset ℕ) : ℝ := ∏ p ∈ s, (p : ℝ)
noncomputable def weightA (p : ℕ) : ℝ := (p : ℝ) ^ 2 / ((p : ℝ)-1)^2
noncomputable def weightB (p : ℕ) : ℝ := (p : ℝ) * ((p : ℝ)-2) / ((p : ℝ)-1)^2
noncomputable def quarter (s : Finset ℕ) : ℝ :=
  modulus s * density s ^ 2 / 4 *
    ∑ t ∈ s.powerset.erase ∅, (∏ p ∈ t, weightA p) * ∏ p ∈ s \ t, weightB p

noncomputable def primesFor (h c : ℝ) : Finset ℕ := Nat.primesLE ⌊h ^ c⌋₊

theorem main :
    (∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → 2 ∈ s →
      quarter s = modulus s * density s * 2 ^ s.card / 4) ∧
    (∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ h : ℝ in atTop,
      modulus (primesFor h c) * h * density (primesFor h c) < quarter (primesFor h c)) ∧
    (∀ c : ℝ, c ≤ 0 → ∀ h : ℝ, 1 ≤ h →
      primesFor h c = ∅ ∧ quarter (primesFor h c) = 0 ∧
      quarter (primesFor h c) < modulus (primesFor h c) * h * density (primesFor h c)) := by
  sorry

end OMA.S_mo_360317
