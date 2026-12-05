import Mathlib

/-!
# Derived subgroups of 2-adic congruence subgroups of `SL₂(ℤ₂)`

Source: https://mathoverflow.net/questions/434128

For a prime `p` and `r ≥ 1`, let `Γ_r` be the kernel of the reduction map
`SL₂(ℤ_p) → SL₂(ℤ_p / p^r ℤ_p)`. For odd `p`, the derived subgroup `[Γ_r, Γ_r]` equals `Γ_{2r}`,
whereas for `p = 2` it is strictly smaller. This file states the exact characterization of
`[Γ_r, Γ_r]` for `p = 2` and every `r ≥ 1`:
* for `r = 1`: `M ∈ Γ_2` with `16 ∣ M₀₁ - 2 (M₀₀ - 1)` and `16 ∣ M₁₀ - 2 (M₀₀ - 1)`;
* for `r ≥ 2`: `M ∈ Γ_{2r}` with `2^{2r+1} ∣ M₀₁` and `2^{2r+1} ∣ M₁₀`.
-/

namespace OMA.S_mo_434128

/-- The `r`-th principal congruence subgroup of `SL₂(ℤ₂)`. -/
noncomputable def Gamma (r : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ_[2]) :=
  MonoidHom.ker (Matrix.SpecialLinearGroup.map (PadicInt.toZModPow r))

/-- The exact derived subgroup `[Γ_r, Γ_r]` inside `SL₂(ℤ₂)` for `r ≥ 1`. -/
def H (r : ℕ) : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ_[2]) :=
  if r = 1 then
    {M | M ∈ Gamma 2 ∧
      (16 : ℤ_[2]) ∣ (M 0 1 - 2 * (M 0 0 - 1)) ∧
      (16 : ℤ_[2]) ∣ (M 1 0 - 2 * (M 0 0 - 1))}
  else
    {M | M ∈ Gamma (2 * r) ∧
      (2 : ℤ_[2]) ^ (2 * r + 1) ∣ M 0 1 ∧
      (2 : ℤ_[2]) ^ (2 * r + 1) ∣ M 1 0}

/-- Exact characterization of `[Γ_r, Γ_r]` in `SL₂(ℤ₂)` for all `r ≥ 1`. -/
theorem main :
    ∀ r : ℕ, 1 ≤ r →
      ((⁅Gamma r, Gamma r⁆ :
        Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ_[2])) :
        Set (Matrix.SpecialLinearGroup (Fin 2) ℤ_[2])) = H r := by
  sorry

end OMA.S_mo_434128
