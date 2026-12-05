import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1

-- Reduction ERH.extended_riemann_hypothesis.R2.H3.R1.H4.R1.H2.R1 of step ERH.extended_riemann_hypothesis.R2.H3.R1.H4.R1.H2

/-!
# Schwarz Reflection Symmetry for Dedekind Zeta Continuations

Reduces `ERH.extended_riemann_hypothesis.R2.H3.R1.H4.R1.H2` (zero-freeness of Dedekind zeta
continuations in the right half of the critical strip `1 / 2 < Re s < 1`) to the upper half-strip
`0 ≤ Im s` via the Schwarz reflection principle:

* `H1`: every Dedekind zeta continuation `Z` of a number field `K` (`ERH.IsDedekindZeta K Z`)
  satisfies `Z (star s) = star (Z s)` for all `s ≠ 1`, proved via the identity theorem from the
  real Dirichlet coefficients of `NumberField.dedekindZeta K` on `1 < Re s`.
* `H2`: zero-freeness of `Z` in the upper right half-strip `1 / 2 < Re s < 1` and `0 ≤ Im s`
  for the remaining non-cyclotomic number fields of degree `> 2` without global complex conjugation.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1

/-- Schwarz reflection for Dedekind zeta continuations: `Z (star s) = star (Z s)` away from `1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ),
    ERH.IsDedekindZeta K Z → ∀ s : ℂ, s ≠ 1 → Z (star s) = star (Z s)

/-- Zero-freeness in the upper right half-strip `1 / 2 < Re s < 1`, `0 ≤ Im s` for the remaining
number fields of step `R2.H3.R1.H4.R1.H2`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K →
    (¬ ∃ n : ℕ, 0 < n ∧ Nonempty (K →ₐ[ℚ] CyclotomicField n ℚ)) →
    (¬ ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x)) →
    ∀ Z : ℂ → ℂ, ERH.IsDedekindZeta K Z →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → Z s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1.H2 := by
  intro hrefl hupper K _ _ hdeg hcyc hconj Z hZ s hre1 hre2
  by_cases him : 0 ≤ s.im
  · exact hupper K hdeg hcyc hconj Z hZ s hre1 hre2 him
  · have hs1 : s ≠ 1 := fun h => by simp [h] at hre2
    have hre1' : 1 / 2 < (star s).re := by simpa [Complex.star_def] using hre1
    have hre2' : (star s).re < 1 := by simpa [Complex.star_def] using hre2
    have him' : 0 ≤ (star s).im := by
      rw [Complex.star_def, Complex.conj_im]
      linarith
    have hne := hupper K hdeg hcyc hconj Z hZ (star s) hre1' hre2' him'
    rw [hrefl K Z hZ s hs1] at hne
    intro hz
    exact hne (by simp [hz])

end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1
