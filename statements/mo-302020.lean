import Mathlib

/-!
# Fibre restriction and Leray-Hirsch theorem

Let `ℂP^h → E → B` be a bundle that is cohomologically trivial via the Leray-Hirsch theorem,
so `H^*(B) ⊗ H^*(ℂP^h) ≃ H^*(E)` via `α ⊗ μ^k ↦ π^*(α) ⌣ χ^k` where
`H^*(ℂP^h) ≅ ℤ[μ]/(μ^{h+1})` and `χ ∈ H^2(E)` restricts to `μ` on each fibre.

If `ϑ ∈ H^{2s}(E)` satisfies `i_x^*(ϑ) = μ^s` for fibre inclusions `i_x`, can we conclude
`ϑ = χ^s`? The answer is NO in general:
1. For any `1 ≤ s ≤ h` in a Leray-Hirsch cohomology setup with connected base (`H^0(B) = ℤ`),
   `i^*(ϑ) = μ^s → ϑ = χ^s` holds for all `ϑ ∈ H^{2s}(E)` if and only if `H^{2j}(B) = 0` for
   all `1 ≤ j ≤ s`.
2. For all `h ≥ 1` and `1 ≤ s ≤ h`, the product model `S^2 × ℂP^h → S^2` exhibits an explicit
   class `ϑ = 1 ⊗ μ^s + α ⊗ μ^{s-1} ∈ H^{2s}(E)` satisfying `i^*(ϑ) = μ^s` and `ϑ ≠ χ^s`.

Source: https://mathoverflow.net/questions/302020
-/

namespace OMA.S_mo_302020

noncomputable section

/-- The cohomology ring `ℤ[μ] / (μ^{h+1})` of `ℂP^h`. -/
abbrev CPnCohomology (h : ℕ) : Type :=
  Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (h + 1)}

/-- The generator `μ ∈ H^2(ℂP^h)`. -/
def muClass (h : ℕ) : CPnCohomology h :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (h + 1)}) Polynomial.X

/-- Algebraic Leray-Hirsch data for an `ℕ`-graded cohomology ring `H_E` of a `ℂP^h`-bundle
over a connected graded base `H_B`. -/
def IsLerayHirsch (h : ℕ) (H_B : Type*) [CommRing H_B] (B_deg : ℕ → AddSubgroup H_B)
    (H_E : Type*) [CommRing H_E] (E_deg : ℕ → AddSubgroup H_E)
    (π_star : H_B →+* H_E) (χ : H_E) (i_star : H_E →+* CPnCohomology h) : Prop :=
  (∀ α : H_B, α ∈ B_deg 0 → ∃ c : ℤ, α = (c : H_B)) ∧
  (∀ (d : ℕ) (α : H_B), α ∈ B_deg d → π_star α ∈ E_deg d) ∧
  χ ∈ E_deg 2 ∧
  (∀ ϑ : H_E, ∃! α : Fin (h + 1) → H_B, ϑ = ∑ k : Fin (h + 1), π_star (α k) * χ ^ k.1) ∧
  i_star χ = muClass h ∧
  (∀ (d : ℕ) (α : H_B), 0 < d → α ∈ B_deg d → i_star (π_star α) = 0)

theorem main :
    (∀ {H_B H_E : Type*} [CommRing H_B] [CommRing H_E]
      (B_deg : ℕ → AddSubgroup H_B) [GradedRing B_deg]
      (E_deg : ℕ → AddSubgroup H_E) [GradedRing E_deg]
      (h s : ℕ) (π_star : H_B →+* H_E) (χ : H_E) (i_star : H_E →+* CPnCohomology h),
      1 ≤ s → s ≤ h →
      IsLerayHirsch h H_B B_deg H_E E_deg π_star χ i_star →
      ((∀ ϑ : H_E, ϑ ∈ E_deg (2 * s) → i_star ϑ = muClass h ^ s → ϑ = χ ^ s) ↔
        ∀ j ∈ Finset.Icc 1 s, Subsingleton (B_deg (2 * j)))) ∧
    (∀ (h s : ℕ), 1 ≤ s → s ≤ h →
      ∃ (H_B : Type) (_ : CommRing H_B) (B_deg : ℕ → AddSubgroup H_B) (_ : GradedRing B_deg)
        (H_E : Type) (_ : CommRing H_E) (E_deg : ℕ → AddSubgroup H_E) (_ : GradedRing E_deg)
        (π_star : H_B →+* H_E) (χ : H_E) (i_star : H_E →+* CPnCohomology h) (ϑ : H_E),
        IsLerayHirsch h H_B B_deg H_E E_deg π_star χ i_star ∧
        ϑ ∈ E_deg (2 * s) ∧ i_star ϑ = muClass h ^ s ∧ ϑ ≠ χ ^ s) := by
  sorry

end

end OMA.S_mo_302020
