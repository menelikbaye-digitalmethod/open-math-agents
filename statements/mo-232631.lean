import Mathlib

/-! # Skew zonal polynomials, skew zonal spherical functions, and combinatorics
https://mathoverflow.net/questions/232631 -/

namespace OMA.S_mo_232631

/-- Power-sum indices, with multiset addition representing multiplication. -/
abbrev Part := Multiset ℕ+

def degree (ρ : Part) : ℕ := (ρ.map (fun i : ℕ+ => (i : ℕ))).sum

def z (ρ : Part) : ℚ := ∏ i ∈ ρ.toFinset, (i : ℚ) ^ ρ.count i * (ρ.count i).factorial

def psNorm (α : ℚ) (ρ : Part) : ℚ := z ρ * α ^ ρ.card

def scale (ρ : Part) : ℚ := (degree ρ).factorial * 2 ^ (degree ρ - ρ.card) / z ρ

/-- Test the defining adjoint relation on every power sum. -/
def skewCondition (α : ℚ) (M L S : Part →₀ ℚ) : Prop :=
  ∀ ν, S ν * psNorm α ν = ∑ ρ ∈ M.support, M ρ * (L (ρ + ν) * psNorm α (ρ + ν))

/-- A partition sum using ordinary spherical-function tables `A` (inner) and
`B` (outer). `α=2` is the zonal Jack product; `α=1` gives the Hall product. -/
theorem main : ∀ (α : ℚ) (_ : α ≠ 0) (m k : ℕ)
    (A B : Part →₀ ℚ),
    (∀ ρ ∈ A.support, degree ρ = m) →
    (∀ σ ∈ B.support, degree σ = m + k) →
    ∀ (inner outer skew : Part →₀ ℚ),
    (∀ ρ, inner ρ = scale ρ * A ρ) →
    (∀ σ, outer σ = scale σ * B σ) →
    skewCondition α inner outer skew →
    ∀ ν, degree ν = k →
      skew ν / scale ν =
        ((m + k).factorial : ℚ) / k.factorial *
          ∑ ρ ∈ A.support, scale ρ * A ρ *
            (2 ^ m * (α / 2) ^ ρ.card * B (ρ + ν)) := by sorry

end OMA.S_mo_232631
