import Mathlib

/-!
# A complete Tate Huber ring is Banachizable (maybe not)?

Source: https://mathoverflow.net/questions/344844
Credit: @marcusbuffett
-/

namespace OMA.S_mo_344844

open scoped BigOperators

/-- The exhaustiveness and separatedness assumptions describe the neighborhoods
given by powers of a pseudo-uniformizer in a Tate ring. The proposed infimum
is nonarchimedean. In the presence of a nonzero nilpotent there is no bounded
subring closed under taking roots in the ambient ring. -/
theorem main : ∀ (R : Type) [CommRing R] (A₀ : Subring R) (π : Rˣ),
    (π : R) ∈ A₀ →
    (∀ x : R, ∃ k : ℕ, (↑(π ^ (k : ℤ)) : R) * x ∈ A₀) →
    (∀ x : R, (∀ k : ℕ, (↑(π ^ (-(k : ℤ))) : R) * x ∈ A₀) → x = 0) →
    let ρ (x : R) := sInf {r : ℝ | ∃ (m : ℕ+) (k : ℤ),
      (↑(π ^ k) : R) * x ^ (m : ℕ) ∈ A₀ ∧ r = Real.exp ((k : ℝ) / (m : ℝ))}
    IsNonarchimedean ρ ∧
      ((∃ x : R, x ≠ 0 ∧ IsNilpotent x) → ¬ ∃ B : Subring R,
        (∃ N : ℕ, ∀ x ∈ B, (↑(π ^ (N : ℤ)) : R) * x ∈ A₀) ∧
        (∀ (x : R) (m : ℕ), 0 < m → x ^ m ∈ B → x ∈ B)) := by sorry

end OMA.S_mo_344844
