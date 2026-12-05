import Mathlib
/-! # Group cohomology and TFTs
https://mathoverflow.net/questions/62665

Chain-level period argument. `C` contains filling chains, `D` boundary chains,
`U` universal chains, `γ` is pushforward under the classifying map, `I` is the normalized curvature integral and `ω` the integral characteristic cocycle. Equality on closed chains is the characteristic-number identity. -/
namespace OMA.S_mo_62665

theorem main : ∀ (C D U : Type) [AddCommGroup C] [AddCommGroup D] [AddCommGroup U]
    (d : C →+ D) (γ : C →+ U) (ω : U →+ ℤ) (I : C →+ ℝ),
    (∀ z, d z = 0 → I z = (ω (γ z) : ℝ)) →
    ∀ (M : D) (n m : ℕ) (B B' : C), 0 < n → 0 < m → d B = n • M → d B' = m • M →
    (I B - (ω (γ B) : ℝ)) / n = (I B' - (ω (γ B') : ℝ)) / m ∧
    n • (((I B - (ω (γ B) : ℝ)) / n : ℝ) : AddCircle (1 : ℝ)) = (I B : AddCircle (1 : ℝ)) := by sorry
end OMA.S_mo_62665
