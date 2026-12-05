import Mathlib

/-!
# Lipschitz continuity of a parabolic integral operator

Source: https://mathoverflow.net/questions/304936 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

Time is the first coordinate. The parabolic Hölder norm uses a spatial
exponent σ and a temporal exponent σ/2. An upper bound simultaneously bounds
the supremum and the two-point Hölder quotient. Taking their maximum gives
an equivalent standard norm and preserves Lipschitz continuity.
The denominator is assumed uniformly positive, as permitted by the author.
-/

namespace OMA.S_mo_304936

open Set MeasureTheory Real
abbrev Field := ℝ → ℝ → ℝ

def Bound (σ : ℝ) (Ω : Set ℝ) (T : ℝ) (u : Field) (M : ℝ) := 0≤M ∧
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, |u t x|≤M) ∧
  ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ y ∈ Ω,
    |u t x-u s y| ≤ M*(|x-y|^σ+|t-s|^(σ/2))

noncomputable def kernel (T : ℝ) (ω : Set ℝ) (a b c d e f u : Field) (t x s : ℝ) : ℝ :=
  (Icc s T).indicator (fun _ => 1) t *
    exp (-(∫ z in s..t, a z x*b z x/c z x*|u z x|)) *
    exp (-(∫ z in s..t, d z x+e z x+f z x*(ω.indicator (fun _ => 1) x)))

noncomputable def op (T : ℝ) (ω : Set ℝ) (a b c d e f : Field) (A₀ : ℝ → ℝ) (u : Field) : Field :=
  fun t x => A₀ x*kernel T ω a b c d e f u t x 0+
    ∫ s in 0..t, a s x*b s x*|u s x| * kernel T ω a b c d e f u t x s

theorem main : ∀ (σ T : ℝ) (Ω ω : Set ℝ) (a b c d e f : Field) (A₀ : ℝ → ℝ),
    σ ∈ Ioo 0 1 → 0<T → IsOpen Ω → Bornology.IsBounded Ω → ω ⊆ Ω →
    (∀ v ∈ [a,b,c,d,e,f], ∃ M, Bound σ (closure Ω) T v M) →
    (∃ m>0, ∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω, m≤c t x) →
    (∃ M, Bound σ (closure Ω) T (fun _ => A₀) M) →
    (∀ u, (∃ M, Bound σ Ω T u M) → ∃ M, Bound σ Ω T (op T ω a b c d e f A₀ u) M) ∧
    ∃ L ≥ 0, ∀ u v, (∃ M, Bound σ Ω T u M) → (∃ M, Bound σ Ω T v M) →
      ∀ M, Bound σ Ω T (fun t x => u t x-v t x) M →
        Bound σ Ω T (fun t x => op T ω a b c d e f A₀ u t x-op T ω a b c d e f A₀ v t x) (L*M) := by
  sorry

end OMA.S_mo_304936
