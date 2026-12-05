import Mathlib

/-!
# MathOverflow 290425: Is this concrete set generically Haar-null?

Source: https://mathoverflow.net/questions/290425
Credit: @YevhenDiachenko0

In the compact group `X = ∏_n ℤ/2^n ℤ` let `A` be the set of sequences that are eventually
nonzero, let `𝟏 = (1 + 2^n ℤ)_n`, and `B = (A + 𝟏) \ A`. The question: is `B` generically
Haar-null, i.e. is the set of continuous maps `f : 2^ω → X` with `λ(f⁻¹(B + x)) = 0` for all
`x ∈ X` comeager in `C(2^ω, X)` (compact-open topology)?

Conventions. `2^ω` is `ℕ → Bool` with the product topology, `λ` is the product of the uniform
measures on `Bool` (the standard product measure named in the post), `X` is the product of the
discrete groups `ZMod (2 ^ n)`, `C(2^ω, X)` is Mathlib's space of continuous maps with the
compact-open topology, comeager means membership in the `residual` filter, and a set is of
`λ`-measure zero when `λ` (as an outer measure) vanishes on it.
-/

namespace OMA.S_mo_290425

open MeasureTheory

/-- The group `X = ∏_n ℤ/2^n ℤ`. -/
abbrev X : Type := (n : ℕ) → ZMod (2 ^ n)

/-- The standard product measure on the Cantor cube `2^ω`. -/
noncomputable def cantorMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)

/-- The set `A` of eventually nonzero sequences. -/
def A : Set X := {x | ∃ m : ℕ, ∀ n ≥ m, x n ≠ 0}

/-- The element `𝟏 = (1 + 2^n ℤ)_n`. -/
def one : X := fun _ => 1

/-- The set `B = (A + 𝟏) \ A`. -/
def B : Set X := ((fun a => a + one) '' A) \ A

/-- Generically Haar-null subsets of `X`. -/
def GenericallyHaarNull (S : Set X) : Prop :=
  {f : C(ℕ → Bool, X) | ∀ x : X, cantorMeasure (f ⁻¹' ((fun a => a + x) '' S)) = 0} ∈
    residual C(ℕ → Bool, X)

theorem main : GenericallyHaarNull B := by
  sorry

end OMA.S_mo_290425
