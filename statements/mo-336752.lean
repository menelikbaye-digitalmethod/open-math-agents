import Mathlib

/-!
# Linearity of the one-relator group obtained by adjoining a square root of a word

Source: https://mathoverflow.net/questions/336752
Credit: Sudharsan Rajendiran

Let `F = ⟨x₁, …, x_d⟩` be the free group on `d` letters and let `w ∈ F` be a word that is not a
proper power in `F`. The post asks whether it is known that the one-relator group
`⟨x₁, …, x_d, z | w = z²⟩` is linear over a field. We state the affirmative claim: this group
admits a faithful finite-dimensional linear representation over some field.

Conventions: the generators of the new group are indexed by `Option (Fin d)`, with `some i`
standing for `x_{i+1}` and `none` standing for `z`; the single relator is `w z⁻²`. A word `w` is a
proper power if `w = u ^ k` for some `u ∈ F` and some `k ≥ 2` (in particular the trivial word is
a proper power). Linear over a field means there is an injective group homomorphism into
`GL_n(K)` for some field `K` and some `n`.
-/

namespace OMA.S_mo_336752

/-- `w` is a proper power in the free group: `w = u ^ k` with `k ≥ 2`. -/
def IsProperPower {d : ℕ} (w : FreeGroup (Fin d)) : Prop :=
  ∃ (u : FreeGroup (Fin d)) (k : ℕ), 2 ≤ k ∧ w = u ^ k

/-- The single relator `w z⁻²` in the free group on `x₁, …, x_d, z`. -/
def rel {d : ℕ} (w : FreeGroup (Fin d)) : Set (FreeGroup (Option (Fin d))) :=
  {FreeGroup.map some w * (FreeGroup.of none)⁻¹ * (FreeGroup.of none)⁻¹}

/-- The group `⟨x₁, …, x_d, z | w = z²⟩`. -/
abbrev G {d : ℕ} (w : FreeGroup (Fin d)) : Type := PresentedGroup (rel w)

/-- A group is linear over a field if it embeds into some `GL_n(K)`. -/
def IsLinear (H : Type) [Group H] : Prop :=
  ∃ (K : Type) (_ : Field K) (n : ℕ) (ρ : H →* Matrix.GeneralLinearGroup (Fin n) K),
    Function.Injective ρ

theorem main :
    ∀ (d : ℕ) (w : FreeGroup (Fin d)), ¬ IsProperPower w → IsLinear (G w) := by
  sorry

end OMA.S_mo_336752
