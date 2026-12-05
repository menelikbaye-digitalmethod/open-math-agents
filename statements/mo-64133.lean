import Mathlib

/-!
# Constructing solutions to matrix equations

Source: https://mathoverflow.net/questions/64133
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_64133

/-- The unitary group `U(k)`, represented by unitary complex matrices. -/
abbrev U (k : ℕ) := Matrix.unitaryGroup (Fin k) ℂ

/-- The word map `v ↦ u₁ v^{d₁} ⋯ uₙ v^{dₙ}`. -/
noncomputable def wordMap {k n : ℕ} (u : Fin n → U k) (d : Fin n → ℤ) :
    U k → U k :=
  fun v => (List.ofFn fun i => u i * v ^ d i).prod

/-- A path in the unitary group whose underlying matrix entries are smooth on `[0,1]`. -/
def SmoothPath {k : ℕ} (γ : ℝ → U k) : Prop :=
  ContDiffOn ℝ ⊤
    (fun t i j => (γ t : Matrix (Fin k) (Fin k) ℂ) i j) (Set.Icc 0 1)

/--
Along any smooth paths joining the coefficients `uᵢ` to the identity, a continuous
choice of solutions to the word equation can be made on `[0,1]`.
-/
theorem main :
    ∀ (k n : ℕ) (d : Fin n → ℤ), (∑ i, d i) ≠ 0 →
    ∀ u : Fin n → U k, ∀ γ : Fin n → ℝ → U k,
      (∀ i, γ i 0 = u i) → (∀ i, γ i 1 = 1) → (∀ i, SmoothPath (γ i)) →
      ∃ v : ℝ → U k,
        ContinuousOn v (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc 0 1, wordMap (fun i => γ i t) d (v t) = 1 := by
  sorry

end OMA.S_mo_64133

