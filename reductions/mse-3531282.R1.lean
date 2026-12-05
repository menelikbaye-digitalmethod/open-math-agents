import OMAStatements.S_mse_3531282

-- Reduction mse-3531282.R1 of Is there a volume-preserving diffeomorphism of the disk with prescribed singular values?
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The statement asks for every `0 < σ₁ < 1` (with `σ₂ = 1 / σ₁`). The three ranges of `σ₁` behave differently
(MathOverflow 352982, answer of D. Panov):

* `σ₁ < 1 / 2` (H1): an explicit map exists. Take `c = 1 / σ₁ - 1 > 1` and the polar map
  `p = r e^{iθ} ↦ σ₁ r e^{i (σ₂ / σ₁) θ}` on the disk of radius `1` around `c`. It has singular values
  `σ₁, σ₂` everywhere, and its image lies in the disk of radius `σ₁ (c + 1) = 1` around `0`.
* `1 / 2 ≤ σ₁ ≤ 1 / √2` (H2): no map is known in general. Numerically, translated polar maps (disk centre
  `c` near `1`, image moved by a vector) still fit for `σ₁ ≤ 0.55`, and maps in this range need not be
  injective.
* `σ₁ > 1 / √2` (H3): Panov's isoperimetric lemma shows that every such map is injective. By area
  preservation it is then a diffeomorphism of the disk with constant principal strains, which is the
  open question (Gevirtz, IJMMS 2003, Conjecture 7.1).
-/

namespace OMA.R_mse_3531282_R1

open OMA.S_mse_3531282

/-- The range `σ₁ < 1 / 2`, where the polar map `r e^{iθ} ↦ σ₁ r e^{i (σ₂ / σ₁) θ}` on a disk avoiding the
origin works. -/
def H1 : Prop :=
  ∀ σ₁ σ₂ : ℝ, 0 < σ₁ → σ₁ < σ₂ → σ₁ * σ₂ = 1 → σ₁ < 1 / 2 →
    ∃ (U : Set R2) (f : R2 → R2),
      IsOpen U ∧ closedDisk ⊆ U ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U ∧
      Set.MapsTo f closedDisk closedDisk ∧
      ∀ x ∈ closedDisk,
        let M := matrixOfCLM (fderiv ℝ f x)
        M.det = 1 ∧
        (∑ i : Fin 2, ∑ j : Fin 2, (M i j) ^ 2) = σ₁ ^ 2 + σ₂ ^ 2

/-- The middle range `1 / 2 ≤ σ₁ ≤ 1 / √2`, where maps need not be injective. -/
def H2 : Prop :=
  ∀ σ₁ σ₂ : ℝ, 0 < σ₁ → σ₁ < σ₂ → σ₁ * σ₂ = 1 → 1 / 2 ≤ σ₁ → 2 * σ₁ ^ 2 ≤ 1 →
    ∃ (U : Set R2) (f : R2 → R2),
      IsOpen U ∧ closedDisk ⊆ U ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U ∧
      Set.MapsTo f closedDisk closedDisk ∧
      ∀ x ∈ closedDisk,
        let M := matrixOfCLM (fderiv ℝ f x)
        M.det = 1 ∧
        (∑ i : Fin 2, ∑ j : Fin 2, (M i j) ^ 2) = σ₁ ^ 2 + σ₂ ^ 2

/-- The range `σ₁ > 1 / √2`, where every such map is injective (Panov), so this asks for a diffeomorphism
of the disk with constant principal strains. -/
def H3 : Prop :=
  ∀ σ₁ σ₂ : ℝ, 0 < σ₁ → σ₁ < σ₂ → σ₁ * σ₂ = 1 → 1 < 2 * σ₁ ^ 2 →
    ∃ (U : Set R2) (f : R2 → R2),
      IsOpen U ∧ closedDisk ⊆ U ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U ∧
      Set.MapsTo f closedDisk closedDisk ∧
      ∀ x ∈ closedDisk,
        let M := matrixOfCLM (fderiv ℝ f x)
        M.det = 1 ∧
        (∑ i : Fin 2, ∑ j : Fin 2, (M i j) ^ 2) = σ₁ ^ 2 + σ₂ ^ 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_3531282.main := by
  intro h1 h2 h3 σ₁ σ₂ h0 h12 hp
  by_cases ha : σ₁ < 1 / 2
  · exact h1 σ₁ σ₂ h0 h12 hp ha
  · by_cases hb : 2 * σ₁ ^ 2 ≤ 1
    · exact h2 σ₁ σ₂ h0 h12 hp (not_lt.mp ha) hb
    · exact h3 σ₁ σ₂ h0 h12 hp (not_le.mp hb)

end OMA.R_mse_3531282_R1
