import OMAStatements.S_mo_190458

namespace OMA.R_mo_190458_R1
open OMA.S_mo_190458 Filter
open scoped Topology

/-- Uniform loss in each fresh fair coordinate forces every atom to vanish. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∀ k, pointMass n (fun _ => 1/2) k = 0

/-- For a finite-coordinate perturbation the infinite tail cancels exactly. -/
def H2 : Prop := ∀ n d (k : ℕ → ℕ), 0 < modalMass n →
  (∀ j, d ≤ j → k j = mode n j) →
  pointMass n prob k / modalMass n = cylinder n prob k d / cylinder n prob (mode n) d

def H3 : Prop := (∀ n, 0 < modalMass n) ∧
  Tendsto (fun n : ℕ => Real.log (modalMass n) / (Real.log n)^2) atTop
    (𝓝 (-(1 / (4 * Real.log 2))))

/-- Finite products of central binomial probabilities on a growing block. -/
def H4 : Prop := ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
  ∀ k : ℕ → ℕ, central n A k →
    |(cylinder n prob k (dim n) / cylinder n prob (mode n) (dim n)) /
      gaussRatio n k - 1| ≤ C / Real.sqrt (Real.sqrt n)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_190458.main := by
  intro noAtoms cancel hm localBound
  refine ⟨noAtoms, hm.1, hm.2, ?_⟩
  intro A hA
  obtain ⟨C, hC, h⟩ := localBound A hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with n hn
  intro k hk tail
  rw [cancel n (dim n) k (hm.1 n) tail]
  exact hn k hk

end OMA.R_mo_190458_R1
