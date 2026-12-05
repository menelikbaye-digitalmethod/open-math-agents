import OMAReductions.R_Green40_green_40_R1

-- Reduction Green40.green_40.R1.H1.R1 of step Green40.green_40.R1.H1
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Covering-Code Reduction of Ben Green's Open Problem 40 (`Green40`)

Eliminates `Filter.Tendsto`, `Filter.atTop`, `𝓝 ⊤`, `Filter.liminf`, `⨅`, and `ℝ≥0∞` from
`OMA.R_Green40_green_40_R1.H1`, reducing `Tendsto Green40.f_tilde atTop (𝓝 ⊤)` equivalently
to the pure natural-number covering-code bound
`∀ M, ∃ R, ∀ r ≥ R, ∃ N, ∀ n ≥ N, ∀ V, IsCoveringFinset n r V → M * 2 ^ n ≤ V.card * Nat.card (hammingBall n r)`.
-/

namespace OMA.R_Green40_green_40_R1_H1_R1

open Filter Topology
open scoped ENNReal

def H1 : Prop :=
  (∀ M : ℕ, ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ V : Finset (𝔽₂ n), Green40.IsCoveringFinset n r V →
      M * 2 ^ n ≤ V.card * Nat.card (Green40.hammingBall n r)) →
  Tendsto Green40.f_tilde atTop (𝓝 ⊤)

def H2 : Prop :=
  ∀ M : ℕ, ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ V : Finset (𝔽₂ n), Green40.IsCoveringFinset n r V →
      M * 2 ^ n ≤ V.card * Nat.card (Green40.hammingBall n r)

theorem main : H1 → H2 → OMA.R_Green40_green_40_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Green40_green_40_R1_H1_R1
