import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R2
import Mathlib

-- Reduction Erdos210.erdos_210.variants.green_tao_odd.R2.H2.R1 of step Erdos210.erdos_210.variants.green_tao_odd.R2.H2
-- Credit: @PetrouilFan

/-!
# Global asymptotic form of the boundary odd case

The step `H2` asks for a finite horizon `N` bounding every non-collinear odd
configuration with a collinear triple off the line. Its parent reduction has
already proved the top-level equivalence `odd_config_iff`: the global
asymptotic lower bound on `Erdos210.f` at odd arguments is equivalent to the
finite configuration form. `H1` is that global asymptotic statement — a
genuinely separable open core that does not restate the finite step. `H2` is
the upstream-proved equivalence, used only through its `.mp` direction.

The glue converts the global bound into the finite horizon via `odd_config_iff.mp`,
then feeds each configuration of the step into the resulting finite statement;
the odd-cardinality premise is supplied by the step's own equality
`s.card = 2 * k + 1`.
-/

namespace OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H2_R1

open Classical Filter Set EuclideanGeometry
open scoped Classical EuclideanGeometry

/-- Open core: the global asymptotic lower bound on `f` at odd arguments. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, Odd n → 3 * (n / 4) ≤ Erdos210.f n

/-- Upstream-proved bridge: the global/finite equivalence `odd_config_iff`. -/
def H2 : Prop :=
  (∀ᶠ n : ℕ in atTop, Odd n → 3 * (n / 4) ≤ Erdos210.f n) ↔
  ∃ N : ℕ, 3 ≤ N ∧ ∀ s : Finset ℝ², N ≤ s.card → Odd s.card →
    ¬ Collinear ℝ (s : Set ℝ²) → 3 * (s.card / 4) ≤ (ordinaryLines s).card

theorem main : H1 → H2 → OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2.H2 := by
  intro hOpen hBridge
  rcases (hBridge.mp hOpen) with ⟨N, _hN3, hcfg⟩
  refine ⟨N, ?_⟩
  intro s a b hsN hcol hline _htriple
  have hodd : Odd s.card := by
    refine ⟨(s.filter (· ∈ line[ℝ, a, b])).card, ?_⟩
    exact hline
  exact hcfg s hsN hodd hcol

end OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H2_R1
