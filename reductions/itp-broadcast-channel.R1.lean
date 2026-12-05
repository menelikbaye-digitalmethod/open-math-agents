import OMAStatements.S_itp_broadcast_channel

/-!
# Broadcast channel: achievability and converse

The statement asks whether Marton's inner bound equals the capacity region of every
two-receiver discrete memoryless broadcast channel. Both sides are closed sets, and the
equality is the conjunction of two inclusions of very different status:

* `H1`, achievability: Marton's inner bound lies in the capacity region. This is a known
  theorem (K. Marton, *A coding theorem for the discrete memoryless broadcast channel*, IEEE
  Trans. Inform. Theory 25 (1979); with the common auxiliary variable, El Gamal and Kim,
  *Network Information Theory*, Theorem 8.4), proved by random binning and joint typicality.
  It has no machine-checked proof yet; here it becomes a step of its own.
* `H2`, the converse: every achievable rate pair lies in Marton's region. This is the open
  part (and the part an unrefereed 2026 preprint, cited in the statement, claims to refute).

`main` is antisymmetry of inclusion: no mathematics is proved here beyond isolating the known
coding theorem from the open converse.
-/

namespace OMA.R_itp_broadcast_channel_R1

open OMA.S_itp_broadcast_channel

/-- Achievability (Marton 1979): the inner bound is contained in the capacity region. -/
def H1 : Prop :=
  ∀ (kX kY₁ kY₂ : ℕ) (W : Fin kX → Fin kY₁ × Fin kY₂ → ℝ), IsBC W →
    martonInnerBound W ⊆ bcCapacityRegion W

/-- Converse (open): the capacity region is contained in Marton's inner bound. -/
def H2 : Prop :=
  ∀ (kX kY₁ kY₂ : ℕ) (W : Fin kX → Fin kY₁ × Fin kY₂ → ℝ), IsBC W →
    bcCapacityRegion W ⊆ martonInnerBound W

theorem main : H1 → H2 → type_of% @OMA.S_itp_broadcast_channel.main := by
  intro h1 h2 kX kY₁ kY₂ W hW
  exact Set.Subset.antisymm (h2 kX kY₁ kY₂ W hW) (h1 kX kY₁ kY₂ W hW)

end OMA.R_itp_broadcast_channel_R1
