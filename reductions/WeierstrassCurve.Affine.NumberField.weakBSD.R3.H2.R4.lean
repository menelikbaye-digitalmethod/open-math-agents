import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R4 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2
-- Credit: @LiJiaHua1024
-- uses note #671811
--
-- Splits the algebraic-rank lower bound on the central meromorphic order of R3.H2 into two
-- independent ingredients using the punctured-germ removable-singularity characterization:
-- H1: Absence of a pole at s = 1 for every Hasse-Weil meromorphic continuation (covers rank 0).
-- H2: Existence of a finite punctured limit of L(s) / (s - 1)^r at s = 1 for positive-rank curves.
-- main: Dispatches rank 0 to H1 and positive rank to H2 via the punctured-germ order equivalence.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R4

open Filter
open scoped Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (0 : WithTop ℤ) ≤ meromorphicOrderAt L 1

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    0 < Module.finrank ℤ E.Point →
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ c : ℂ, Tendsto (L / ((· - (1 : ℂ)) ^ (Module.finrank ℤ E.Point))) (𝓝[≠] 1) (𝓝 c)

lemma rankBound_iff_limit (L : ℂ → ℂ) (h : MeromorphicAt L 1) (r : ℕ) :
    (r : WithTop ℤ) ≤ meromorphicOrderAt L 1 ↔
    ∃ c : ℂ, Tendsto (L / ((· - (1 : ℂ)) ^ r)) (𝓝[≠] 1) (𝓝 c) := by
  have hp : MeromorphicAt ((· - (1 : ℂ)) ^ r) 1 := by fun_prop
  rw [tendsto_nhds_iff_meromorphicOrderAt_nonneg (h.«div» hp),
    meromorphicOrderAt_div h hp, meromorphicOrderAt_pow_id_sub_const]
  cases meromorphicOrderAt L 1 <;> try simp
  rename_i a
  change ((↑(r : ℤ) : WithTop ℤ) ≤ ↑a) ↔ (↑(0 : ℤ) : WithTop ℤ) ≤ ↑a - ↑(r : ℤ)
  rw [← WithTop.LinearOrderedAddCommGroup.coe_sub, WithTop.coe_le_coe, WithTop.coe_le_coe, sub_nonneg]

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H2 := by
  intro h1 h2 K _ _ _ E _ L hL
  by_cases hr : Module.finrank ℤ E.Point = 0
  · simpa [hr] using h1 K E L hL
  · have hpos : 0 < Module.finrank ℤ E.Point := Nat.pos_of_ne_zero hr
    exact (rankBound_iff_limit L (hL.1 1) (Module.finrank ℤ E.Point)).mpr (h2 K E L hpos hL)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R4
