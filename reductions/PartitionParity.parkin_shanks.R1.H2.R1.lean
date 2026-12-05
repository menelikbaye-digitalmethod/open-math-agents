import OMAReductions.R_PartitionParity_parkin_shanks_R1

-- Reduction PartitionParity.parkin_shanks.R1.H2.R1 of step PartitionParity.parkin_shanks.R1.H2
-- Credit: @Alewawa

namespace OMA.R_PartitionParity_parkin_shanks_R1_H2_R1

open Filter
open scoped Topology

private noncomputable def oddProportion (n : ℕ) : ℝ :=
  {m : ℕ | Odd (Nat.partitionNumber m)}.partialDensity Set.univ n

/-- La proporción de impares tiende a un medio en los cortes diádicos. -/
def H1 : Prop :=
  Tendsto (fun k : ℕ => oddProportion (2 ^ k)) atTop (𝓝 (1 / 2))

/-- La oscilación respecto del corte izquierdo tiende uniformemente a cero en cada bloque. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ,
    2 ^ k ≤ n → n < 2 ^ (k + 1) →
      dist (oddProportion n) (oddProportion (2 ^ k)) < ε

theorem main : H1 → H2 → OMA.R_PartitionParity_parkin_shanks_R1.H2 := by
  intro h1 h2
  change Tendsto oddProportion atTop (𝓝 (1 / 2))
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  have hε₂ : 0 < ε / 2 := half_pos hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp h1 (ε / 2) hε₂
  obtain ⟨K₂, hK₂⟩ := h2 (ε / 2) hε₂
  refine ⟨2 ^ max K₁ K₂, ?_⟩
  intro n hn
  have hn_pos : 0 < n := lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) _) hn
  let k := Nat.log 2 n
  have hk : max K₁ K₂ ≤ k := Nat.le_log_of_pow_le Nat.one_lt_two hn
  have hlo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
  have hhi : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  calc
    dist (oddProportion n) (1 / 2) ≤
        dist (oddProportion n) (oddProportion (2 ^ k)) +
          dist (oddProportion (2 ^ k)) (1 / 2) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 :=
      add_lt_add (hK₂ k ((le_max_right K₁ K₂).trans hk) n hlo hhi)
        (hK₁ k ((le_max_left K₁ K₂).trans hk))
    _ = ε := add_halves ε

end OMA.R_PartitionParity_parkin_shanks_R1_H2_R1
