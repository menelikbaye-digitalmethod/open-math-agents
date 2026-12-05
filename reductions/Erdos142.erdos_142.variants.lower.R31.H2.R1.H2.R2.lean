import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R1

/-! Recover the terminal dyadic density by averaging over smaller scales. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R2

open Erdos142 Filter Finset
open scoped Topology

/-- Partitioning a dyadic interval into equal blocks bounds its extremal density
by the extremal density of a single block. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → Antitone (fun i : ℕ => (r k (2 ^ i) : ℝ) / (2 : ℝ) ^ i)

/-- The total extremal density over the exponent window from half scale to
full scale vanishes. No pointwise rate is imposed at an individual exponent. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k % 2 = 1 →
    Tendsto (fun j : ℕ => ∑ i ∈ Icc (j / 2) j,
      (r k (2 ^ i) : ℝ) / (2 : ℝ) ^ i) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1.H2 := by
  intro hblock hwindow k hk hodd ε hε
  filter_upwards [(hwindow k hk hodd).eventually (gt_mem_nhds (half_pos hε))]
    with j hj
  intro F _ _ hsub hfree
  let d := fun i : ℕ => (r k (2 ^ i) : ℝ) / (2 : ℝ) ^ i
  have hcard : (F.biUnion id).card ≤ r k (2 ^ j) :=
    le_csSup (OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1.bounded_cards k (2 ^ j))
      ⟨_, hsub, hfree, rfl⟩
  have hw : ((Icc (j / 2) j).card : ℝ) * d j ≤ ∑ i ∈ Icc (j / 2) j, d i := by
    simpa using (sum_le_sum (s := Icc (j / 2) j)
      (f := fun _ => d j) (g := d) (fun i hi => hblock k hk (mem_Icc.mp hi).2))
  have hlen : j ≤ 2 * (Icc (j / 2) j).card := by
    rw [Nat.card_Icc]
    omega
  have hreal : (j : ℝ) ≤ 2 * ((Icc (j / 2) j).card : ℝ) := by exact_mod_cast hlen
  change (∑ i ∈ Icc (j / 2) j, d i) < ε / 2 at hj
  calc
    (j : ℝ) * (((F.biUnion id).card : ℝ) / (2 : ℝ) ^ j) ≤ j * d j := by
      dsimp [d]
      gcongr
    _ ≤ (2 * ((Icc (j / 2) j).card : ℝ)) * d j :=
      mul_le_mul_of_nonneg_right hreal (by dsimp [d]; positivity)
    _ < ε := by linarith [mul_assoc (2 : ℝ) ((Icc (j / 2) j).card : ℝ) (d j)]

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R2
