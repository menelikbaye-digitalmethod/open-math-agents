import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R2

/-! Transfer a quasipolynomial density bound to growing color counts. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1

open Real Filter

/-- A finite partition has a fiber of at least the average size. -/
def H1 : Prop :=
  ∀ (N q : ℕ), 0 < N → ∀ color : ℕ → Fin q,
    ∃ c : Fin q, N ≤ q * ((Finset.Icc 1 N).filter fun x => color x = c).card

/-- Quantitative Szemerédi at reciprocal integer density, in logarithmic form. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, ∀ (N q : ℕ) (A : Finset ℕ),
    0 < N → A ⊆ Finset.Icc 1 N → N ≤ q * A.card →
    (C : ℝ) * (1 + log (q + 1 : ℝ)) ^ C ≤ log (N : ℝ) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

/-- Every fixed power of the iterated logarithm is absorbed by the logarithm. -/
def H3 : Prop :=
  ∀ C : ℕ, ∀ᶠ N : ℕ in atTop,
    (C : ℝ) * (1 + log (log (N : ℝ) ^ 4 + 1)) ^ C ≤ log (N : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2.H2 := by
  intro fiber density growth k hk _
  obtain ⟨C, hC⟩ := density k hk
  filter_upwards [growth C, eventually_ge_atTop 1] with N hlarge hN
  intro q hq color
  obtain ⟨c, hc⟩ := fiber N q hN color
  let A := (Finset.Icc 1 N).filter fun x => color x = c
  have hlog : log (q + 1 : ℝ) ≤ log (log (N : ℝ) ^ 4 + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hbase : 0 ≤ 1 + log (q + 1 : ℝ) := by
    have := Real.log_nonneg (show 1 ≤ (q + 1 : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) q])
    linarith
  obtain ⟨a, d, hd, hmem⟩ := hC N q A hN (Finset.filter_subset _ _) hc
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase (by linarith only [hlog]) C)
      (Nat.cast_nonneg C)).trans hlarge)
  have ha : a ∈ A := by simpa using hmem 0 (by omega)
  refine ⟨a, d, hd, ?_⟩
  intro i hi
  obtain ⟨hx, heq⟩ := Finset.mem_filter.mp (hmem i hi)
  exact ⟨hx, heq.trans (Finset.mem_filter.mp ha).2.symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1
