import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1

open Filter Real

/-- The inverse-logarithmic density consequence of the quantitative
Szemerédi bound, with a spare power to make the threshold strict. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (N : ℝ) < A.card * log (N : ℝ) ^ 5 →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

/-- A largest fiber of a coloring covers at least the average share. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (q : ℕ), 0 < q → ∀ c : ℕ → Fin q,
    ∃ j : Fin q, S.card ≤ q * (S.filter (fun x => c x = j)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2.H1 := by
  intro hdensity hfiber k hk _
  have hlog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hdensity k hk, hlog.eventually (eventually_gt_atTop (1 : ℝ)),
    eventually_gt_atTop (0 : ℕ)] with N hD hL hN
  change 1 < log (N : ℝ) at hL
  intro q hq hc c
  obtain ⟨j, hj⟩ := hfiber (Finset.Icc 1 N) q hq c
  let A := (Finset.Icc 1 N).filter (fun x => c x = j)
  have hsize : N ≤ q * A.card := by simpa [A] using hj
  have hreal : (N : ℝ) ≤ (q : ℝ) * A.card := by exact_mod_cast hsize
  have hA : 0 < A.card := by
    by_contra! hz
    simp [show A.card = 0 by omega] at hsize
    omega
  have hpos : 0 < (A.card : ℝ) * log (N : ℝ) ^ 4 := by positivity
  have hbound : (N : ℝ) < A.card * log (N : ℝ) ^ 5 := calc
    (N : ℝ) ≤ q * (A.card : ℝ) := hreal
    _ ≤ log (N : ℝ) ^ 4 * A.card := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = A.card * log (N : ℝ) ^ 4 := mul_comm _ _
    _ < (A.card * log (N : ℝ) ^ 4) * log (N : ℝ) := by nlinarith [mul_lt_mul_of_pos_left hL hpos]
    _ = A.card * log (N : ℝ) ^ 5 := by ring
  obtain ⟨a, d, hd, hterms⟩ := hD A (Finset.filter_subset _ _) hbound
  have ha : a ∈ A := by simpa using hterms 0 (by omega)
  refine ⟨a, d, hd, fun i hi => ?_⟩
  exact ⟨(Finset.mem_filter.mp (hterms i hi)).1,
    (Finset.mem_filter.mp (hterms i hi)).2.trans (Finset.mem_filter.mp ha).2.symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1
