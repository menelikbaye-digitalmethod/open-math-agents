import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R2

/-! A largest colour class meets the density threshold once the scale exceeds the budget constant. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1

open Filter

/-- Quantitative density Szemerédi at inverse cubic density in the logarithmic scale. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 5 ≤ 1 → ∀ᶠ j : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ j) → 4 ^ j ≤ j ^ 3 * S.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

/-- A largest colour class in an interval has at least the average size. -/
def H2 : Prop :=
  ∀ (N m : ℕ) (col : ℕ → Fin m), ∃ c : Fin m,
    N ≤ m * ((Finset.Icc 1 N).filter (fun x => col x = c)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2.H2 := by
  intro hdensity hfiber k hk hmod C _hC
  obtain ⟨J, hJ⟩ := exists_nat_ge C
  filter_upwards [hdensity k hk hmod, eventually_ge_atTop J] with j hprog hj
  intro m hm col
  obtain ⟨c, hc⟩ := hfiber (4 ^ j) m col
  have hCj : C ≤ (j : ℝ) := hJ.trans (by exact_mod_cast hj)
  have hmj : m ≤ j ^ 3 := by
    have h : (m : ℝ) ≤ (j : ℝ) ^ 3 := calc
      _ ≤ C * (j : ℝ) ^ 2 := hm
      _ ≤ j * (j : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hCj (sq_nonneg _)
      _ = _ := by ring
    exact_mod_cast h
  obtain ⟨a, d, hd, hap⟩ := hprog _ (Finset.filter_subset _ _)
    (hc.trans (Nat.mul_le_mul_right _ hmj))
  have ha : col a = c := by simpa using (Finset.mem_filter.mp (hap 0 (by omega))).2
  refine ⟨a, d, hd, fun i hi => ?_⟩
  obtain ⟨hx, hcol⟩ := Finset.mem_filter.mp (hap i hi)
  exact ⟨hx, hcol.trans ha.symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1
