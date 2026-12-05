import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R2_H1_R1

open Filter Real

/-- The logarithm of the last term is bounded by a polynomial in the
logarithm of the color count, by the length-ten case of the
quasipolynomial van der Waerden estimate. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ q : ℕ, ∀ c : ℕ → Fin q,
    ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧
      log ((a + 9 * d : ℕ) : ℝ) ≤ C * (2 + log (q : ℝ)) ^ k ∧
      ∀ i < 10, c (a + i * d) = c a

/-- Any fixed polynomial in the iterated logarithm grows more slowly
than the logarithm, uniformly for the indicated color counts. -/
def H2 : Prop :=
  ∀ C : ℝ, 0 < C → ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∀ q : ℕ,
    (q : ℝ) ≤ (log (N : ℝ)) ^ 4 →
    C * (2 + log (q : ℝ)) ^ k ≤ log (N : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R2.H1 := by
  rintro ⟨C, hC, k, hcolor⟩ hgrowth
  filter_upwards [hgrowth C hC k, eventually_gt_atTop (0 : ℕ)] with N hN hpos
  intro q hq c
  obtain ⟨a, d, ha, hd, hlast, hmono⟩ := hcolor q c
  refine ⟨a, d, ha, hd, ?_, hmono⟩
  have hp : 0 < a + 9 * d := by omega
  have hle := (Real.log_le_log_iff (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hpos)).mp
    (hlast.trans (hN q hq))
  exact_mod_cast hle

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R2_H1_R1
