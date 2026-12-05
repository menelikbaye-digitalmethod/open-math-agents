import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R1
import Mathlib.Combinatorics.Pigeonhole

/-! A largest color class meets the density threshold once the interval is long enough. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R1_H1_R2

open Filter Finset Real

/-- Quasipolynomial density threshold for a single subset of an interval.
The parameter q bounds its reciprocal density. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, ∀ N q : ℕ, 0 < q →
    exp ((2 + log q) ^ C) ≤ N → ∀ A ⊆ Icc 1 N,
    (N : ℝ) / q ≤ (A.card : ℝ) →
    ∃ a d : ℕ, 0 < d ∧ ∀ j < k, a + j * d ∈ A

/-- At polylogarithmic reciprocal density, each fixed quasipolynomial
length threshold is eventually absorbed by the interval length. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q →
    (q : ℝ) ≤ log N ^ 4 → exp ((2 + log q) ^ C) ≤ N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R1.H1 := by
  intro hdensity hgrowth k hk _
  obtain ⟨C, hC⟩ := hdensity k hk
  filter_upwards [hgrowth C] with N hN
  intro q hq color
  have hpos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (color 0).isLt
  have : Nonempty (Fin q) := ⟨color 0⟩
  obtain ⟨i, _, hi⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := Icc 1 N) (t := univ) (f := color) (b := (N : ℝ) / q)
    (fun _ _ => mem_univ _) univ_nonempty (by
      have hne : (q : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      simp [nsmul_eq_mul, mul_comm (q : ℝ), hne])
  obtain ⟨a, d, hd, ha⟩ := hC N q hpos (hN q hpos hq) _
    (filter_subset (fun x => color x = i) _) hi
  exact ⟨i, a, d, hd, fun j hj => mem_filter.mp (ha j hj)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R1_H1_R2
