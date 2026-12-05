import OMAReductions.R_Erdos704_erdos_704_parts_ii_R1
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Successive square dimensions suffice to determine the logarithmic growth rate. -/

namespace OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R1

open Filter
open scoped Topology

/-- A nonnegative nondecreasing sequence has the same linear growth rate as its square indices. -/
private theorem tendsto_div_of_square_indices (g : ℕ → ℝ) (hg : Monotone g) (hg₀ : ∀ n, 0 ≤ g n)
    {a : ℝ} (h : Tendsto (fun k : ℕ => g (k ^ 2) / (k : ℝ) ^ 2) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => g n / (n : ℝ)) atTop (𝓝 a) := by
  have hsqrt : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n ^ 2)] with k hk
    exact Nat.le_sqrt'.2 hk
  have hnext : Tendsto (fun n : ℕ => n.sqrt + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hsqrt
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hpart : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hplus : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hp]
  have hminus : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpart
    apply ht.congr
    intro n
    field_simp
    ring
  let lower (n : ℕ) := g (n.sqrt ^ 2) / ((n.sqrt : ℝ) + 1) ^ 2
  let upper (n : ℕ) := g ((n.sqrt + 1) ^ 2) / (n.sqrt : ℝ) ^ 2
  have hlower : Tendsto lower atTop (𝓝 a) := by
    have hmul := (h.comp hsqrt).mul ((hminus.comp hsqrt).pow 2)
    simp only [one_pow, mul_one] at hmul
    apply hmul.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hk : 1 ≤ n.sqrt := Nat.le_sqrt'.2 (by simpa using hn)
    have hL : (n.sqrt : ℝ) ≠ 0 := by exact_mod_cast (by omega : n.sqrt ≠ 0)
    have hR : (n.sqrt : ℝ) + 1 ≠ 0 := by positivity
    dsimp [lower]
    field_simp [hL, hR]
  have hupper : Tendsto upper atTop (𝓝 a) := by
    have hmul := (h.comp hnext).mul ((hplus.comp hsqrt).pow 2)
    simp only [one_pow, mul_one] at hmul
    apply hmul.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hk : 1 ≤ n.sqrt := Nat.le_sqrt'.2 (by simpa using hn)
    have hL : (n.sqrt : ℝ) ≠ 0 := by exact_mod_cast (by omega : n.sqrt ≠ 0)
    have hR : (n.sqrt : ℝ) + 1 ≠ 0 := by positivity
    dsimp [upper]
    push_cast
    field_simp [hL, hR]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hsq : n.sqrt ^ 2 ≤ n := by simpa [pow_two] using Nat.sqrt_le n
    have hu : n ≤ (n.sqrt + 1) ^ 2 := (Nat.lt_succ_sqrt' n).le
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hu' : (n : ℝ) ≤ ((n.sqrt : ℝ) + 1) ^ 2 := by exact_mod_cast hu
    exact (div_le_div_of_nonneg_left (hg₀ _) hpos hu').trans
      (div_le_div_of_nonneg_right (hg hsq) hpos.le)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hsq : n.sqrt ^ 2 ≤ n := by simpa [pow_two] using Nat.sqrt_le n
    have hu : n ≤ (n.sqrt + 1) ^ 2 := (Nat.lt_succ_sqrt' n).le
    have hk : 1 ≤ n.sqrt := Nat.le_sqrt'.2 (by simpa using hn)
    have hp : 0 < (n.sqrt : ℝ) := by exact_mod_cast (by omega : 0 < n.sqrt)
    have hsq' : (n.sqrt : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hsq
    exact (div_le_div_of_nonneg_right (hg hu) (by positivity)).trans
      (div_le_div_of_nonneg_left (hg₀ _) (sq_pos_of_pos hp) hsq')


/-- A square-index limit suffices for the log growth of a positive extended-natural sequence. -/
private theorem log_rate_tendsto_of_square_indices (w : ℕ → ℕ∞) (hw : Monotone w)
    (hw₀ : ∀ n, w n ≠ 0)
    (h : ∃ a : ℝ, Tendsto
      (fun k : ℕ => Real.log ((w (k ^ 2)).toNat : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 a)) :
    ∃ a : ℝ, Tendsto (fun n : ℕ => Real.log ((w n).toNat : ℝ) / (n : ℝ)) atTop (𝓝 a) := by
  by_cases hf : ∀ n, w n ≠ ⊤
  · obtain ⟨a, ha⟩ := h
    let g (n : ℕ) := Real.log ((w n).toNat : ℝ)
    have pos (n : ℕ) : 0 < ((w n).toNat : ℝ) := by exact_mod_cast ENat.toNat_pos (hw₀ n) (hf n)
    have hg : Monotone g := by
      intro i j hij
      apply Real.log_le_log (pos i)
      exact_mod_cast ENat.toNat_le_toNat (hw hij) (hf j)
    have hg₀ (n : ℕ) : 0 ≤ g n := by
      apply Real.log_nonneg
      exact_mod_cast Nat.succ_le_of_lt (ENat.toNat_pos (hw₀ n) (hf n))
    exact ⟨a, tendsto_div_of_square_indices g hg hg₀ ha⟩
  · simp only [not_forall, not_not] at hf
    obtain ⟨k, hk⟩ := hf
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop k] with n hn
    have hnw : w n = ⊤ := top_le_iff.mp (hk ▸ hw hn)
    simp [hnw, Real.log_zero]

def H1 : Prop :=
  Monotone (fun n : ℕ => (Erdos704.unitDistanceGraph n).chromaticNumber)

def H2 : Prop :=
  ∃ α : ℝ, Tendsto
    (fun k : ℕ => Real.log ((Erdos704.unitDistanceGraph (k ^ 2)).chromaticNumber.toNat : ℝ) /
      (k : ℝ) ^ 2) atTop (𝓝 α)

theorem main : H1 → H2 → OMA.R_Erdos704_erdos_704_parts_ii_R1.H2 := by
  intro hdim hsquare
  apply log_rate_tendsto_of_square_indices _ hdim _ hsquare
  intro n hz
  have hempty := SimpleGraph.chromaticNumber_eq_zero_iff.mp hz
  exact hempty.false (0 : EuclideanSpace ℝ (Fin n))

end OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R1
