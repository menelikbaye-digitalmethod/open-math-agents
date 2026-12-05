import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

open Real
open scoped BigOperators Topology

/-! Dyadic logarithmic-square bound. Parent: bennybuoy, PR87547.
The main analytic helper is my own accepted logmoment93372 proof. -/

theorem m1_log_moment :
    ∃ K : ℝ, ∀ D : ℝ, 0 ≤ D → ∀ B : Finset ℕ,
      (∀ j : ℕ, ((B.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))).card : ℝ) ≤
        D * 2 ^ j / ((j : ℝ) + 1) ^ 4) →
      (∑ n ∈ B, (log (n : ℝ)) ^ 2 / n) ≤ K * D := by
  classical
  have hbase : Summable (fun j : ℕ => ((j : ℝ) ^ 2)⁻¹) := by
    simpa only [Real.rpow_two] using
      (Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (2 : ℝ)))
  have hs : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) := by
    have hh := hbase.comp_injective
      (show Function.Injective (fun j : ℕ => j + 1) from
        fun a b h => Nat.add_right_cancel h)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, one_div] using hh
  let K := ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2
  refine ⟨K, ?_⟩
  intro D hD B hcount
  let f : ℕ → ℝ := fun n => (log (n : ℝ)) ^ 2 / n
  have hf : ∀ n, 0 ≤ f n := fun n => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hf0 : f 0 = 0 := by simp [f]
  let S : ℕ → Finset ℕ := fun j =>
    B.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))
  have hlog2 : log (2 : ℝ) ≤ 1 := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [hh]
  have hblock (j : ℕ) : (∑ n ∈ S j, f n) ≤ D / ((j : ℝ) + 1) ^ 2 := by
    have hp : 0 < (2 : ℝ) ^ j := by positivity
    have hjp : 0 < (j : ℝ) + 1 := by positivity
    have hper (n : ℕ) (hn : n ∈ S j) :
        f n ≤ ((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j := by
      have hb := (Finset.mem_filter.mp hn).2
      have hlow : (2 : ℝ) ^ j ≤ (n : ℝ) := by exact_mod_cast hb.1
      have hnp : 0 < (n : ℝ) := hp.trans_le hlow
      have hn1 : (1 : ℝ) ≤ n := by
        have hh : 1 ≤ (2 : ℕ) ^ j := by
          have hpos : 0 < (2 : ℕ) ^ j := by positivity
          omega
        exact_mod_cast hh.trans hb.1
      have hln : 0 ≤ log (n : ℝ) := log_nonneg hn1
      have hupper : log (n : ℝ) ≤ (j : ℝ) + 1 := by
        have hnup : (n : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hb.2.le
        have hh := log_le_log hnp hnup
        rw [log_pow] at hh
        simp only [Nat.cast_add, Nat.cast_one] at hh
        have hh' := mul_le_mul_of_nonneg_left hlog2 hjp.le
        nlinarith only [hh, hh']
      have hsq : (log (n : ℝ)) ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by
        have hh := mul_nonneg (sub_nonneg.mpr hupper) (add_nonneg hjp.le hln)
        nlinarith only [hh]
      have hinv : (n : ℝ)⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le hp hlow
      simpa only [f, div_eq_mul_inv] using
        mul_le_mul hsq hinv (by positivity) (by positivity)
    calc
      _ ≤ ∑ _n ∈ S j, ((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j :=
        Finset.sum_le_sum hper
      _ = ((S j).card : ℝ) * (((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j) := by simp
      _ ≤ (D * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 4) *
          (((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_right (hcount j) (by positivity)
      _ = D / ((j : ℝ) + 1) ^ 2 := by
        field_simp [ne_of_gt hp, ne_of_gt hjp]
        <;> ring
  let M := ∑ n ∈ B, n
  let I := Finset.range (M + 1)
  have hcover : B ⊆ insert 0 (I.biUnion S) := by
    intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · apply Finset.mem_insert_of_mem
      have hnM : n ≤ M := Finset.single_le_sum (fun a _ha => Nat.zero_le a) hn
      have hj : Nat.log 2 n < M + 1 := (Nat.log_le_self 2 n).trans_lt (by omega)
      refine Finset.mem_biUnion.mpr ⟨Nat.log 2 n, Finset.mem_range.mpr hj,
        Finset.mem_filter.mpr ⟨hn, ?_⟩⟩
      exact ⟨Nat.pow_log_le_self 2 hn0, Nat.lt_pow_succ_log_self (by decide) n⟩
  have hz : 0 ∉ I.biUnion S := by
    intro h
    obtain ⟨j, _hj, hx⟩ := Finset.mem_biUnion.mp h
    have hh := (Finset.mem_filter.mp hx).2.1
    have hp : 0 < (2 : ℕ) ^ j := by positivity
    omega
  have hunion : (∑ n ∈ I.biUnion S, f n) = ∑ j ∈ I, ∑ n ∈ S j, f n := by
    rw [Finset.sum_biUnion]
    intro j _hj l _hl hne
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    have hb := (Finset.mem_filter.mp hn).2
    have hb' := (Finset.mem_filter.mp hn').2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hp : 2 ^ (j + 1) ≤ (2 : ℕ) ^ l :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hp : 2 ^ (l + 1) ≤ (2 : ℕ) ^ j :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have htotal := Finset.sum_le_sum_of_subset_of_nonneg hcover (fun n _hn _hnb => hf n)
  rw [Finset.sum_insert hz, hf0, zero_add] at htotal
  calc
    (∑ n ∈ B, f n) ≤ ∑ n ∈ I.biUnion S, f n := htotal
    _ = ∑ j ∈ I, ∑ n ∈ S j, f n := hunion
    _ ≤ ∑ j ∈ I, D / ((j : ℝ) + 1) ^ 2 := Finset.sum_le_sum (fun j _hj => hblock j)
    _ = D * ∑ j ∈ I, 1 / ((j : ℝ) + 1) ^ 2 := by
      simp only [div_eq_mul_inv, one_mul]
      rw [Finset.mul_sum]
    _ ≤ D * K := mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum I (fun j _hj => by positivity)) hD
    _ = K * D := mul_comm _ _

theorem m1_log_square_bound :
    ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, ∀ T : Finset ℕ,
      (∀ j : ℕ, ((T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) *
        ((j : ℝ) + 1) ^ 4 ≤ K * (2 : ℝ) ^ j) →
      ∑ x ∈ T, (Real.log (x : ℝ)) ^ 2 / x ≤ C := by
  obtain ⟨A, hA⟩ := m1_log_moment
  intro K hK
  refine ⟨A * K, ?_⟩
  intro T hT
  apply hA K hK T
  intro j
  have he : T.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)) =
      T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico]
  rw [he]
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < ((j : ℝ) + 1) ^ 4)).mpr (hT j)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R1.H2 := by
  exact m1_log_square_bound
