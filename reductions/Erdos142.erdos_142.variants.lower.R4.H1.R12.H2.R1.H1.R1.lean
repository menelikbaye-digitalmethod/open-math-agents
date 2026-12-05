import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R1
import Mathlib

/-!
# Split `R4.H1.R12.H2.R1.H1` (`3 ≤ k`) into `r 3 N ≤ N / (log N) ^ 3` and `k ≥ 4` quasipolynomial density

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R1.H1` (cyclic progression-free
density bound on `B ⊆ Iio M` with `M / (log M) ^ 3 < B.ncard` for all `k ≥ 3`) to:
- `H1`: the `k = 3` saving `r 3 N ≤ N / (log N) ^ 3` eventually (proved by Kelley–Meka).
- `H2`: the `k ≥ 4` super-polylogarithmic saving `r k N ≤ N * exp (-c * (log (log N)) ^ A)` with
  `A > 1`, `c > 0`.

From either `H1` (`k = 3`) or `H2` (`k ≥ 4`, since `A > 1` gives `exp (-c * (log (log M)) ^ A) ≤
(log M) ^ (-3)` eventually), we get `r k M ≤ M / (log M) ^ 3`. Translating `B ⊆ Iio M` by `+1`
into `Icc 1 M` gives `r k M < S.card`, yielding an integer `k`-AP `a' + i * d ∈ S` with `0 < d`,
hence `d < M` and `((a' - 1) + i * d) % M = (a' - 1) + i * d ∈ B`.
-/
-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R1_H1_R1

open Erdos142 Filter Real Set

/-- Kelley–Meka logarithmic saving for `3`-AP-free subsets: `r 3 N ≤ N / (log N) ^ 3` eventually. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r 3 N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ 3

/-- Super-polylogarithmic density saving for `k`-AP-free subsets (`k ≥ 4`, exponent `A > 1`). -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

lemma apFree_iff_no_ap {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma card_le_r_of_free {k M : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 M) (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Erdos142.r k M := by
  apply le_csSup
  · refine ⟨M, ?_⟩
    rintro _ ⟨T, hT, -, rfl⟩
    simpa using Finset.card_le_card hT
  · exact ⟨S, hS, hfree, rfl⟩

lemma exp_superpoly_le_inv_log_cube {A c : ℝ} (hA : 1 < A) (hc : 0 < c) :
    ∀ᶠ M : ℕ in Filter.atTop,
      Real.exp (-c * Real.log (Real.log (M : ℝ)) ^ A) ≤ (Real.log (M : ℝ) ^ 3)⁻¹ := by
  have hlogM : Tendsto (fun M : ℕ => Real.log (M : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hllM : Tendsto (fun M : ℕ => Real.log (Real.log (M : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp hlogM
  have hpow : Tendsto (fun M : ℕ => Real.log (Real.log (M : ℝ)) ^ (A - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hA)).comp hllM
  filter_upwards [hlogM.eventually_gt_atTop 1, hllM.eventually_gt_atTop 0,
    hpow.eventually_ge_atTop (3 / c)] with M hlM hllpos hpc
  have hmul : 3 ≤ c * Real.log (Real.log (M : ℝ)) ^ (A - 1) := by
    have := mul_le_mul_of_nonneg_left hpc hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hsplit : Real.log (Real.log (M : ℝ)) ^ A =
      Real.log (Real.log (M : ℝ)) ^ (A - 1) * Real.log (Real.log (M : ℝ)) := by
    conv_lhs => rw [show A = (A - 1) + 1 by ring]
    rw [Real.rpow_add hllpos, Real.rpow_one]
  have hcore : 3 * Real.log (Real.log (M : ℝ)) ≤ c * Real.log (Real.log (M : ℝ)) ^ A := by
    calc 3 * Real.log (Real.log (M : ℝ))
        ≤ (c * Real.log (Real.log (M : ℝ)) ^ (A - 1)) * Real.log (Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul hllpos.le
      _ = c * Real.log (Real.log (M : ℝ)) ^ A := by rw [hsplit]; ring
  have hlpos : 0 < Real.log (M : ℝ) := lt_trans zero_lt_one hlM
  have hrhs : (Real.log (M : ℝ) ^ 3)⁻¹ = Real.exp (-(3 * Real.log (Real.log (M : ℝ)))) := by
    rw [Real.exp_neg, show 3 * Real.log (Real.log (M : ℝ)) =
      Real.log (Real.log (M : ℝ)) * ((3 : ℕ) : ℝ) by norm_num; ring]
    rw [Real.exp_mul, Real.exp_log hlpos, Real.rpow_natCast]
  rw [hrhs]
  apply Real.exp_le_exp.mpr
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R1.H1 := by
  intro h3 hge4 k hk
  have hr_bound : ∀ᶠ M : ℕ in Filter.atTop,
      (Erdos142.r k M : ℝ) ≤ (M : ℝ) / Real.log (M : ℝ) ^ 3 := by
    rcases eq_or_lt_of_le hk with rfl | hk4
    · exact h3
    · obtain ⟨A, c, hA, hc, hN⟩ := hge4 k (by omega)
      filter_upwards [hN, exp_superpoly_le_inv_log_cube hA hc] with M hM hexp
      calc (Erdos142.r k M : ℝ)
          ≤ (M : ℝ) * Real.exp (-c * Real.log (Real.log (M : ℝ)) ^ A) := hM
        _ ≤ (M : ℝ) * (Real.log (M : ℝ) ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg M)
        _ = (M : ℝ) / Real.log (M : ℝ) ^ 3 := div_eq_mul_inv _ _ |>.symm
  filter_upwards [hr_bound, eventually_ge_atTop 1] with M hMr _hM1 B hB hlt
  have hBfin : B.Finite := (Set.finite_Iio M).subset hB
  let Bfin : Finset ℕ := hBfin.toFinset
  let S : Finset ℕ := Bfin.image (· + 1)
  have hScard : S.card = B.ncard := by
    rw [Finset.card_image_of_injective _ Nat.succ_injective]
    rw [← Set.ncard_coe_finset Bfin, hBfin.coe_toFinset]
  have hSsub : S ⊆ Finset.Icc 1 M := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxB : x ∈ B := hBfin.mem_toFinset.mp hx
    have hxlt : x < M := hB hxB
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hnotfree : ¬ (S : Set ℕ).IsAPOfLengthFree k := by
    intro hfree
    have hle : (S.card : ℝ) ≤ (Erdos142.r k M : ℝ) := by
      exact_mod_cast card_le_r_of_free hSsub hfree
    have hlt' : (Erdos142.r k M : ℝ) < (S.card : ℝ) := by
      rw [hScard]
      exact lt_of_le_of_lt hMr hlt
    linarith
  obtain ⟨a', d, hd, hap⟩ := (apFree_iff_no_ap (by omega : 1 < k)).not_left.mp hnotfree
  have ha'_mem : a' ∈ S := by simpa using hap 0 (by omega)
  have ha1_mem : a' + d ∈ S := by simpa using hap 1 (by omega)
  have ha'_ge : 1 ≤ a' := (Finset.mem_Icc.mp (hSsub ha'_mem)).1
  have ha1_le : a' + d ≤ M := (Finset.mem_Icc.mp (hSsub ha1_mem)).2
  refine ⟨a' - 1, d, hd, by omega, ?_⟩
  intro i hi
  obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp (hap i hi)
  have hxB : x ∈ B := hBfin.mem_toFinset.mp hx
  have hxlt : x < M := hB hxB
  have hxi : a' - 1 + i * d = x := by omega
  rw [hxi, Nat.mod_eq_of_lt hxlt]
  exact hxB

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R1_H1_R1
