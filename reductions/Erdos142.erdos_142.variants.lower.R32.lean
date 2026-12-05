import FormalConjectures.ErdosProblems.«142»

/-!
# Reduction Erdos142.erdos_142.variants.lower.R32

A fresh split of Erdős problem 142 (lower), distinct from the splits already used:
R1 (power saving for k=3 and separately for every k>=4), R2 (divergent reciprocal
blocks), R3/R9 (dyadic windows / weighted dyadic densities), R8/R20/R22
(Roth plus antitonicity or big-O comparison), R10/R31 (parity of k), R11/R50
(residues mod 4), R12 (prime versus composite), R21 (regime k=2 / k=3 / k>=4),
R30 (residues mod 3) and R41 (absolute length threshold). Here the range k>=3 is
partitioned by divisibility by 5: H1 is one positive logarithmic power saving
valid simultaneously for every multiple of 5, and H2 is one such saving valid
simultaneously for every non-multiple of 5. The degenerate length k=2 is settled
by the elementary counting bound. Both families are genuine, independent
subproblems and neither hypothesis mentions the target, main or the other one.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- A positive logarithmic power saving, uniform over all progression lengths k>=3 that are multiples of 5. -/
def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 3 ≤ k → 5 ∣ k → ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

/-- A positive logarithmic power saving, uniform over all progression lengths k>=3 that are not multiples of 5. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 3 ≤ k → ¬ 5 ∣ k → ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

lemma card_bound_two (N : ℕ) : r 2 N ≤ 1 := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro A hA hAP
    have hEmpty : A = ∅ := Set.subset_empty_iff.mp (by simpa using hA)
    exact (Set.not_isAPOfLength_empty (by decide) (hEmpty ▸ hAP)).elim
  · rintro m ⟨A, _, hA, rfl⟩
    by_contra! hLarge
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hLarge
    have hf (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) : False := by
      have hSub : ({x, y} : Set ℕ) ⊆ (A : Set ℕ) := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      have hTwo := hA _ hSub (Nat.isAPOfLength_pair hxy)
      exact (by decide : ¬ ((2 : ℕ) : ℕ∞) ≤ 1) hTwo
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hf a b ha hb hlt
    · exact hf b a hb ha hgt

lemma of_power_saving (k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)) :
    (fun N ↦ (r k N : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ) / log (N : ℝ)) := by
  have hLog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hPow : Tendsto (fun N : ℕ ↦ log (N : ℝ) ^ (-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp hLog
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [hbound, hLog.eventually (eventually_gt_atTop (0 : ℝ)),
    hPow.eventually (gt_mem_nhds hc)] with N hN hLogN hSmall
  have hPos : 0 < log (N : ℝ) := hLogN
  have hNN : 0 ≤ (N : ℝ) / log (N : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hNN]
  calc
    (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε) := hN
    _ = log (N : ℝ) ^ (-ε) * ((N : ℝ) / log (N : ℝ)) := by
      rw [rpow_add hPos, rpow_one, rpow_neg hPos.le]
      field_simp
    _ ≤ c * ((N : ℝ) / log (N : ℝ)) := mul_le_mul_of_nonneg_right hSmall.le hNN

lemma two_littleO :
    (fun N ↦ (r 2 N : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ) / log (N : ℝ)) := by
  have hT : Tendsto (fun N : ℕ ↦ log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [hT.eventually (gt_mem_nhds hc), eventually_gt_atTop (1 : ℕ)] with N hN hLarge
  have hOne : 1 < (N : ℝ) := by exact_mod_cast hLarge
  have hPos : 0 < log (N : ℝ) := log_pos hOne
  have hNat : 0 < (N : ℝ) := zero_lt_one.trans hOne
  have hcard : (r 2 N : ℝ) ≤ 1 := by exact_mod_cast card_bound_two N
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  apply hcard.trans
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hPos).mpr
  simpa using ((div_lt_iff₀ hNat).mp hN).le

theorem main : H1 → H2 → type_of% @Erdos142.erdos_142.variants.lower := by
  intro hMul5 hNot5 k hk
  by_cases hk2 : k = 2
  · subst k
    exact two_littleO
  by_cases hdiv : 5 ∣ k
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨ε, hε, hbound⟩ := hMul5
    exact of_power_saving k ε hε (hbound k hk3 hdiv)
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨ε, hε, hbound⟩ := hNot5
    exact of_power_saving k ε hε (hbound k hk3 hdiv)

end OMA.R_Erdos142_erdos_142_variants_lower_R32
