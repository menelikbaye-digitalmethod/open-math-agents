import FormalConjectures.ErdosProblems.«142»

/-!
# Reduction Erdos142.erdos_142.variants.lower.R30

A fresh split of Erdos problem 142 (lower), distinct from earlier reductions: R1 splits
k=3 from k>=4; R3 uses dyadic windows; R4/R8/R20 use r_2<=1 plus a Roth/big-O bridge; R9
uses weighted dyadic densities; R10 partitions the range k>=3 by the parity of k. Here the
range k>=3 is instead partitioned modulo 3: the multiples of three are handled by one
positive logarithmic power saving valid simultaneously for all k >= 3 with k % 3 = 0, and
the two other residue classes by one such saving valid simultaneously for all k >= 4 with
k % 3 = 1 or k % 3 = 2. The degenerate length k = 2 is settled by the elementary counting
bound. Both families are genuine, independent subproblems; neither hypothesis mentions the
target, main, or the other hypothesis.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- A positive logarithmic power saving, uniform over all k >= 3 divisible by three. -/
def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 3 ≤ k → k % 3 = 0 → ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

/-- A positive logarithmic power saving, uniform over all k >= 4 not divisible by three. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 4 ≤ k → (k % 3 = 1 ∨ k % 3 = 2) → ∀ᶠ N : ℕ in atTop,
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
  intro hThree hOther k hk
  by_cases hk2 : k = 2
  · subst k
    exact two_littleO
  by_cases hdiv3 : k % 3 = 0
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨ε, hε, hbound⟩ := hThree
    exact of_power_saving k ε hε (hbound k hk3 hdiv3)
  · have hkmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
    have hk4 : 4 ≤ k := by omega
    obtain ⟨ε, hε, hbound⟩ := hOther
    exact of_power_saving k ε hε (hbound k hk4 hkmod)

end OMA.R_Erdos142_erdos_142_variants_lower_R30
