import FormalConjectures.ErdosProblems.«142»

/-
# Reduction Erdos142.erdos_142.variants.lower.R51

A fresh decomposition of the logarithmic lower bound for Erdos problem 142. Earlier root
reductions split by parity (R11, R31), residues mod 3 (R10, R30), residues mod 4 (R50),
an absolute length threshold (R41), prime versus composite (R12), the regimes k=2/3/>=4
(R20, R21, R8), dyadic windows (R3) and weighted dyadic densities (R9). Here the lengths
k >= 3 are partitioned by the residue of k modulo five: H1 carries residues 0, 1 and 2,
H2 carries residues 3 and 4. The degenerate length k = 2 also has residue 2 but is settled
separately by the elementary counting bound. Both hypotheses are genuine, independent
subproblems and neither mentions the target, main, or the other hypothesis.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- A positive logarithmic power saving, uniform over lengths with k % 5 in {0,1,2}. -/
def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 3 ≤ k → k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 → ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

/-- A positive logarithmic power saving, uniform over lengths with k % 5 in {3,4}. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 3 ≤ k → k % 5 = 3 ∨ k % 5 = 4 → ∀ᶠ N : ℕ in atTop,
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
      exact (by decide : ¬ ((2 : ℕ∞) : ℕ∞) ≤ 1) hTwo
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
  intro hLow hHigh k hk
  by_cases hk2 : k = 2
  · subst k
    exact two_littleO
  have hk3 : 3 ≤ k := by omega
  by_cases hSmall : k % 5 ≤ 2
  · have hres : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 := by omega
    obtain ⟨ε, hε, hbound⟩ := hLow
    exact of_power_saving k ε hε (hbound k hk3 hres)
  · have hres : k % 5 = 3 ∨ k % 5 = 4 := by omega
    obtain ⟨ε, hε, hbound⟩ := hHigh
    exact of_power_saving k ε hε (hbound k hk3 hres)

end OMA.R_Erdos142_erdos_142_variants_lower_R51
