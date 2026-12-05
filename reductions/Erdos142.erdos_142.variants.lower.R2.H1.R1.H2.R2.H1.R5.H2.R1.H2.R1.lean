import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5_H2_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The usual cutoff of N positive-step 3-APs can be raised. If T counts all 3-APs
and R = r 3 N, then T^3 * R ≤ N^4 and the given cubic bound imply
|S| ≤ 4 * N * (R/N)^(5/9). Beyond this cutoff, at least one of the two classes
of differences, separated at sqrt N, crosses the cutoff after doubling.
This leaves two distinct problems on short and long common differences.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5_H2_R1_H2_R1

open Finset Erdos142

def H1 : Prop :=
  ∃ θ C : ℝ, ∃ m₀ : ℕ, 1 / 2 < θ ∧ 0 < C ∧
    ∀ (m : ℕ) (S : Finset ℕ), m₀ ≤ m → 1 ≤ m →
      let N : ℕ := 2 ^ m
      let R := r 3 N
      let T := (S ×ˢ Icc 1 N).filter (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)
      S ⊆ Icc 1 N → (S : Set ℕ).IsAPOfLengthFree 4 →
      N < T.card → S.card ^ 3 ≤ 64 * T.card * R ^ 2 →
      N ^ 4 < (2 * (T.filter (fun p => p.2 ^ 2 ≤ N)).card) ^ 3 * R →
      (S.card : ℝ) ≤ C * (N : ℝ) * ((R : ℝ) / (N : ℝ)) ^ θ

def H2 : Prop :=
  ∃ θ C : ℝ, ∃ m₀ : ℕ, 1 / 2 < θ ∧ 0 < C ∧
    ∀ (m : ℕ) (S : Finset ℕ), m₀ ≤ m → 1 ≤ m →
      let N : ℕ := 2 ^ m
      let R := r 3 N
      let T := (S ×ˢ Icc 1 N).filter (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)
      S ⊆ Icc 1 N → (S : Set ℕ).IsAPOfLengthFree 4 →
      N < T.card → S.card ^ 3 ≤ 64 * T.card * R ^ 2 →
      N ^ 4 < (2 * (T.filter (fun p => ¬ p.2 ^ 2 ≤ N)).card) ^ 3 * R →
      (S.card : ℝ) ≤ C * (N : ℝ) * ((R : ℝ) / (N : ℝ)) ^ θ

private theorem moderateCount {s N R T : ℝ} (hs : 0 ≤ s) (hN : 0 < N)
    (hR : 0 ≤ R)
    (hcube : s ^ 3 ≤ 64 * T * R ^ 2) (hthreshold : T ^ 3 * R ≤ N ^ 4) :
    s ≤ 4 * N * (R / N) ^ (5 / 9 : ℝ) := by
  have hpower : s ^ 9 ≤ (64 * T * R ^ 2) ^ 3 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (pow_nonneg hs 3) hcube 3
  have hrpow : ((R / N) ^ (5 / 9 : ℝ)) ^ (9 : ℕ) = (R / N) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul (div_nonneg hR hN.le)]
    norm_num
  apply (pow_le_pow_iff_left₀ hs (by positivity) (by decide : (9 : ℕ) ≠ 0)).mp
  calc
    s ^ 9 ≤ (64 * T * R ^ 2) ^ 3 := hpower
    _ = 64 ^ 3 * R ^ 5 * (T ^ 3 * R) := by ring
    _ ≤ 64 ^ 3 * R ^ 5 * N ^ 4 :=
      mul_le_mul_of_nonneg_left hthreshold (by positivity)
    _ = (4 * N * (R / N) ^ (5 / 9 : ℝ)) ^ 9 := by
      rw [mul_pow, hrpow, div_pow]
      field_simp [hN.ne']
      ring

private theorem weakenBound {s N R θ θ' C C' : ℝ}
    (hN : 0 ≤ N) (hR : 0 ≤ R) (hle : R ≤ 1) (ht : 0 ≤ θ)
    (ht' : θ ≤ θ') (hc : 0 ≤ C) (hc' : C ≤ C')
    (h : s ≤ C * N * R ^ θ') :
    s ≤ C' * N * R ^ θ :=
  h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hc' hN)
    (Real.rpow_le_rpow_of_exponent_ge' hR hle ht ht')
    (Real.rpow_nonneg hR _) (mul_nonneg (hc.trans hc') hN))

private theorem maxCard_le (k N : ℕ) : r k N ≤ N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨S, hS, -, rfl⟩
  exact (card_le_card hS).trans (by simp)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5_H2_R1.H2 := by
  rintro ⟨θs, Cs, ms, hθs, hCs, hs⟩ ⟨θl, Cl, ml, hθl, hCl, hl⟩
  let θ : ℝ := min (5 / 9) (min θs θl)
  let C : ℝ := max 4 (max Cs Cl)
  have hθ : (1 / 2 : ℝ) < θ := lt_min (by norm_num) (lt_min hθs hθl)
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  refine ⟨θ, C, max ms ml, hθ, hC, ?_⟩
  intro m S hm hm1 hS hfree hlarge hcube
  let N : ℕ := 2 ^ m
  let R := r 3 N
  let T := (S ×ˢ Icc 1 N).filter (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)
  let short := T.filter (fun p => p.2 ^ 2 ≤ N)
  let long := T.filter (fun p => ¬ p.2 ^ 2 ≤ N)
  have hpartition : short.card + long.card = T.card :=
    card_filter_add_card_filter_not (s := T) (fun p : ℕ × ℕ => p.2 ^ 2 ≤ N)
  have hN : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hR := show (0 : ℝ) ≤ (R : ℝ) by positivity
  have hδ : (R : ℝ) / (N : ℝ) ≤ 1 := by
    exact (div_le_one hN).mpr (by exact_mod_cast maxCard_le 3 N)
  have hδ0 := div_nonneg hR hN.le
  have ht0 : 0 ≤ θ := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hθ.le
  change (S.card : ℝ) ≤ C * (N : ℝ) * ((R : ℝ) / (N : ℝ)) ^ θ
  by_cases hshort : N ^ 4 < (2 * short.card) ^ 3 * R
  · apply weakenBound hN.le hδ0 hδ ht0 ((min_le_right _ _).trans (min_le_left _ _))
      hCs.le ((le_max_left _ _).trans (le_max_right _ _))
    exact hs m S ((le_max_left _ _).trans hm) hm1 hS hfree hlarge hcube hshort
  by_cases hlong : N ^ 4 < (2 * long.card) ^ 3 * R
  · apply weakenBound hN.le hδ0 hδ ht0 ((min_le_right _ _).trans (min_le_right _ _))
      hCl.le ((le_max_right _ _).trans (le_max_right _ _))
    exact hl m S ((le_max_right _ _).trans hm) hm1 hS hfree hlarge hcube hlong
  have hmoderate : T.card ^ 3 * R ≤ N ^ 4 := by
    rcases le_total short.card long.card with h | h
    · exact (Nat.mul_le_mul_right R (Nat.pow_le_pow_left (by omega : T.card ≤ 2 * long.card) 3)).trans (le_of_not_gt hlong)
    · exact (Nat.mul_le_mul_right R (Nat.pow_le_pow_left (by omega : T.card ≤ 2 * short.card) 3)).trans (le_of_not_gt hshort)
  apply weakenBound hN.le hδ0 hδ ht0 (min_le_left _ _) (by norm_num : (0 : ℝ) ≤ 4)
    (le_max_left _ _)
  exact moderateCount (T := (T.card : ℝ)) (by positivity) hN hR
    (by exact_mod_cast hcube) (by exact_mod_cast hmoderate)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5_H2_R1_H2_R1
