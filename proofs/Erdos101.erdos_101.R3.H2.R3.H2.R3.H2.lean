import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3
import Mathlib

/-!
# Apex Extraction, Four-Anchor Distinctness, and Cauchy-Schwarz Bounds for `Erdos101.R3.H2.R3.H2`
-/

-- Credit: @DPS0340

namespace Scratch101R3H2R3H2

open EuclideanGeometry Finset
open scoped BigOperators Classical

private lemma sum_deg_eq_three_mul_card {U : Finset ℝ²} {Δ : Finset (Finset ℝ²)}
    (hsub : Δ ⊆ U.powersetCard 3) :
    ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card = 3 * Δ.card := by
  have h1 : ∀ v ∈ U, (Δ.filter (fun s => v ∈ s)).card =
      ∑ s ∈ Δ, if v ∈ s then 1 else 0 := fun v _ => Finset.card_filter _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ s ∈ Δ, (∑ v ∈ U, if v ∈ s then 1 else 0) = 3 := by
    intro s hs
    have hsU := Finset.mem_powersetCard.mp (hsub hs)
    rw [← Finset.card_filter]
    have heq : U.filter (fun v => v ∈ s) = s := by
      ext v
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hv => hsU.1 hv
    rw [heq, hsU.2]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

theorem h1_apex_pigeonhole :
    ∀ (U : Finset ℝ²) (Δ : Finset (Finset ℝ²)),
      0 < U.card → Δ ⊆ U.powersetCard 3 →
      ∃ v ∈ U, 3 * Δ.card ≤ U.card * (Δ.filter (fun s => v ∈ s)).card := by
  intro U Δ hUpos hsub
  have hne : U.Nonempty := Finset.card_pos.mp hUpos
  by_contra! hlt
  have hsum := sum_deg_eq_three_mul_card hsub
  have hmul_lt : U.card * ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card <
      U.card * (3 * Δ.card) := by
    calc
      U.card * ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card
          = ∑ v ∈ U, U.card * (Δ.filter (fun s => v ∈ s)).card := Finset.mul_sum _ _ _
      _ < ∑ _v ∈ U, 3 * Δ.card := Finset.sum_lt_sum_of_nonempty hne hlt
      _ = U.card * (3 * Δ.card) := by rw [Finset.sum_const, smul_eq_mul]
  rw [hsum] at hmul_lt
  exact lt_irrefl _ hmul_lt

theorem h1_four_anchors_distinct :
    ∀ (B : Finset ℝ²) (p a b c₁ d : ℝ²),
      p ∉ B → a ∈ B → b ∈ B → c₁ ∈ B → d ∈ B →
      a ≠ b → c₁ ≠ d → line[ℝ, a, b] ≠ line[ℝ, c₁, d] →
      p ∈ line[ℝ, a, b] → p ∈ line[ℝ, c₁, d] →
      ({a, b, c₁, d} : Finset ℝ²).card = 4 := by
  intro B p a b c₁ d hpB ha hb hc₁ hd hab hcd hline hpab hpcd
  have hpa : p ≠ a := fun h => hpB (h ▸ ha)
  have hpb : p ≠ b := fun h => hpB (h ▸ hb)
  have hpc : p ≠ c₁ := fun h => hpB (h ▸ hc₁)
  have hpd : p ≠ d := fun h => hpB (h ▸ hd)
  have hline_ap : line[ℝ, a, p] = line[ℝ, a, b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a b) hpab hpa.symm
  have hline_bp : line[ℝ, b, p] = line[ℝ, a, b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ a b) hpab hpb.symm
  have hac : a ≠ c₁ := fun h => by
    subst h
    have hcp : line[ℝ, a, p] = line[ℝ, a, d] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a d) hpcd hpa.symm
    exact hline (hline_ap.symm.trans hcp)
  have had : a ≠ d := fun h => by
    subst h
    have hdp : line[ℝ, a, p] = line[ℝ, c₁, a] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ c₁ a) hpcd hpa.symm
    exact hline (hline_ap.symm.trans hdp)
  have hbc : b ≠ c₁ := fun h => by
    subst h
    have hcp : line[ℝ, b, p] = line[ℝ, b, d] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ b d) hpcd hpb.symm
    exact hline (hline_bp.symm.trans hcp)
  have hbd : b ≠ d := fun h => by
    subst h
    have hdp : line[ℝ, b, p] = line[ℝ, c₁, b] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ c₁ b) hpcd hpb.symm
    exact hline (hline_bp.symm.trans hdp)
  simp [hab, hac, had, hbc, hbd, hcd]

theorem h2_triangle_cs :
    ∀ (U : Finset ℝ²) (Δ : Finset (Finset ℝ²)),
      Δ ⊆ U.powersetCard 3 →
      9 * Δ.card ^ 2 ≤ U.card * ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card ^ 2 := by
  intro U Δ hsub
  have hsum_nat := sum_deg_eq_three_mul_card hsub
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ))
    (fun v => ((Δ.filter (fun s => v ∈ s)).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum : ∑ v ∈ U, ((Δ.filter (fun s => v ∈ s)).card : ℝ) = 3 * (Δ.card : ℝ) := by
    exact_mod_cast hsum_nat
  rw [hsum] at hcs
  have hreal : (9 * Δ.card ^ 2 : ℝ) ≤
      (U.card : ℝ) * ∑ v ∈ U, ((Δ.filter (fun s => v ∈ s)).card : ℝ) ^ 2 := by
    linarith
  exact_mod_cast hreal

end Scratch101R3H2R3H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3.H2 := Scratch101R3H2R3H2.h2_triangle_cs
