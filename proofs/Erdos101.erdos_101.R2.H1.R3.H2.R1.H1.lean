import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R2.H1.R3.H2.R1.H1`

Distinct vertical lines are pairwise disjoint on `S`, and each triple `e ∈ T₀` supplies three
distinct collinear points of `S` on its unique line, so at most `|S| / 3` triples have
`(e.1 : ℝ²) 0 = (e.2.1 : ℝ²) 0`. Removing them leaves at least `(η₀ / 2) * |S|^2` triples.
-/

namespace Erdos101R2H1R3H2R1H1

open EuclideanGeometry
open scoped Classical

private lemma vertical_line_eq {p q : ℝ²} (hpq : p ≠ q) (h0 : p 0 = q 0) :
    (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | u 0 = p 0} := by
  have h1 : q 1 - p 1 ≠ 0 := by
    intro h
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact (sub_eq_zero.mp h).symm
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    change (AffineMap.lineMap p q t) 0 = p 0
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h0]
  · intro hu0
    refine ⟨(u 1 - p 1) / (q 1 - p 1), ?_⟩
    ext i
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · simpa [← h0] using hu0.symm
    · simp [div_mul_cancel₀ _ h1]

end Erdos101R2H1R3H2R1H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1.H1 := by
  intro η₀ hη₀
  refine ⟨max 1 (Nat.ceil (2 / (3 * η₀)) + 1), ?_⟩
  intro S hN _ T₀ _ hTcard hTinj hTmem a b d hTbar
  let Tv := T₀.filter (fun e => (e.1 : ℝ²) 0 = (e.2.1 : ℝ²) 0)
  let Tnv := T₀.filter (fun e => (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0)
  have hTsub : T₀ ⊆ Tv ∪ Tnv := by
    intro e he
    by_cases hv : (e.1 : ℝ²) 0 = (e.2.1 : ℝ²) 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hv⟩)
  have hdisj : (Tv : Set (S × S × S)).PairwiseDisjoint
      (fun e => ({(e.1 : ℝ²), (e.2.1 : ℝ²), (e.2.2 : ℝ²)} : Finset ℝ²)) := by
    intro e₁ he₁ e₂ he₂ hne
    obtain ⟨he₁T, h0₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨he₂T, h0₂⟩ := Finset.mem_filter.mp he₂
    have h12₁ : (e₁.1 : ℝ²) ≠ (e₁.2.1 : ℝ²) := fun h => (hTmem e₁ he₁T).1 (Subtype.ext h)
    have h12₂ : (e₂.1 : ℝ²) ≠ (e₂.2.1 : ℝ²) := fun h => (hTmem e₂ he₂T).1 (Subtype.ext h)
    have hL₁ := Erdos101R2H1R3H2R1H1.vertical_line_eq h12₁ h0₁
    have hL₂ := Erdos101R2H1R3H2R1H1.vertical_line_eq h12₂ h0₂
    have hmem₁ : ∀ r ∈ ({(e₁.1 : ℝ²), (e₁.2.1 : ℝ²), (e₁.2.2 : ℝ²)} : Finset ℝ²), r 0 = (e₁.1 : ℝ²) 0 := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · rfl
      · exact h0₁.symm
      · obtain ⟨hab, heq, _⟩ := hTbar e₁ he₁T
        rw [← heq]
        change ((a e₁.1 e₁.2.2 : ℝ) • (e₁.1 : ℝ²) + (b e₁.2.1 e₁.2.2 : ℝ) • (e₁.2.1 : ℝ²)) 0 = (e₁.1 : ℝ²) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h0₁' : (e₁.2.1 : ℝ²) 0 = (e₁.1 : ℝ²) 0 := h0₁.symm
        rw [h0₁']; linear_combination (e₁.1 : ℝ²) 0 * hab
    have hmem₂ : ∀ r ∈ ({(e₂.1 : ℝ²), (e₂.2.1 : ℝ²), (e₂.2.2 : ℝ²)} : Finset ℝ²), r 0 = (e₂.1 : ℝ²) 0 := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · rfl
      · exact h0₂.symm
      · obtain ⟨hab, heq, _⟩ := hTbar e₂ he₂T
        rw [← heq]
        change ((a e₂.1 e₂.2.2 : ℝ) • (e₂.1 : ℝ²) + (b e₂.2.1 e₂.2.2 : ℝ) • (e₂.2.1 : ℝ²)) 0 = (e₂.1 : ℝ²) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h0₂' : (e₂.2.1 : ℝ²) 0 = (e₂.1 : ℝ²) 0 := h0₂.symm
        rw [h0₂']; linear_combination (e₂.1 : ℝ²) 0 * hab
    apply Finset.disjoint_left.mpr
    intro r hr₁ hr₂
    apply hne
    apply hTinj he₁T he₂T
    apply SetLike.coe_injective
    rw [hL₁, hL₂, ← hmem₁ r hr₁, ← hmem₂ r hr₂]
  have hcard3 : ∀ e ∈ Tv, ({(e.1 : ℝ²), (e.2.1 : ℝ²), (e.2.2 : ℝ²)} : Finset ℝ²).card = 3 := by
    intro e he
    obtain ⟨h12, h13, h23, _⟩ := hTmem e (Finset.mem_filter.mp he).1
    have h12' : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) := fun h => h12 (Subtype.ext h)
    have h13' : (e.1 : ℝ²) ≠ (e.2.2 : ℝ²) := fun h => h13 (Subtype.ext h)
    have h23' : (e.2.1 : ℝ²) ≠ (e.2.2 : ℝ²) := fun h => h23 (Subtype.ext h)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23']
    · simp [h12', h13']
  have hsubS : Tv.biUnion (fun e => ({(e.1 : ℝ²), (e.2.1 : ℝ²), (e.2.2 : ℝ²)} : Finset ℝ²)) ⊆ S := by
    intro r hr
    obtain ⟨e, _, hr3⟩ := Finset.mem_biUnion.mp hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr3
    rcases hr3 with rfl | rfl | rfl
    · exact e.1.2
    · exact e.2.1.2
    · exact e.2.2.2
  have hvert_nat : 3 * Tv.card ≤ S.card := by
    calc 3 * Tv.card = ∑ _e ∈ Tv, 3 := by simp [mul_comm]
      _ = ∑ e ∈ Tv, ({(e.1 : ℝ²), (e.2.1 : ℝ²), (e.2.2 : ℝ²)} : Finset ℝ²).card := (Finset.sum_congr rfl hcard3).symm
      _ = (Tv.biUnion (fun e => ({(e.1 : ℝ²), (e.2.1 : ℝ²), (e.2.2 : ℝ²)} : Finset ℝ²))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card hsubS
  have hcard_le : T₀.card ≤ Tv.card + Tnv.card :=
    (Finset.card_le_card hTsub).trans (Finset.card_union_le Tv Tnv)
  have hcard_R : (T₀.card : ℝ) ≤ (Tv.card : ℝ) + (Tnv.card : ℝ) := by exact_mod_cast hcard_le
  have hvert_R : 3 * (Tv.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hvert_nat
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    have : 1 ≤ S.card := (le_max_left 1 _).trans hN
    exact_mod_cast (show 0 < S.card by omega)
  have hS_gt : 2 / (3 * η₀) ≤ (S.card : ℝ) := by
    have hc : 2 / (3 * η₀) ≤ (Nat.ceil (2 / (3 * η₀)) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (2 / (3 * η₀)) ≤ S.card :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans hN)
    exact hc.trans (by exact_mod_cast hle)
  have hlin : (S.card : ℝ) / 3 ≤ (η₀ / 2) * (S.card : ℝ) ^ 2 := by
    have h1 : 2 ≤ 3 * η₀ * (S.card : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * η₀)).mp hS_gt
      linarith
    nlinarith
  refine ⟨Tnv, Finset.filter_subset _ T₀, by linarith, fun e he => (Finset.mem_filter.mp he).2⟩
