import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R1.H1`

Any line-distinct family `T` of collinear triples across three pairwise disjoint sets
`W1, W2, W3` contains at most `|W1 ∪ W2 ∪ W3| / 3` triples lying on vertical lines, leaving
at least `(η / 2) * |W1 ∪ W2 ∪ W3|^2` non-vertical triples once `|W1 ∪ W2 ∪ W3|` is large.
-/

namespace Erdos101R1H1R1H1R1H2R1H1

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
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have h0' : q 0 = p 0 := h0.symm
      change (u 1 - p 1) / (q 1 - p 1) * (q 0 - p 0) + p 0 = u 0
      rw [h0', sub_self, mul_zero, zero_add]; exact hu0.symm
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change (u 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) + p 1 = u 1
      rw [div_mul_cancel₀ _ h1]; ring

end Erdos101R1H1R1H1R1H2R1H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro η hη
  refine ⟨max 1 (Nat.ceil (2 / (3 * η)) + 1), ?_⟩
  intro W1 W2 W3 hd12 hd13 hd23 hN _ T hTcard hTmem hTinj
  let U := W1 ∪ W2 ∪ W3
  let Tv := T.filter (fun e => e.1 0 = e.2.1 0 ∨ e.1 0 = e.2.2 0 ∨ e.2.1 0 = e.2.2 0)
  let Tnv := T.filter (fun e => e.1 0 ≠ e.2.1 0 ∧ e.1 0 ≠ e.2.2 0 ∧ e.2.1 0 ≠ e.2.2 0)
  have hTsub : T ⊆ Tv ∪ Tnv := by
    intro e he
    by_cases hv : e.1 0 = e.2.1 0 ∨ e.1 0 = e.2.2 0 ∨ e.2.1 0 = e.2.2 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hv⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, ?_, ?_, ?_⟩)
      · intro h; exact hv (Or.inl h)
      · intro h; exact hv (Or.inr (Or.inl h))
      · intro h; exact hv (Or.inr (Or.inr h))
  have hv_line : ∀ e ∈ Tv, (line[ℝ, e.1, e.2.1] : Set ℝ²) = {u : ℝ² | u 0 = e.1 0} := by
    intro e he
    obtain ⟨heT, hv⟩ := Finset.mem_filter.mp he
    obtain ⟨h1, h2, h3, hcol⟩ := hTmem e heT
    have h12 : e.1 ≠ e.2.1 := fun h => Finset.disjoint_left.mp hd12 h1 (h ▸ h2)
    have h13 : e.1 ≠ e.2.2 := fun h => Finset.disjoint_left.mp hd13 h1 (h ▸ h3)
    have h23 : e.2.1 ≠ e.2.2 := fun h => Finset.disjoint_left.mp hd23 h2 (h ▸ h3)
    rcases hv with h0 | h0 | h0
    · exact Erdos101R1H1R1H1R1H2R1H1.vertical_line_eq h12 h0
    · have hl : line[ℝ, e.1, e.2.2] = line[ℝ, e.1, e.2.1] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ e.1 e.2.1) hcol h13
      rw [← hl]
      exact Erdos101R1H1R1H1R1H2R1H1.vertical_line_eq h13 h0
    · have hl : line[ℝ, e.2.1, e.2.2] = line[ℝ, e.1, e.2.1] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ e.1 e.2.1) hcol h23
      have hset := Erdos101R1H1R1H1R1H2R1H1.vertical_line_eq h23 h0
      have he1mem : e.1 ∈ (line[ℝ, e.2.1, e.2.2] : Set ℝ²) := by
        rw [hl]; exact left_mem_affineSpan_pair ℝ e.1 e.2.1
      rw [hset] at he1mem
      have h10 : e.1 0 = e.2.1 0 := he1mem
      rw [← hl, hset, ← h10]
  have hdisj : (Tv : Set (ℝ² × ℝ² × ℝ²)).PairwiseDisjoint (fun e => ({e.1, e.2.1, e.2.2} : Finset ℝ²)) := by
    intro e₁ he₁ e₂ he₂ hne
    have hL₁ := hv_line e₁ he₁
    have hL₂ := hv_line e₂ he₂
    have he₁T := (Finset.mem_filter.mp he₁).1
    have he₂T := (Finset.mem_filter.mp he₂).1
    have hmem₁ : ∀ r ∈ ({e₁.1, e₁.2.1, e₁.2.2} : Finset ℝ²), r 0 = e₁.1 0 := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      have hrL : r ∈ (line[ℝ, e₁.1, e₁.2.1] : Set ℝ²) := by
        rcases hr with rfl | rfl | rfl
        · exact left_mem_affineSpan_pair ℝ e₁.1 e₁.2.1
        · exact right_mem_affineSpan_pair ℝ e₁.1 e₁.2.1
        · exact (hTmem e₁ he₁T).2.2.2
      rw [hL₁] at hrL; exact hrL
    have hmem₂ : ∀ r ∈ ({e₂.1, e₂.2.1, e₂.2.2} : Finset ℝ²), r 0 = e₂.1 0 := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      have hrL : r ∈ (line[ℝ, e₂.1, e₂.2.1] : Set ℝ²) := by
        rcases hr with rfl | rfl | rfl
        · exact left_mem_affineSpan_pair ℝ e₂.1 e₂.2.1
        · exact right_mem_affineSpan_pair ℝ e₂.1 e₂.2.1
        · exact (hTmem e₂ he₂T).2.2.2
      rw [hL₂] at hrL; exact hrL
    apply Finset.disjoint_left.mpr
    intro r hr₁ hr₂
    apply hne
    apply hTinj he₁T he₂T
    apply SetLike.coe_injective
    rw [hL₁, hL₂, ← hmem₁ r hr₁, ← hmem₂ r hr₂]
  have hcard3 : ∀ e ∈ Tv, ({e.1, e.2.1, e.2.2} : Finset ℝ²).card = 3 := by
    intro e he
    obtain ⟨h1, h2, h3, _⟩ := hTmem e (Finset.mem_filter.mp he).1
    have h12 : e.1 ≠ e.2.1 := fun h => Finset.disjoint_left.mp hd12 h1 (h ▸ h2)
    have h13 : e.1 ≠ e.2.2 := fun h => Finset.disjoint_left.mp hd13 h1 (h ▸ h3)
    have h23 : e.2.1 ≠ e.2.2 := fun h => Finset.disjoint_left.mp hd23 h2 (h ▸ h3)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  have hsubU : Tv.biUnion (fun e => ({e.1, e.2.1, e.2.2} : Finset ℝ²)) ⊆ U := by
    intro r hr
    obtain ⟨e, he, hr3⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨h1, h2, h3, _⟩ := hTmem e (Finset.mem_filter.mp he).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr3
    rcases hr3 with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
    · exact Finset.mem_union_right _ h3
  have hvert_nat : 3 * Tv.card ≤ U.card := by
    calc 3 * Tv.card = ∑ _e ∈ Tv, 3 := by simp [mul_comm]
      _ = ∑ e ∈ Tv, ({e.1, e.2.1, e.2.2} : Finset ℝ²).card := (Finset.sum_congr rfl hcard3).symm
      _ = (Tv.biUnion (fun e => ({e.1, e.2.1, e.2.2} : Finset ℝ²))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ U.card := Finset.card_le_card hsubU
  have hcard_le : T.card ≤ Tv.card + Tnv.card :=
    (Finset.card_le_card hTsub).trans (Finset.card_union_le Tv Tnv)
  have hcard_R : (T.card : ℝ) ≤ (Tv.card : ℝ) + (Tnv.card : ℝ) := by exact_mod_cast hcard_le
  have hvert_R : 3 * (Tv.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hvert_nat
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    have : 1 ≤ U.card := (le_max_left 1 _).trans hN
    exact_mod_cast (show 0 < U.card by omega)
  have hU_gt : 2 / (3 * η) ≤ (U.card : ℝ) := by
    have hc : 2 / (3 * η) ≤ (Nat.ceil (2 / (3 * η)) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (2 / (3 * η)) ≤ U.card :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans hN)
    exact hc.trans (by exact_mod_cast hle)
  have hlin : (U.card : ℝ) / 3 ≤ (η / 2) * (U.card : ℝ) ^ 2 := by
    have h1 : 2 ≤ 3 * η * (U.card : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * η)).mp hU_gt
      linarith
    nlinarith
  refine ⟨Tnv, Finset.filter_subset _ T, by linarith, fun e he => (Finset.mem_filter.mp he).2⟩
