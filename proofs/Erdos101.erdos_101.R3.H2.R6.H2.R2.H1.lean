import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R2
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Tactic

/-!
Proof of `Erdos101.erdos_101.R3.H2.R6.H2.R2.H1` via a self-contained K₄
counting and removal lemma built on Mathlib's `szemeredi_regularity`.
-/

namespace OMA.R3H2R6H2R2H1Local

open SimpleGraph Finset Finpartition
open scoped BigOperators Classical

private abbrev isK4Tuple {V : Type} (G : SimpleGraph V) (t : V × V × V × V) : Prop :=
  G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2.1 ∧ G.Adj t.1 t.2.2.2 ∧
  G.Adj t.2.1 t.2.2.1 ∧ G.Adj t.2.1 t.2.2.2 ∧ G.Adj t.2.2.1 t.2.2.2

private theorem interedge_degree_sum {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    (G.interedges A B).card = ∑ a ∈ A, (B.filter (G.Adj a)).card := by
  rw [SimpleGraph.interedges, Rel.interedges_eq_biUnion, card_biUnion]
  · simp
  · intro a _ b _ hab
    apply Finset.disjoint_left.2
    intro x ha hb
    obtain ⟨y, _, ey⟩ := mem_map.1 ha
    obtain ⟨z, _, ez⟩ := mem_map.1 hb
    exact hab (congrArg Prod.fst (ey.trans ez.symm))

private theorem interedge_density {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty) :
    ((G.interedges A B).card : ℝ) =
      (G.edgeDensity A B : ℝ) * ((A.card : ℝ) * B.card) := by
  rw [G.edgeDensity_def, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast,
    Rat.cast_natCast, div_mul_cancel₀ _ (by positivity)]

private theorem few_bad_vertices_sub {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A B A' B' : Finset V}
    (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hB'ne : B'.Nonempty)
    {ρ d : ℝ} (hρ : 0 < ρ)
    (hB'sz : (B.card : ℝ) * ρ ≤ (B'.card : ℝ))
    (hU : G.IsUniform ρ A B) (hd : d ≤ (G.edgeDensity A B : ℝ)) :
    ((A'.filter (fun a => ((B'.filter (G.Adj a)).card : ℝ) < (d - ρ) * B'.card)).card : ℝ)
      ≤ ρ * A.card := by
  let c := (d - ρ) * B'.card
  let D := A'.filter (fun a => ((B'.filter (G.Adj a)).card : ℝ) < c)
  change (D.card : ℝ) ≤ ρ * A.card
  by_contra! h
  have hnD : D.Nonempty := card_pos.1 (by
    exact_mod_cast ((mul_nonneg hρ.le (Nat.cast_nonneg _)).trans_lt h))
  have hu := hU ((filter_subset _ _).trans hA') hB'
    (by simpa [mul_comm] using h.le) hB'sz
  have hlow : d - ρ < (G.edgeDensity D B' : ℝ) := by
    linarith only [(abs_lt.1 hu).1, hd]
  have hsum : ((G.interedges D B').card : ℝ) ≤ (D.card : ℝ) * c := by
    rw [interedge_degree_sum, Nat.cast_sum]
    calc
      _ ≤ ∑ _a ∈ D, c := sum_le_sum (fun a ha => (mem_filter.1 ha).2.le)
      _ = _ := by simp
  have hpos : 0 < (D.card : ℝ) * B'.card := by positivity
  rw [interedge_density G hnD hB'ne] at hsum
  have hhigh : (G.edgeDensity D B' : ℝ) ≤ d - ρ := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ ≤ (D.card : ℝ) * c := hsum
      _ = _ := by dsimp only [c]; ring
  exact hlow.not_ge hhigh

private theorem k4_counting {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {U₀ U₁ U₂ U₃ : Finset V}
    (_h0 : U₀.Nonempty) (h1 : U₁.Nonempty) (h2 : U₂.Nonempty) (h3 : U₃.Nonempty)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hu01 : G.IsUniform (d ^ 2 / 16) U₀ U₁)
    (hu02 : G.IsUniform (d ^ 2 / 16) U₀ U₂)
    (hu03 : G.IsUniform (d ^ 2 / 16) U₀ U₃)
    (hu12 : G.IsUniform (d ^ 2 / 16) U₁ U₂)
    (hu13 : G.IsUniform (d ^ 2 / 16) U₁ U₃)
    (hu23 : G.IsUniform (d ^ 2 / 16) U₂ U₃)
    (hd01 : d ≤ (G.edgeDensity U₀ U₁ : ℝ))
    (hd02 : d ≤ (G.edgeDensity U₀ U₂ : ℝ))
    (hd03 : d ≤ (G.edgeDensity U₀ U₃ : ℝ))
    (hd12 : d ≤ (G.edgeDensity U₁ U₂ : ℝ))
    (hd13 : d ≤ (G.edgeDensity U₁ U₃ : ℝ))
    (hd23 : d ≤ (G.edgeDensity U₂ U₃ : ℝ)) :
    (d ^ 6 / 128) * (U₀.card : ℝ) * U₁.card * U₂.card * U₃.card ≤
      (((univ ×ˢ univ ×ˢ univ ×ˢ univ : Finset (V × V × V × V)).filter
        (isK4Tuple G)).card : ℝ) := by
  classical
  let ρ : ℝ := d ^ 2 / 16
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have hρd : ρ ≤ d / 16 := by dsimp [ρ]; nlinarith only [hd0, hd1]
  have hρ1 : ρ ≤ 1 := by linarith only [hρd, hd1]
  have hdρ : d / 2 ≤ d - ρ := by linarith only [hρd, hd0]
  have hd3ρ : d / 2 ≤ d - 3 * ρ := by linarith only [hρd, hd0]
  have h13ρ : (1 / 2 : ℝ) ≤ 1 - 3 * ρ := by linarith only [hρd, hd1]
  have hρ_le_dρ : ρ ≤ d - ρ := by linarith only [hρd, hd0]
  have hsqρ : ρ ≤ (d - ρ) ^ 2 := by
    have h1 : (d / 2) ^ 2 ≤ (d - ρ) ^ 2 := by nlinarith only [hd0, hdρ]
    have h2 : ρ ≤ (d / 2) ^ 2 := by dsimp [ρ]; nlinarith only [hd0]
    linarith only [h1, h2]
  let Good0 := U₀.filter (fun v0 =>
    (d - ρ) * U₁.card ≤ ((U₁.filter (G.Adj v0)).card : ℝ) ∧
    (d - ρ) * U₂.card ≤ ((U₂.filter (G.Adj v0)).card : ℝ) ∧
    (d - ρ) * U₃.card ≤ ((U₃.filter (G.Adj v0)).card : ℝ))
  have hGood0_card : (1 / 2 : ℝ) * U₀.card ≤ Good0.card := by
    let B1 := U₀.filter (fun v0 => ((U₁.filter (G.Adj v0)).card : ℝ) < (d - ρ) * U₁.card)
    let B2 := U₀.filter (fun v0 => ((U₂.filter (G.Adj v0)).card : ℝ) < (d - ρ) * U₂.card)
    let B3 := U₀.filter (fun v0 => ((U₃.filter (G.Adj v0)).card : ℝ) < (d - ρ) * U₃.card)
    have hcov : U₀ ⊆ Good0 ∪ B1 ∪ B2 ∪ B3 := by
      intro v0 hv0
      by_cases h_1 : (d - ρ) * U₁.card ≤ ((U₁.filter (G.Adj v0)).card : ℝ)
      · by_cases h_2 : (d - ρ) * U₂.card ≤ ((U₂.filter (G.Adj v0)).card : ℝ)
        · by_cases h_3 : (d - ρ) * U₃.card ≤ ((U₃.filter (G.Adj v0)).card : ℝ)
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_filter.2 ⟨hv0, h_1, h_2, h_3⟩)))
          · exact mem_union_right _ (mem_filter.2 ⟨hv0, lt_of_not_ge h_3⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hv0, lt_of_not_ge h_2⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.2 ⟨hv0, lt_of_not_ge h_1⟩)))
    have hnat : U₀.card ≤ Good0.card + B1.card + B2.card + B3.card := by
      calc U₀.card ≤ (Good0 ∪ B1 ∪ B2 ∪ B3).card := card_le_card hcov
        _ ≤ (Good0 ∪ B1 ∪ B2).card + B3.card := card_union_le _ _
        _ ≤ (Good0 ∪ B1).card + B2.card + B3.card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ Good0.card + B1.card + B2.card + B3.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
    have hreal : (U₀.card : ℝ) ≤ Good0.card + B1.card + B2.card + B3.card := by
      exact_mod_cast hnat
    have hb1 : (B1.card : ℝ) ≤ ρ * U₀.card :=
      few_bad_vertices_sub G Subset.rfl Subset.rfl h1 hρ0
        (mul_le_of_le_one_right (Nat.cast_nonneg _) hρ1) hu01 hd01
    have hb2 : (B2.card : ℝ) ≤ ρ * U₀.card :=
      few_bad_vertices_sub G Subset.rfl Subset.rfl h2 hρ0
        (mul_le_of_le_one_right (Nat.cast_nonneg _) hρ1) hu02 hd02
    have hb3 : (B3.card : ℝ) ≤ ρ * U₀.card :=
      few_bad_vertices_sub G Subset.rfl Subset.rfl h3 hρ0
        (mul_le_of_le_one_right (Nat.cast_nonneg _) hρ1) hu03 hd03
    have hmul0 : (1 / 2 : ℝ) * U₀.card ≤ (1 - 3 * ρ) * U₀.card :=
      mul_le_mul_of_nonneg_right h13ρ (Nat.cast_nonneg _)
    linarith only [hreal, hb1, hb2, hb3, hmul0]
  let A1 (v0 : V) := U₁.filter (G.Adj v0)
  let A2 (v0 : V) := U₂.filter (G.Adj v0)
  let A3 (v0 : V) := U₃.filter (G.Adj v0)
  let Good1 (v0 : V) := (A1 v0).filter (fun v1 =>
    (d - ρ) * (A2 v0).card ≤ (((A2 v0).filter (G.Adj v1)).card : ℝ) ∧
    (d - ρ) * (A3 v0).card ≤ (((A3 v0).filter (G.Adj v1)).card : ℝ))
  have hGood1_card : ∀ v0 ∈ Good0, (d / 2) * U₁.card ≤ ((Good1 v0).card : ℝ) := by
    intro v0 hv0
    obtain ⟨_, hA1, hA2, hA3⟩ := mem_filter.1 hv0
    have hA2ne : (A2 v0).Nonempty := card_pos.1 (by
      have hpos : (0 : ℝ) < (d - ρ) * U₂.card := by
        have h2' : (0 : ℝ) < U₂.card := by exact_mod_cast h2.card_pos
        exact mul_pos (by linarith only [hd0, hdρ]) h2'
      exact_mod_cast hpos.trans_le hA2)
    have hA3ne : (A3 v0).Nonempty := card_pos.1 (by
      have hpos : (0 : ℝ) < (d - ρ) * U₃.card := by
        have h3' : (0 : ℝ) < U₃.card := by exact_mod_cast h3.card_pos
        exact mul_pos (by linarith only [hd0, hdρ]) h3'
      exact_mod_cast hpos.trans_le hA3)
    let C2 := (A1 v0).filter (fun v1 =>
      (((A2 v0).filter (G.Adj v1)).card : ℝ) < (d - ρ) * (A2 v0).card)
    let C3 := (A1 v0).filter (fun v1 =>
      (((A3 v0).filter (G.Adj v1)).card : ℝ) < (d - ρ) * (A3 v0).card)
    have hcov : A1 v0 ⊆ Good1 v0 ∪ C2 ∪ C3 := by
      intro v1 hv1
      by_cases h_2 : (d - ρ) * (A2 v0).card ≤ (((A2 v0).filter (G.Adj v1)).card : ℝ)
      · by_cases h_3 : (d - ρ) * (A3 v0).card ≤ (((A3 v0).filter (G.Adj v1)).card : ℝ)
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hv1, h_2, h_3⟩))
        · exact mem_union_right _ (mem_filter.2 ⟨hv1, lt_of_not_ge h_3⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hv1, lt_of_not_ge h_2⟩))
    have hnat : (A1 v0).card ≤ (Good1 v0).card + C2.card + C3.card := by
      calc (A1 v0).card ≤ (Good1 v0 ∪ C2 ∪ C3).card := card_le_card hcov
        _ ≤ (Good1 v0 ∪ C2).card + C3.card := card_union_le _ _
        _ ≤ (Good1 v0).card + C2.card + C3.card := Nat.add_le_add_right (card_union_le _ _) _
    have hreal : ((A1 v0).card : ℝ) ≤ (Good1 v0).card + C2.card + C3.card := by
      exact_mod_cast hnat
    have hA2sz : (U₂.card : ℝ) * ρ ≤ ((A2 v0).card : ℝ) :=
      calc (U₂.card : ℝ) * ρ = ρ * U₂.card := by ring
        _ ≤ (d - ρ) * U₂.card := mul_le_mul_of_nonneg_right hρ_le_dρ (Nat.cast_nonneg _)
        _ ≤ _ := hA2
    have hA3sz : (U₃.card : ℝ) * ρ ≤ ((A3 v0).card : ℝ) :=
      calc (U₃.card : ℝ) * ρ = ρ * U₃.card := by ring
        _ ≤ (d - ρ) * U₃.card := mul_le_mul_of_nonneg_right hρ_le_dρ (Nat.cast_nonneg _)
        _ ≤ _ := hA3
    have hc2 : (C2.card : ℝ) ≤ ρ * U₁.card :=
      few_bad_vertices_sub G (filter_subset _ _) (filter_subset _ _) hA2ne hρ0 hA2sz hu12 hd12
    have hc3 : (C3.card : ℝ) ≤ ρ * U₁.card :=
      few_bad_vertices_sub G (filter_subset _ _) (filter_subset _ _) hA3ne hρ0 hA3sz hu13 hd13
    have hmul1 : (d / 2) * U₁.card ≤ (d - 3 * ρ) * U₁.card :=
      mul_le_mul_of_nonneg_right hd3ρ (Nat.cast_nonneg _)
    linarith only [hreal, hA1, hc2, hc3, hmul1]
  have hB23_card : ∀ v0 ∈ Good0, ∀ v1 ∈ Good1 v0,
      (d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card ≤
        ((G.interedges ((A2 v0).filter (G.Adj v1)) ((A3 v0).filter (G.Adj v1))).card : ℝ) := by
    intro v0 hv0 v1 hv1
    obtain ⟨_, _, hA2, hA3⟩ := mem_filter.1 hv0
    obtain ⟨_, hB2, hB3⟩ := mem_filter.1 hv1
    let B2 := (A2 v0).filter (G.Adj v1)
    let B3 := (A3 v0).filter (G.Adj v1)
    have hB2_low : (d - ρ) ^ 2 * U₂.card ≤ (B2.card : ℝ) := by
      calc (d - ρ) ^ 2 * U₂.card = (d - ρ) * ((d - ρ) * U₂.card) := by ring
        _ ≤ (d - ρ) * (A2 v0).card := mul_le_mul_of_nonneg_left hA2 (by linarith only [hd0, hdρ])
        _ ≤ (B2.card : ℝ) := hB2
    have hB3_low : (d - ρ) ^ 2 * U₃.card ≤ (B3.card : ℝ) := by
      calc (d - ρ) ^ 2 * U₃.card = (d - ρ) * ((d - ρ) * U₃.card) := by ring
        _ ≤ (d - ρ) * (A3 v0).card := mul_le_mul_of_nonneg_left hA3 (by linarith only [hd0, hdρ])
        _ ≤ (B3.card : ℝ) := hB3
    have hB2_sz : (U₂.card : ℝ) * ρ ≤ (B2.card : ℝ) := by
      calc (U₂.card : ℝ) * ρ = ρ * U₂.card := by ring
        _ ≤ (d - ρ) ^ 2 * U₂.card := mul_le_mul_of_nonneg_right hsqρ (Nat.cast_nonneg _)
        _ ≤ (B2.card : ℝ) := hB2_low
    have hB3_sz : (U₃.card : ℝ) * ρ ≤ (B3.card : ℝ) := by
      calc (U₃.card : ℝ) * ρ = ρ * U₃.card := by ring
        _ ≤ (d - ρ) ^ 2 * U₃.card := mul_le_mul_of_nonneg_right hsqρ (Nat.cast_nonneg _)
        _ ≤ (B3.card : ℝ) := hB3_low
    have hB2ne : B2.Nonempty := card_pos.1 (by
      have hpos : (0 : ℝ) < (U₂.card : ℝ) * ρ := by
        have : (0 : ℝ) < U₂.card := by exact_mod_cast h2.card_pos
        positivity
      exact_mod_cast hpos.trans_le hB2_sz)
    have hB3ne : B3.Nonempty := card_pos.1 (by
      have hpos : (0 : ℝ) < (U₃.card : ℝ) * ρ := by
        have : (0 : ℝ) < U₃.card := by exact_mod_cast h3.card_pos
        positivity
      exact_mod_cast hpos.trans_le hB3_sz)
    have hu := hu23 ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _)) hB2_sz hB3_sz
    have hdens : d / 2 ≤ (G.edgeDensity B2 B3 : ℝ) := by
      have hu' : |(G.edgeDensity B2 B3 : ℝ) - (G.edgeDensity U₂ U₃ : ℝ)| < ρ := hu
      linarith only [(abs_lt.1 hu').1, hd23, hdρ]
    have hsq_half : (d / 2) ^ 2 ≤ (d - ρ) ^ 2 := by nlinarith only [hd0, hdρ]
    have hB2_d : (d / 2) ^ 2 * U₂.card ≤ (B2.card : ℝ) :=
      calc (d / 2) ^ 2 * U₂.card ≤ (d - ρ) ^ 2 * U₂.card :=
            mul_le_mul_of_nonneg_right hsq_half (Nat.cast_nonneg _)
        _ ≤ (B2.card : ℝ) := hB2_low
    have hB3_d : (d / 2) ^ 2 * U₃.card ≤ (B3.card : ℝ) :=
      calc (d / 2) ^ 2 * U₃.card ≤ (d - ρ) ^ 2 * U₃.card :=
            mul_le_mul_of_nonneg_right hsq_half (Nat.cast_nonneg _)
        _ ≤ (B3.card : ℝ) := hB3_low
    rw [interedge_density G hB2ne hB3ne]
    have hmul : ((d / 2) ^ 2 * (U₂.card : ℝ)) * ((d / 2) ^ 2 * (U₃.card : ℝ)) ≤
        (B2.card : ℝ) * B3.card :=
      mul_le_mul hB2_d hB3_d (by positivity) (by positivity)
    have hstep : (d / 2) * (((d / 2) ^ 2 * (U₂.card : ℝ)) * ((d / 2) ^ 2 * (U₃.card : ℝ))) ≤
        (G.edgeDensity B2 B3 : ℝ) * ((B2.card : ℝ) * B3.card) :=
      mul_le_mul hdens hmul (by positivity) (by linarith only [hd0, hdens])
    calc (d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card
        = (d / 2) * (((d / 2) ^ 2 * (U₂.card : ℝ)) * ((d / 2) ^ 2 * (U₃.card : ℝ))) := by ring
      _ ≤ _ := hstep
  let S : Finset (V × V × V × V) := Good0.biUnion (fun v0 =>
    (Good1 v0).biUnion (fun v1 =>
      (G.interedges ((A2 v0).filter (G.Adj v1)) ((A3 v0).filter (G.Adj v1))).image
        (fun p => (v0, v1, p.1, p.2))))
  have hS_sub : S ⊆ (univ ×ˢ univ ×ˢ univ ×ˢ univ : Finset (V × V × V × V)).filter
      (isK4Tuple G) := by
    intro t ht
    obtain ⟨v0, _, ht1⟩ := mem_biUnion.1 ht
    obtain ⟨v1, hv1, ht2⟩ := mem_biUnion.1 ht1
    obtain ⟨⟨v2, v3⟩, hp, rfl⟩ := mem_image.1 ht2
    have hv1' := mem_filter.1 (mem_filter.1 hv1).1
    obtain ⟨hv2, hv3, h23⟩ := (G.mem_interedges_iff).1 hp
    have hv2' := mem_filter.1 hv2
    have hv2'' := mem_filter.1 hv2'.1
    have hv3' := mem_filter.1 hv3
    have hv3'' := mem_filter.1 hv3'.1
    refine mem_filter.2 ⟨by simp, ?_⟩
    exact ⟨hv1'.2, hv2''.2, hv3''.2, hv2'.2, hv3'.2, h23⟩
  have hS_card : S.card = ∑ v0 ∈ Good0, ∑ v1 ∈ Good1 v0,
      (G.interedges ((A2 v0).filter (G.Adj v1)) ((A3 v0).filter (G.Adj v1))).card := by
    rw [card_biUnion]
    · apply sum_congr rfl
      intro v0 _
      rw [card_biUnion]
      · apply sum_congr rfl
        intro v1 _
        apply card_image_of_injective
        intro p q hpq
        exact Prod.ext (congrArg (fun x => x.2.2.1) hpq) (congrArg (fun x => x.2.2.2) hpq)
      · intro a _ b _ hab
        refine Finset.disjoint_left.2 ?_
        intro t ha hb
        obtain ⟨_, _, rfl⟩ := mem_image.1 ha
        obtain ⟨_, _, hEq⟩ := mem_image.1 hb
        exact hab (congrArg (fun x => x.2.1) hEq).symm
    · intro a _ b _ hab
      refine Finset.disjoint_left.2 ?_
      intro t ha hb
      obtain ⟨_, _, ha'⟩ := mem_biUnion.1 ha
      obtain ⟨_, _, rfl⟩ := mem_image.1 ha'
      obtain ⟨_, _, hb'⟩ := mem_biUnion.1 hb
      obtain ⟨_, _, hEq⟩ := mem_image.1 hb'
      exact hab (congrArg Prod.fst hEq).symm
  have hle : (S.card : ℝ) ≤
      (((univ ×ˢ univ ×ˢ univ ×ˢ univ : Finset (V × V × V × V)).filter
        (isK4Tuple G)).card : ℝ) := by
    exact_mod_cast card_le_card hS_sub
  have hS_low : (d ^ 6 / 128) * (U₀.card : ℝ) * U₁.card * U₂.card * U₃.card ≤ (S.card : ℝ) := by
    rw [hS_card, Nat.cast_sum]
    have hinner : ∀ v0 ∈ Good0,
        ((d / 2) * U₁.card) * ((d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card) ≤
          ∑ v1 ∈ Good1 v0,
            ((G.interedges ((A2 v0).filter (G.Adj v1)) ((A3 v0).filter (G.Adj v1))).card : ℝ) := by
      intro v0 hv0
      calc
        ((d / 2) * U₁.card) * ((d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card)
            ≤ ((Good1 v0).card : ℝ) * ((d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card) :=
              mul_le_mul_of_nonneg_right (hGood1_card v0 hv0) (by positivity)
        _ = ∑ _v1 ∈ Good1 v0, (d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card := by simp
        _ ≤ ∑ v1 ∈ Good1 v0,
              ((G.interedges ((A2 v0).filter (G.Adj v1)) ((A3 v0).filter (G.Adj v1))).card : ℝ) :=
              sum_le_sum (fun v1 hv1 => hB23_card v0 hv0 v1 hv1)
    have houter : ((1 / 2 : ℝ) * U₀.card) *
        (((d / 2) * U₁.card) * ((d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card)) ≤
        ∑ v0 ∈ Good0, ((∑ v1 ∈ Good1 v0,
          (G.interedges ((A2 v0).filter (G.Adj v1)) ((A3 v0).filter (G.Adj v1))).card : ℕ) : ℝ) := by
      calc
        ((1 / 2 : ℝ) * U₀.card) *
            (((d / 2) * U₁.card) * ((d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card))
            ≤ (Good0.card : ℝ) *
                (((d / 2) * U₁.card) * ((d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card)) :=
              mul_le_mul_of_nonneg_right hGood0_card (by positivity)
        _ = ∑ _v0 ∈ Good0,
              ((d / 2) * U₁.card) * ((d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card) := by simp
        _ ≤ ∑ v0 ∈ Good0, ∑ v1 ∈ Good1 v0,
              ((G.interedges ((A2 v0).filter (G.Adj v1)) ((A3 v0).filter (G.Adj v1))).card : ℝ) :=
              sum_le_sum hinner
        _ = _ := by
          apply sum_congr rfl
          intro v0 _
          rw [Nat.cast_sum]
    calc (d ^ 6 / 128) * (U₀.card : ℝ) * U₁.card * U₂.card * U₃.card
        = ((1 / 2 : ℝ) * U₀.card) *
            (((d / 2) * U₁.card) * ((d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card)) := by ring
      _ ≤ _ := houter
  exact hS_low.trans hle

private theorem k4_removal (γ : ℝ) (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N ≤ Fintype.card V →
        ∀ (F : Finset (Finset V)),
          (∀ T ∈ F, G.IsNClique 4 T) →
          (∀ T₁ ∈ F, ∀ T₂ ∈ F, T₁ ≠ T₂ → Disjoint T₁.offDiag T₂.offDiag) →
          γ * (Fintype.card V : ℝ) ^ 2 ≤ F.card →
          η * (Fintype.card V : ℝ) ^ 4 ≤
            (((univ ×ˢ univ ×ˢ univ ×ˢ univ : Finset (V × V × V × V)).filter
              (isK4Tuple G)).card : ℝ) := by
  let d : ℝ := min (γ / 10) 1
  have hd0 : 0 < d := lt_min (by positivity) zero_lt_one
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdγ : d ≤ γ / 10 := min_le_left _ _
  let ρ : ℝ := d ^ 2 / 16
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have hρd : ρ ≤ d / 16 := by dsimp [ρ]; nlinarith
  let l : ℕ := ⌈4 / d⌉₊
  have hl : 4 / d ≤ (l : ℝ) := Nat.le_ceil _
  let M : ℕ := SzemerediRegularity.bound ρ l
  let η : ℝ := d ^ 6 / (2048 * ((M : ℝ) + 1) ^ 4)
  refine ⟨η, by dsimp [η]; positivity, max l (max 1 (2 * M)), ?_⟩
  intro V _ _ G _ hN F hFcl hFdisj hFcard
  classical
  let n : ℕ := Fintype.card V
  have hln : l ≤ n := (le_max_left _ _).trans hN
  have h1n : 1 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have h2Mn : 2 * M ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hneV : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have huniv_ne : (univ : Finset V).Nonempty := univ_nonempty
  obtain ⟨P, hequi, hPl, hPM, hunif⟩ := szemeredi_regularity G hρ0 hln
  let k : ℕ := P.parts.card
  have hlarge : 4 / d ≤ (k : ℝ) := hl.trans (by exact_mod_cast hPl)
  have hk0 : 0 < k := by
    have hpos : (0 : ℝ) < k := (div_pos (by norm_num : (0 : ℝ) < 4) hd0).trans_le hlarge
    exact_mod_cast hpos
  have hkM : k ≤ M := hPM
  let I := (P.nonUniforms G ρ).biUnion (fun (A, B) => A ×ˢ B)
  let J := P.parts.biUnion offDiag
  let L := (P.sparsePairs G d).biUnion (fun (A, B) => G.interedges A B)
  let Bad := I ∪ J ∪ L
  have hI : (I.card : ℝ) ≤ 4 * ρ * (n : ℝ) ^ 2 := by
    simpa [I, n] using (hequi.sum_nonUniforms_lt huniv_ne hρ0 hunif).le
  have hJ : (J.card : ℝ) ≤ d / 2 * (n : ℝ) ^ 2 := by
    simpa [J, n] using hequi.card_biUnion_offDiag_le hd0 hlarge
  have hL : (L.card : ℝ) ≤ 4 * d * (n : ℝ) ^ 2 := by
    simpa [L, n] using hequi.card_interedges_sparsePairs_le (G := G) hd0.le
  have hBad_card : (Bad.card : ℝ) < (F.card : ℝ) := by
    have hnat : Bad.card ≤ I.card + J.card + L.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have hreal : (Bad.card : ℝ) ≤ I.card + J.card + L.card := by exact_mod_cast hnat
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity
    have hcoeff : 4 * ρ + d / 2 + 4 * d < γ := by linarith
    have hlt : (4 * ρ + d / 2 + 4 * d) * (n : ℝ) ^ 2 < γ * (n : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right hcoeff hn_pos
    have hF' : γ * (n : ℝ) ^ 2 ≤ F.card := hFcard
    linarith
  have hexT : ∃ T ∈ F, Disjoint T.offDiag Bad := by
    by_contra hno
    push Not at hno
    have hex_bad : ∀ T ∈ F, ∃ e, e ∈ T.offDiag ∧ e ∈ Bad := fun T hT =>
      Finset.not_disjoint_iff.1 (hno T hT)
    let vdef : V := Classical.arbitrary V
    let pick : Finset V → V × V := fun T =>
      if h : ∃ e, e ∈ T.offDiag ∧ e ∈ Bad then Classical.choose h else (vdef, vdef)
    have hF_le_Bad : F.card ≤ Bad.card := by
      apply Finset.card_le_card_of_injOn pick
      · intro T hT
        have h := hex_bad T hT
        simp only [pick, dif_pos h]
        exact (Classical.choose_spec h).2
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 := hex_bad T₁ hT₁
        have h2 := hex_bad T₂ hT₂
        have hm1 : pick T₁ ∈ T₁.offDiag := by
          simp only [pick, dif_pos h1]
          exact (Classical.choose_spec h1).1
        have hm2 : pick T₂ ∈ T₂.offDiag := by
          simp only [pick, dif_pos h2]
          exact (Classical.choose_spec h2).1
        by_contra hne
        exact Finset.disjoint_left.1 (hFdisj T₁ hT₁ T₂ hT₂ hne) hm1 (heq ▸ hm2)
    have : (F.card : ℝ) ≤ (Bad.card : ℝ) := by exact_mod_cast hF_le_Bad
    linarith
  obtain ⟨T, hTF, hTdisj⟩ := hexT
  have hTcl : G.IsNClique 4 T := hFcl T hTF
  have hT4 : T.card = 4 := hTcl.card_eq
  obtain ⟨v₀, hv₀⟩ := card_pos.1 (by omega : 0 < T.card)
  let T1 := T.erase v₀
  have hT1 : T1.card = 3 := by rw [card_erase_of_mem hv₀, hT4]
  obtain ⟨v₁, hv₁'⟩ := card_pos.1 (by omega : 0 < T1.card)
  have hv₁ : v₁ ∈ T := mem_of_mem_erase hv₁'
  have h01 : v₀ ≠ v₁ := (ne_of_mem_erase hv₁').symm
  let T2 := T1.erase v₁
  have hT2 : T2.card = 2 := by rw [card_erase_of_mem hv₁', hT1]
  obtain ⟨v₂, hv₂''⟩ := card_pos.1 (by omega : 0 < T2.card)
  have hv₂' : v₂ ∈ T1 := mem_of_mem_erase hv₂''
  have hv₂ : v₂ ∈ T := mem_of_mem_erase hv₂'
  have h12 : v₁ ≠ v₂ := (ne_of_mem_erase hv₂'').symm
  have h02 : v₀ ≠ v₂ := (ne_of_mem_erase hv₂').symm
  let T3 := T2.erase v₂
  have hT3 : T3.card = 1 := by rw [card_erase_of_mem hv₂'', hT2]
  obtain ⟨v₃, hv₃'''⟩ := card_pos.1 (by omega : 0 < T3.card)
  have hv₃'' : v₃ ∈ T2 := mem_of_mem_erase hv₃'''
  have hv₃' : v₃ ∈ T1 := mem_of_mem_erase hv₃''
  have hv₃ : v₃ ∈ T := mem_of_mem_erase hv₃'
  have h23 : v₂ ≠ v₃ := (ne_of_mem_erase hv₃''').symm
  have h13 : v₁ ≠ v₃ := (ne_of_mem_erase hv₃'').symm
  have h03 : v₀ ≠ v₃ := (ne_of_mem_erase hv₃').symm
  have find_part : ∀ v : V, ∃ U ∈ P.parts, v ∈ U := by
    intro v
    have hv : v ∈ P.parts.biUnion id := by rw [P.biUnion_parts]; simp
    exact mem_biUnion.1 hv
  obtain ⟨U₀, hU₀, hv₀U⟩ := find_part v₀
  obtain ⟨U₁, hU₁, hv₁U⟩ := find_part v₁
  obtain ⟨U₂, hU₂, hv₂U⟩ := find_part v₂
  obtain ⟨U₃, hU₃, hv₃U⟩ := find_part v₃
  have good_pair : ∀ {x y : V} {Ux Uy : Finset V},
      x ∈ T → y ∈ T → x ≠ y → Ux ∈ P.parts → Uy ∈ P.parts → x ∈ Ux → y ∈ Uy →
      G.IsUniform ρ Ux Uy ∧ d ≤ (G.edgeDensity Ux Uy : ℝ) := by
    intro x y Ux Uy hxT hyT hxy hUx hUy hxU hyU
    have hadj : G.Adj x y := hTcl.1 hxT hyT hxy
    have hnotBad : (x, y) ∉ Bad :=
      Finset.disjoint_left.1 hTdisj (mem_offDiag.2 ⟨hxT, hyT, hxy⟩)
    have hnotI : (x, y) ∉ I := fun h => hnotBad (mem_union_left _ (mem_union_left _ h))
    have hnotJ : (x, y) ∉ J := fun h => hnotBad (mem_union_left _ (mem_union_right _ h))
    have hnotL : (x, y) ∉ L := fun h => hnotBad (mem_union_right _ h)
    have hUne : Ux ≠ Uy := by
      intro heq
      subst heq
      exact hnotJ (mem_biUnion.2 ⟨Ux, hUx, mem_offDiag.2 ⟨hxU, hyU, hxy⟩⟩)
    have hunif_xy : G.IsUniform ρ Ux Uy := by
      by_contra hnu
      exact hnotI (mem_biUnion.2 ⟨(Ux, Uy),
        (P.mk_mem_nonUniforms G).2 ⟨hUx, hUy, hUne, hnu⟩,
        mem_product.2 ⟨hxU, hyU⟩⟩)
    have hdens_xy : d ≤ (G.edgeDensity Ux Uy : ℝ) := by
      by_contra hlt
      exact hnotL (mem_biUnion.2 ⟨(Ux, Uy),
        (P.mk_mem_sparsePairs G Ux Uy d).2 ⟨hUx, hUy, hUne, lt_of_not_ge hlt⟩,
        (G.mem_interedges_iff).2 ⟨hxU, hyU, hadj⟩⟩)
    exact ⟨hunif_xy, hdens_xy⟩
  obtain ⟨hu01, hd01⟩ := good_pair hv₀ hv₁ h01 hU₀ hU₁ hv₀U hv₁U
  obtain ⟨hu02, hd02⟩ := good_pair hv₀ hv₂ h02 hU₀ hU₂ hv₀U hv₂U
  obtain ⟨hu03, hd03⟩ := good_pair hv₀ hv₃ h03 hU₀ hU₃ hv₀U hv₃U
  obtain ⟨hu12, hd12⟩ := good_pair hv₁ hv₂ h12 hU₁ hU₂ hv₁U hv₂U
  obtain ⟨hu13, hd13⟩ := good_pair hv₁ hv₃ h13 hU₁ hU₃ hv₁U hv₃U
  obtain ⟨hu23, hd23⟩ := good_pair hv₂ hv₃ h23 hU₂ hU₃ hv₂U hv₃U
  have hpart_lb : ∀ U ∈ P.parts, (n : ℝ) / (2 * ((M : ℝ) + 1)) ≤ (U.card : ℝ) := by
    intro U hU
    have hdiv : n ≤ 2 * k * (n / k) := by
      have hrem := Nat.mod_lt n hk0
      have hf := Nat.mod_add_div n k
      have hkn : k ≤ n := by omega
      have hnk : k ≤ k * (n / k) := by
        simpa using Nat.mul_le_mul_left k ((Nat.one_le_div_iff hk0).2 hkn)
      rw [Nat.mul_assoc, two_mul]
      omega
    have ha : n / k ≤ U.card := by
      simpa [n, k] using hequi.average_le_card_part hU
    have hle1 : n ≤ 2 * k * U.card := hdiv.trans (Nat.mul_le_mul_left _ ha)
    have hle2 : (n : ℝ) ≤ 2 * ((M : ℝ) + 1) * (U.card : ℝ) := by
      have h1' : (n : ℝ) ≤ 2 * (k : ℝ) * (U.card : ℝ) := by exact_mod_cast hle1
      have hkM' : (k : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (hkM.trans (Nat.le_succ M))
      nlinarith [Nat.cast_nonneg (α := ℝ) U.card]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((M : ℝ) + 1))).2 (by linarith)
  have hcnt := k4_counting G
    (P.nonempty_of_mem_parts hU₀) (P.nonempty_of_mem_parts hU₁)
    (P.nonempty_of_mem_parts hU₂) (P.nonempty_of_mem_parts hU₃)
    hd0 hd1 hu01 hu02 hu03 hu12 hu13 hu23 hd01 hd02 hd03 hd12 hd13 hd23
  have hb0 := hpart_lb U₀ hU₀
  have hb1 := hpart_lb U₁ hU₁
  have hb2 := hpart_lb U₂ hU₂
  have hb3 := hpart_lb U₃ hU₃
  have hden_pos : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
  have hprod : ((n : ℝ) / (2 * ((M : ℝ) + 1))) ^ 4 ≤
      (U₀.card : ℝ) * U₁.card * U₂.card * U₃.card := by
    have h01' : ((n : ℝ) / (2 * ((M : ℝ) + 1))) * ((n : ℝ) / (2 * ((M : ℝ) + 1))) ≤
        (U₀.card : ℝ) * U₁.card := mul_le_mul hb0 hb1 (by positivity) (by positivity)
    have h23' : ((n : ℝ) / (2 * ((M : ℝ) + 1))) * ((n : ℝ) / (2 * ((M : ℝ) + 1))) ≤
        (U₂.card : ℝ) * U₃.card := mul_le_mul hb2 hb3 (by positivity) (by positivity)
    have h0123 := mul_le_mul h01' h23' (by positivity) (by positivity)
    linarith [show ((n : ℝ) / (2 * ((M : ℝ) + 1))) ^ 4 =
      (((n : ℝ) / (2 * ((M : ℝ) + 1))) * ((n : ℝ) / (2 * ((M : ℝ) + 1)))) *
      (((n : ℝ) / (2 * ((M : ℝ) + 1))) * ((n : ℝ) / (2 * ((M : ℝ) + 1)))) by ring,
      show ((U₀.card : ℝ) * U₁.card) * ((U₂.card : ℝ) * U₃.card) =
        (U₀.card : ℝ) * U₁.card * U₂.card * U₃.card by ring]
  have hmul : η * (n : ℝ) ^ 4 ≤
      (d ^ 6 / 128) * (U₀.card : ℝ) * U₁.card * U₂.card * U₃.card := by
    have hstep : (d ^ 6 / 128) * ((n : ℝ) / (2 * ((M : ℝ) + 1))) ^ 4 ≤
        (d ^ 6 / 128) * ((U₀.card : ℝ) * U₁.card * U₂.card * U₃.card) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    have heq : η * (n : ℝ) ^ 4 = (d ^ 6 / 128) * ((n : ℝ) / (2 * ((M : ℝ) + 1))) ^ 4 := by
      dsimp only [η]
      field_simp
      ring
    linarith [heq, hstep]
  exact hmul.trans hcnt

end OMA.R3H2R6H2R2H1Local

open EuclideanGeometry Finset SimpleGraph
open scoped Classical
open OMA.R3H2R6H2R2H1Local

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2.H1 := by
  classical
  intro s hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  obtain ⟨η, hη, N₀, hk4⟩ := k4_removal (1 / (s : ℝ)) (by positivity)
  let k : ℕ := max 1 ⌈64 / η⌉₊
  let N : ℕ := max N₀ (max 1 (⌈32 / η⌉₊ + 1))
  refine ⟨k, N, by omega, ?_⟩
  intro T hNT _hcap R hdense
  have hN0 : N₀ ≤ T.card := (le_max_left _ _).trans hNT
  have h1T : 1 ≤ T.card := (le_max_left _ _).trans ((le_max_right _ _).trans hNT)
  have h32T : ⌈32 / η⌉₊ + 1 ≤ T.card := (le_max_right _ _).trans ((le_max_right _ _).trans hNT)
  have hRfin : R.Finite := by
    apply ((T ×ˢ T).image (fun xy => line[ℝ, xy.1, xy.2])).finite_toSet.subset
    intro L hL
    obtain ⟨a, ha, b, hb, _, rfl⟩ := hL.1
    exact Finset.mem_coe.2 (mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩)
  let A : Finset (AffineSubspace ℝ ℝ²) := hRfin.toFinset
  have hA_coe : (↑A : Set (AffineSubspace ℝ ℝ²)) = R := hRfin.coe_toFinset
  have hA_mem : ∀ {L}, L ∈ A ↔ L ∈ R := fun {L} => by rw [← Finset.mem_coe, hA_coe]
  have hA_card_eq : A.card = R.ncard := (Set.ncard_eq_toFinset_card R hRfin).symm
  have hAcard : (1 / (s : ℝ)) * (T.card : ℝ) ^ 2 ≤ (A.card : ℝ) := by
    have hnat : T.card ^ 2 ≤ s * A.card := hA_card_eq.symm ▸ hdense
    have hreal : (T.card : ℝ) ^ 2 ≤ (s : ℝ) * (A.card : ℝ) := by exact_mod_cast hnat
    rw [one_div, inv_mul_le_iff₀ hs_pos]
    exact hreal
  have hcard4 : ∀ L ∈ A, (T.filter (fun z => z ∈ L)).card = 4 := by
    intro L hL
    have eq : (↑(T.filter (fun x => x ∈ L)) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
      ext x
      simp [and_comm]
    rw [← Set.ncard_coe_finset, eq]
    exact (hA_mem.1 hL).2
  have hline_eq : ∀ {x y : ℝ²} {L : AffineSubspace ℝ ℝ²},
      x ≠ y → L ∈ A → x ∈ L → y ∈ L → line[ℝ, x, y] = L := by
    intro x y L hxy hL hxL hyL
    obtain ⟨a, _, b, _, _, rfl⟩ := (hA_mem.1 hL).1
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hxy
  have huniq : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ L ∈ A, ∀ M ∈ A,
      x ∈ L → y ∈ L → x ∈ M → y ∈ M → L = M := by
    intro x _ y _ hxy L hL M hM hxL hyL hxM hyM
    exact (hline_eq hxy hL hxL hyL).symm.trans (hline_eq hxy hM hxM hyM)
  let Gr : SimpleGraph ↥T :=
    { Adj := fun x y => x ≠ y ∧ ∃ L ∈ A, x.1 ∈ L ∧ y.1 ∈ L
      symm := ⟨fun _ _ ⟨hne, L, hL, hx, hy⟩ => ⟨hne.symm, L, hL, hy, hx⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  let block (L : AffineSubspace ℝ ℝ²) : Finset ↥T := univ.filter (fun x : ↥T => x.1 ∈ L)
  have hblock_card : ∀ L ∈ A, (block L).card = 4 := by
    intro L hL
    have himg : (block L).image Subtype.val = T.filter (fun z => z ∈ L) := by
      ext z
      simp [block, and_comm]
    rw [← card_image_of_injective (block L) Subtype.val_injective, himg]
    exact hcard4 L hL
  have hblock_disj : ∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ →
      Disjoint (block L₁).offDiag (block L₂).offDiag := by
    intro L₁ hL₁ L₂ hL₂ hne
    refine Finset.disjoint_left.2 ?_
    rintro ⟨x, y⟩ h1 h2
    obtain ⟨hx1, hy1, hxy⟩ := mem_offDiag.1 h1
    obtain ⟨hx2, hy2, _⟩ := mem_offDiag.1 h2
    have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    exact hne (huniq x.1 x.2 y.1 y.2 hxy' L₁ hL₁ L₂ hL₂
      (mem_filter.1 hx1).2 (mem_filter.1 hy1).2
      (mem_filter.1 hx2).2 (mem_filter.1 hy2).2)
  have hblock_inj : Set.InjOn block (A : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ heq
    by_contra hne
    have hcard := hblock_card L₁ hL₁
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (block L₁).card)
    have hcard' : ((block L₁).erase x).card = 3 := by rw [card_erase_of_mem hx, hcard]
    obtain ⟨y, hy'⟩ := card_pos.1 (by omega : 0 < ((block L₁).erase x).card)
    have hxy : x ≠ y := (ne_of_mem_erase hy').symm
    have hmem : (x, y) ∈ (block L₁).offDiag := mem_offDiag.2 ⟨hx, mem_of_mem_erase hy', hxy⟩
    exact Finset.disjoint_left.1 (hblock_disj L₁ hL₁ L₂ hL₂ hne) hmem (heq ▸ hmem)
  let Fcl : Finset (Finset ↥T) := A.image block
  have hFcl : ∀ C ∈ Fcl, Gr.IsNClique 4 C := by
    intro C hC
    obtain ⟨L, hL, rfl⟩ := mem_image.1 hC
    refine ⟨?_, hblock_card L hL⟩
    intro x hx y hy hxy
    exact ⟨hxy, L, hL, (mem_filter.1 hx).2, (mem_filter.1 hy).2⟩
  have hFdisj : ∀ C₁ ∈ Fcl, ∀ C₂ ∈ Fcl, C₁ ≠ C₂ → Disjoint C₁.offDiag C₂.offDiag := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨L₁, hL₁, rfl⟩ := mem_image.1 hC₁
    obtain ⟨L₂, hL₂, rfl⟩ := mem_image.1 hC₂
    exact hblock_disj L₁ hL₁ L₂ hL₂ (fun h => hne (h ▸ rfl))
  have hFcard : (1 / (s : ℝ)) * (Fintype.card ↥T : ℝ) ^ 2 ≤ Fcl.card := by
    rw [Fintype.card_coe, card_image_of_injOn hblock_inj]
    exact hAcard
  have hk4_all := hk4 ↥T Gr (by rwa [Fintype.card_coe]) Fcl hFcl hFdisj hFcard
  rw [Fintype.card_coe] at hk4_all
  let K4 := (univ ×ˢ univ ×ˢ univ ×ˢ univ : Finset (↥T × ↥T × ↥T × ↥T)).filter (isK4Tuple Gr)
  let Col3 := (univ ×ˢ univ ×ˢ univ : Finset (↥T × ↥T × ↥T)).filter
    (fun t => t.1 ≠ t.2.1 ∧ ∃ L ∈ A, t.1.1 ∈ L ∧ t.2.1.1 ∈ L ∧ t.2.2.1 ∈ L)
  have hCol3_card : Col3.card ≤ 4 * T.card ^ 2 := by
    let fib (p : ↥T × ↥T) : Finset ↥T :=
      univ.filter (fun z : ↥T => p.1 ≠ p.2 ∧ ∃ L ∈ A, p.1.1 ∈ L ∧ p.2.1 ∈ L ∧ z.1 ∈ L)
    have hfib_le : ∀ p : ↥T × ↥T, (fib p).card ≤ 4 := by
      intro p
      by_cases hex : ∃ z, z ∈ fib p
      · obtain ⟨z₀, hz₀⟩ := hex
        obtain ⟨hne, L, hL, hp1, hp2, _⟩ := (mem_filter.1 hz₀).2
        have hsub : fib p ⊆ block L := by
          intro z hz
          obtain ⟨_, M, hM, hm1, hm2, hmz⟩ := (mem_filter.1 hz).2
          have hML : M = L := huniq p.1.1 p.1.2 p.2.1 p.2.2
            (fun h => hne (Subtype.ext h)) M hM L hL hm1 hm2 hp1 hp2
          exact mem_filter.2 ⟨mem_univ _, hML ▸ hmz⟩
        exact (card_le_card hsub).trans (hblock_card L hL).le
      · push Not at hex
        have : fib p = ∅ := Finset.eq_empty_iff_forall_notMem.2 hex
        simp [this]
    have hsub : Col3 ⊆ (univ ×ˢ univ : Finset (↥T × ↥T)).biUnion
        (fun p => (fib p).image (fun z => (p.1, p.2, z))) := by
      intro t ht
      obtain ⟨hne, L, hL, h1, h2, h3⟩ := (mem_filter.1 ht).2
      exact mem_biUnion.2 ⟨(t.1, t.2.1), by simp,
        mem_image.2 ⟨t.2.2, mem_filter.2 ⟨mem_univ _, hne, L, hL, h1, h2, h3⟩, rfl⟩⟩
    calc Col3.card
        ≤ ((univ ×ˢ univ : Finset (↥T × ↥T)).biUnion
            (fun p => (fib p).image (fun z => (p.1, p.2, z)))).card := card_le_card hsub
      _ ≤ ∑ p ∈ (univ ×ˢ univ : Finset (↥T × ↥T)),
            ((fib p).image (fun z => (p.1, p.2, z))).card := card_biUnion_le
      _ ≤ ∑ p ∈ (univ ×ˢ univ : Finset (↥T × ↥T)), (fib p).card :=
            sum_le_sum (fun _ _ => card_image_le)
      _ ≤ ∑ _p ∈ (univ ×ˢ univ : Finset (↥T × ↥T)), 4 := sum_le_sum (fun p _ => hfib_le p)
      _ = 4 * T.card ^ 2 := by simp [sq]; ring
  let Bad1 := K4.filter (fun t => ∃ L ∈ A, t.1.1 ∈ L ∧ t.2.1.1 ∈ L ∧ t.2.2.1.1 ∈ L)
  let Bad2 := K4.filter (fun t => ∃ L ∈ A, t.1.1 ∈ L ∧ t.2.1.1 ∈ L ∧ t.2.2.2.1 ∈ L)
  let Bad3 := K4.filter (fun t => ∃ L ∈ A, t.1.1 ∈ L ∧ t.2.2.1.1 ∈ L ∧ t.2.2.2.1 ∈ L)
  let Bad4 := K4.filter (fun t => ∃ L ∈ A, t.2.1.1 ∈ L ∧ t.2.2.1.1 ∈ L ∧ t.2.2.2.1 ∈ L)
  have hBad1 : Bad1.card ≤ 4 * T.card ^ 3 := by
    have hle : Bad1.card ≤ (Col3 ×ˢ (univ : Finset ↥T)).card := by
      apply Finset.card_le_card_of_injOn (fun t => ((t.1, t.2.1, t.2.2.1), t.2.2.2))
      · intro t ht
        obtain ⟨htK, L, hL, h1, h2, h3⟩ := mem_filter.1 ht
        have h12 : t.1 ≠ t.2.1 := (mem_filter.1 htK).2.1.1
        exact mem_product.2 ⟨mem_filter.2 ⟨by simp, h12, L, hL, h1, h2, h3⟩, mem_univ _⟩
      · intro a _ b _ h
        have h1 := congrArg (fun x => x.1.1) h
        have h2 := congrArg (fun x => x.1.2.1) h
        have h3 := congrArg (fun x => x.1.2.2) h
        have h4 := congrArg (fun x => x.2) h
        exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    calc Bad1.card ≤ Col3.card * T.card := by simpa [card_product] using hle
      _ ≤ (4 * T.card ^ 2) * T.card := Nat.mul_le_mul_right _ hCol3_card
      _ = 4 * T.card ^ 3 := by ring
  have hBad2 : Bad2.card ≤ 4 * T.card ^ 3 := by
    have hle : Bad2.card ≤ (Col3 ×ˢ (univ : Finset ↥T)).card := by
      apply Finset.card_le_card_of_injOn (fun t => ((t.1, t.2.1, t.2.2.2), t.2.2.1))
      · intro t ht
        obtain ⟨htK, L, hL, h1, h2, h4⟩ := mem_filter.1 ht
        have h12 : t.1 ≠ t.2.1 := (mem_filter.1 htK).2.1.1
        exact mem_product.2 ⟨mem_filter.2 ⟨by simp, h12, L, hL, h1, h2, h4⟩, mem_univ _⟩
      · intro a _ b _ h
        have h1 := congrArg (fun x => x.1.1) h
        have h2 := congrArg (fun x => x.1.2.1) h
        have h4 := congrArg (fun x => x.1.2.2) h
        have h3 := congrArg (fun x => x.2) h
        exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    calc Bad2.card ≤ Col3.card * T.card := by simpa [card_product] using hle
      _ ≤ (4 * T.card ^ 2) * T.card := Nat.mul_le_mul_right _ hCol3_card
      _ = 4 * T.card ^ 3 := by ring
  have hBad3 : Bad3.card ≤ 4 * T.card ^ 3 := by
    have hle : Bad3.card ≤ (Col3 ×ˢ (univ : Finset ↥T)).card := by
      apply Finset.card_le_card_of_injOn (fun t => ((t.1, t.2.2.1, t.2.2.2), t.2.1))
      · intro t ht
        obtain ⟨htK, L, hL, h1, h3, h4⟩ := mem_filter.1 ht
        have h13 : t.1 ≠ t.2.2.1 := (mem_filter.1 htK).2.2.1.1
        exact mem_product.2 ⟨mem_filter.2 ⟨by simp, h13, L, hL, h1, h3, h4⟩, mem_univ _⟩
      · intro a _ b _ h
        have h1 := congrArg (fun x => x.1.1) h
        have h3 := congrArg (fun x => x.1.2.1) h
        have h4 := congrArg (fun x => x.1.2.2) h
        have h2 := congrArg (fun x => x.2) h
        exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    calc Bad3.card ≤ Col3.card * T.card := by simpa [card_product] using hle
      _ ≤ (4 * T.card ^ 2) * T.card := Nat.mul_le_mul_right _ hCol3_card
      _ = 4 * T.card ^ 3 := by ring
  have hBad4 : Bad4.card ≤ 4 * T.card ^ 3 := by
    have hle : Bad4.card ≤ (Col3 ×ˢ (univ : Finset ↥T)).card := by
      apply Finset.card_le_card_of_injOn (fun t => ((t.2.1, t.2.2.1, t.2.2.2), t.1))
      · intro t ht
        obtain ⟨htK, L, hL, h2, h3, h4⟩ := mem_filter.1 ht
        have h23 : t.2.1 ≠ t.2.2.1 := (mem_filter.1 htK).2.2.2.2.1.1
        exact mem_product.2 ⟨mem_filter.2 ⟨by simp, h23, L, hL, h2, h3, h4⟩, mem_univ _⟩
      · intro a _ b _ h
        have h2 := congrArg (fun x => x.1.1) h
        have h3 := congrArg (fun x => x.1.2.1) h
        have h4 := congrArg (fun x => x.1.2.2) h
        have h1 := congrArg (fun x => x.2) h
        exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    calc Bad4.card ≤ Col3.card * T.card := by simpa [card_product] using hle
      _ ≤ (4 * T.card ^ 2) * T.card := Nat.mul_le_mul_right _ hCol3_card
      _ = 4 * T.card ^ 3 := by ring
  let GoodK4 := K4 \ (Bad1 ∪ Bad2 ∪ Bad3 ∪ Bad4)
  have hGoodK4_card : (η / 2) * (T.card : ℝ) ^ 4 ≤ (GoodK4.card : ℝ) := by
    have hcov : K4 ⊆ GoodK4 ∪ Bad1 ∪ Bad2 ∪ Bad3 ∪ Bad4 := by
      intro t ht
      by_cases h1 : t ∈ Bad1
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ h1)))
      · by_cases h2 : t ∈ Bad2
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h2))
        · by_cases h3 : t ∈ Bad3
          · exact mem_union_left _ (mem_union_right _ h3)
          · by_cases h4 : t ∈ Bad4
            · exact mem_union_right _ h4
            · refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
                (mem_sdiff.2 ⟨ht, ?_⟩))))
              simp [h1, h2, h3, h4]
    have hnat : K4.card ≤ GoodK4.card + Bad1.card + Bad2.card + Bad3.card + Bad4.card := by
      calc K4.card ≤ (GoodK4 ∪ Bad1 ∪ Bad2 ∪ Bad3 ∪ Bad4).card := card_le_card hcov
        _ ≤ (GoodK4 ∪ Bad1 ∪ Bad2 ∪ Bad3).card + Bad4.card := card_union_le _ _
        _ ≤ (GoodK4 ∪ Bad1 ∪ Bad2).card + Bad3.card + Bad4.card :=
          Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ (GoodK4 ∪ Bad1).card + Bad2.card + Bad3.card + Bad4.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
        _ ≤ GoodK4.card + Bad1.card + Bad2.card + Bad3.card + Bad4.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _
    have hreal : (K4.card : ℝ) ≤ GoodK4.card + Bad1.card + Bad2.card + Bad3.card + Bad4.card := by
      exact_mod_cast hnat
    have hb1 : (Bad1.card : ℝ) ≤ 4 * (T.card : ℝ) ^ 3 := by exact_mod_cast hBad1
    have hb2 : (Bad2.card : ℝ) ≤ 4 * (T.card : ℝ) ^ 3 := by exact_mod_cast hBad2
    have hb3 : (Bad3.card : ℝ) ≤ 4 * (T.card : ℝ) ^ 3 := by exact_mod_cast hBad3
    have hb4 : (Bad4.card : ℝ) ≤ 4 * (T.card : ℝ) ^ 3 := by exact_mod_cast hBad4
    have hT_large : 32 / η ≤ (T.card : ℝ) := by
      have hceil : 32 / η ≤ (⌈32 / η⌉₊ : ℝ) := Nat.le_ceil _
      have hcast : (⌈32 / η⌉₊ : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast (show ⌈32 / η⌉₊ ≤ T.card by omega)
      linarith
    have h16 : 16 * (T.card : ℝ) ^ 3 ≤ (η / 2) * (T.card : ℝ) ^ 4 := by
      have hmul : 32 ≤ η * (T.card : ℝ) := by
        have := (div_le_iff₀ hη).1 hT_large
        linarith
      have hT3 : (0 : ℝ) ≤ (T.card : ℝ) ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_right hmul hT3
      linarith [show (T.card : ℝ) ^ 4 = (T.card : ℝ) * (T.card : ℝ) ^ 3 by ring]
    linarith [hk4_all]
  let Pairs (p q : ↥T) : Finset (↥T × ↥T) :=
    (univ ×ˢ univ).filter (fun z => (p, q, z.1, z.2) ∈ GoodK4)
  have hsum_pairs : GoodK4.card ≤
      ∑ pq ∈ (univ ×ˢ univ : Finset (↥T × ↥T)), (Pairs pq.1 pq.2).card := by
    have hsub : GoodK4 ⊆ (univ ×ˢ univ : Finset (↥T × ↥T)).biUnion
        (fun pq => (Pairs pq.1 pq.2).image (fun z => (pq.1, pq.2, z.1, z.2))) := by
      intro t ht
      exact mem_biUnion.2 ⟨(t.1, t.2.1), by simp,
        mem_image.2 ⟨(t.2.2.1, t.2.2.2), mem_filter.2 ⟨by simp, ht⟩, rfl⟩⟩
    calc GoodK4.card
        ≤ ((univ ×ˢ univ : Finset (↥T × ↥T)).biUnion
            (fun pq => (Pairs pq.1 pq.2).image (fun z => (pq.1, pq.2, z.1, z.2)))).card :=
          card_le_card hsub
      _ ≤ ∑ pq ∈ (univ ×ˢ univ : Finset (↥T × ↥T)),
            ((Pairs pq.1 pq.2).image (fun z => (pq.1, pq.2, z.1, z.2))).card := card_biUnion_le
      _ ≤ ∑ pq ∈ (univ ×ˢ univ : Finset (↥T × ↥T)), (Pairs pq.1 pq.2).card :=
            sum_le_sum (fun _ _ => card_image_le)
  let Heavy : Finset (↥T × ↥T) := (univ ×ˢ univ).filter
    (fun pq => (η / 4) * (T.card : ℝ) ^ 2 ≤ ((Pairs pq.1 pq.2).card : ℝ))
  have hHeavy_card : (η / 4) * (T.card : ℝ) ^ 2 ≤ (Heavy.card : ℝ) := by
    have hsplit : ∑ pq ∈ (univ ×ˢ univ : Finset (↥T × ↥T)), ((Pairs pq.1 pq.2).card : ℝ) =
        (∑ pq ∈ Heavy, ((Pairs pq.1 pq.2).card : ℝ)) +
        (∑ pq ∈ (univ ×ˢ univ : Finset (↥T × ↥T)) \ Heavy, ((Pairs pq.1 pq.2).card : ℝ)) := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
    have hpart1 : ∑ pq ∈ Heavy, ((Pairs pq.1 pq.2).card : ℝ) ≤
        (Heavy.card : ℝ) * (T.card : ℝ) ^ 2 := by
      calc ∑ pq ∈ Heavy, ((Pairs pq.1 pq.2).card : ℝ)
          ≤ ∑ _pq ∈ Heavy, (T.card : ℝ) ^ 2 := by
            apply sum_le_sum
            intro pq _
            have hle : (Pairs pq.1 pq.2).card ≤ (univ ×ˢ univ : Finset (↥T × ↥T)).card :=
              card_le_card (filter_subset _ _)
            have hcast : ((Pairs pq.1 pq.2).card : ℝ) ≤
                ((univ ×ˢ univ : Finset (↥T × ↥T)).card : ℝ) := by exact_mod_cast hle
            simpa [card_product, sq] using hcast
        _ = (Heavy.card : ℝ) * (T.card : ℝ) ^ 2 := by simp
    have hpart2 : ∑ pq ∈ (univ ×ˢ univ : Finset (↥T × ↥T)) \ Heavy,
        ((Pairs pq.1 pq.2).card : ℝ) ≤ (T.card : ℝ) ^ 2 * ((η / 4) * (T.card : ℝ) ^ 2) := by
      calc ∑ pq ∈ (univ ×ˢ univ : Finset (↥T × ↥T)) \ Heavy, ((Pairs pq.1 pq.2).card : ℝ)
          ≤ ∑ _pq ∈ (univ ×ˢ univ : Finset (↥T × ↥T)) \ Heavy, (η / 4) * (T.card : ℝ) ^ 2 := by
            apply sum_le_sum
            intro pq hpq
            have hnot : pq ∉ Heavy := (mem_sdiff.1 hpq).2
            have hlt : ((Pairs pq.1 pq.2).card : ℝ) < (η / 4) * (T.card : ℝ) ^ 2 := by
              by_contra! hge
              exact hnot (mem_filter.2 ⟨(mem_sdiff.1 hpq).1, hge⟩)
            exact hlt.le
        _ = (((univ ×ˢ univ : Finset (↥T × ↥T)) \ Heavy).card : ℝ) * ((η / 4) * (T.card : ℝ) ^ 2) := by
            simp
        _ ≤ ((univ ×ˢ univ : Finset (↥T × ↥T)).card : ℝ) * ((η / 4) * (T.card : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast card_le_card sdiff_subset
        _ = (T.card : ℝ) ^ 2 * ((η / 4) * (T.card : ℝ) ^ 2) := by simp [card_product, sq]
    have hsum_real : (GoodK4.card : ℝ) ≤
        ∑ pq ∈ (univ ×ˢ univ : Finset (↥T × ↥T)), ((Pairs pq.1 pq.2).card : ℝ) := by
      exact_mod_cast hsum_pairs
    have hT2_pos : (0 : ℝ) < (T.card : ℝ) ^ 2 := by
      have : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast (show 0 < T.card by omega)
      positivity
    have h4 : (η / 4) * (T.card : ℝ) ^ 2 * (T.card : ℝ) ^ 2 ≤
        (Heavy.card : ℝ) * (T.card : ℝ) ^ 2 := by
      nlinarith only [hGoodK4_card, hsum_real, hsplit, hpart1, hpart2]
    exact le_of_mul_le_mul_right h4 hT2_pos
  have k_bound : ∀ m : ℕ, (η / 64) * (T.card : ℝ) ^ 2 ≤ (m : ℝ) → T.card ^ 2 ≤ k * m := by
    intro m hm
    have hk_ge : 64 / η ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈64 / η⌉₊)
    have hmul : (T.card : ℝ) ^ 2 ≤ (k : ℝ) * (m : ℝ) := by
      have h1 : (64 / η) * ((η / 64) * (T.card : ℝ) ^ 2) ≤ (k : ℝ) * (m : ℝ) :=
        mul_le_mul hk_ge hm (by positivity) (by positivity)
      have h2 : (64 / η) * ((η / 64) * (T.card : ℝ) ^ 2) = (T.card : ℝ) ^ 2 := by
        calc (64 / η) * ((η / 64) * (T.card : ℝ) ^ 2)
            = (η / η) * (T.card : ℝ) ^ 2 := by ring
          _ = (T.card : ℝ) ^ 2 := by rw [div_self hη.ne', one_mul]
      linarith only [h1, h2]
    exact_mod_cast hmul
  have heavy_props : ∀ pq ∈ Heavy,
      pq.1 ≠ pq.2 ∧ line[ℝ, (pq.1 : ℝ²), (pq.2 : ℝ²)] ∈ A := by
    intro pq hpq
    have hcard : (η / 4) * (T.card : ℝ) ^ 2 ≤ ((Pairs pq.1 pq.2).card : ℝ) :=
      (mem_filter.1 hpq).2
    have hne_pairs : (Pairs pq.1 pq.2).Nonempty := card_pos.1 (by
      have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast (show 0 < T.card by omega)
      have hpos : (0 : ℝ) < (η / 4) * (T.card : ℝ) ^ 2 := by positivity
      exact_mod_cast hpos.trans_le hcard)
    obtain ⟨⟨z1, z2⟩, hz⟩ := hne_pairs
    have hbase_mem : (pq.1, pq.2, z1, z2) ∈ K4 := (mem_sdiff.1 (mem_filter.1 hz).2).1
    obtain ⟨hpq_sub, L₀, hL₀, hpL₀, hqL₀⟩ := (mem_filter.1 hbase_mem).2.1
    have hpq_ne : (pq.1 : ℝ²) ≠ (pq.2 : ℝ²) := fun h => hpq_sub (Subtype.ext h)
    exact ⟨hpq_sub, (hline_eq hpq_ne hL₀ hpL₀ hqL₀).symm ▸ hL₀⟩
  let F : Finset (AffineSubspace ℝ ℝ²) :=
    Heavy.image (fun pq => line[ℝ, (pq.1 : ℝ²), (pq.2 : ℝ²)])
  have hF_sub_A : F ⊆ A := by
    intro L hL
    obtain ⟨pq, hpq, rfl⟩ := mem_image.1 hL
    exact (heavy_props pq hpq).2
  have hF_sub_R : (↑F : Set (AffineSubspace ℝ ℝ²)) ⊆ R := by
    intro L hL
    exact hA_mem.1 (hF_sub_A (Finset.mem_coe.1 hL))
  have hF_card : T.card ^ 2 ≤ k * F.card := by
    have hH_sub : Heavy ⊆ F.biUnion (fun L => block L ×ˢ block L) := by
      intro pq hpq
      refine mem_biUnion.2 ⟨line[ℝ, (pq.1 : ℝ²), (pq.2 : ℝ²)],
        mem_image.2 ⟨pq, hpq, rfl⟩,
        mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, left_mem_affineSpan_pair ℝ _ _⟩,
          mem_filter.2 ⟨mem_univ _, right_mem_affineSpan_pair ℝ _ _⟩⟩⟩
    have hH_nat : Heavy.card ≤ 16 * F.card := by
      calc Heavy.card
          ≤ (F.biUnion (fun L => block L ×ˢ block L)).card := card_le_card hH_sub
        _ ≤ ∑ L ∈ F, (block L ×ˢ block L).card := card_biUnion_le
        _ = ∑ L ∈ F, (block L).card * (block L).card := by
              apply sum_congr rfl; intro L _; rw [card_product]
        _ = ∑ _L ∈ F, 16 := by
              apply sum_congr rfl
              intro L hL
              rw [hblock_card L (hF_sub_A hL)]
        _ = 16 * F.card := by simp [mul_comm]
    have hH_real : (Heavy.card : ℝ) ≤ 16 * (F.card : ℝ) := by exact_mod_cast hH_nat
    exact k_bound F.card (by linarith only [hHeavy_card, hH_real])
  refine ⟨F, hF_sub_R, hF_card, ?_⟩
  intro L hLF
  obtain ⟨⟨p, q⟩, hpqH, rfl⟩ := mem_image.1 hLF
  obtain ⟨hpq_sub, hLA⟩ := heavy_props (p, q) hpqH
  have hpq_ne : (p : ℝ²) ≠ (q : ℝ²) := fun h => hpq_sub (Subtype.ext h)
  have hpq_pairs : (η / 4) * (T.card : ℝ) ^ 2 ≤ ((Pairs p q).card : ℝ) :=
    (mem_filter.1 hpqH).2
  let L₀ := line[ℝ, (p : ℝ²), (q : ℝ²)]
  have hpL₀ : (p : ℝ²) ∈ L₀ := left_mem_affineSpan_pair ℝ _ _
  have hqL₀ : (q : ℝ²) ∈ L₀ := right_mem_affineSpan_pair ℝ _ _
  let G : Finset (AffineSubspace ℝ ℝ²) := A.filter (fun M =>
    2 ≤ (T.filter (fun x => x ∈ M ∧ x ∉ L₀ ∧
      line[ℝ, (p : ℝ²), x] ∈ R ∧ line[ℝ, (q : ℝ²), x] ∈ R)).card)
  have hG_sub_R : (↑G : Set (AffineSubspace ℝ ℝ²)) ⊆ R := by
    intro M hM
    exact hA_mem.1 (filter_subset _ _ (Finset.mem_coe.1 hM))
  have hG_card : T.card ^ 2 ≤ k * G.card := by
    have hpairs_sub : Pairs p q ⊆ G.biUnion (fun M => block M ×ˢ block M) := by
      intro ⟨z1, z2⟩ hz
      have hgood : (p, q, z1, z2) ∈ GoodK4 := (mem_filter.1 hz).2
      obtain ⟨hK4, hnotB⟩ := mem_sdiff.1 hgood
      have ht := (mem_filter.1 hK4).2
      have hnotB1 : (p, q, z1, z2) ∉ Bad1 := fun h =>
        hnotB (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
      have hnotB2 : (p, q, z1, z2) ∉ Bad2 := fun h =>
        hnotB (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
      have hz1_notL0 : z1.1 ∉ L₀ := fun h =>
        hnotB1 (mem_filter.2 ⟨hK4, L₀, hLA, hpL₀, hqL₀, h⟩)
      have hz2_notL0 : z2.1 ∉ L₀ := fun h =>
        hnotB2 (mem_filter.2 ⟨hK4, L₀, hLA, hpL₀, hqL₀, h⟩)
      have adj_line : ∀ {u v : ↥T}, Gr.Adj u v → line[ℝ, (u : ℝ²), (v : ℝ²)] ∈ R := by
        intro u v ⟨huv, M, hMA, huM, hvM⟩
        have huv' : (u : ℝ²) ≠ (v : ℝ²) := fun h => huv (Subtype.ext h)
        exact hA_mem.1 ((hline_eq huv' hMA huM hvM).symm ▸ hMA)
      have hpz1 : line[ℝ, (p : ℝ²), (z1 : ℝ²)] ∈ R := adj_line ht.2.1
      have hqz1 : line[ℝ, (q : ℝ²), (z1 : ℝ²)] ∈ R := adj_line ht.2.2.2.1
      have hpz2 : line[ℝ, (p : ℝ²), (z2 : ℝ²)] ∈ R := adj_line ht.2.2.1
      have hqz2 : line[ℝ, (q : ℝ²), (z2 : ℝ²)] ∈ R := adj_line ht.2.2.2.2.1
      obtain ⟨hz12_ne, M, hMA, hz1M, hz2M⟩ := ht.2.2.2.2.2
      have h2card : 2 ≤ (T.filter (fun x => x ∈ M ∧ x ∉ L₀ ∧
          line[ℝ, (p : ℝ²), x] ∈ R ∧ line[ℝ, (q : ℝ²), x] ∈ R)).card := by
        have hsub2 : ({z1.1, z2.1} : Finset ℝ²) ⊆ T.filter (fun x => x ∈ M ∧ x ∉ L₀ ∧
            line[ℝ, (p : ℝ²), x] ∈ R ∧ line[ℝ, (q : ℝ²), x] ∈ R) := by
          intro x hx
          rcases mem_insert.1 hx with rfl | hx
          · exact mem_filter.2 ⟨z1.2, hz1M, hz1_notL0, hpz1, hqz1⟩
          · rw [mem_singleton.1 hx]
            exact mem_filter.2 ⟨z2.2, hz2M, hz2_notL0, hpz2, hqz2⟩
        have hne12 : z1.1 ≠ z2.1 := fun h => hz12_ne (Subtype.ext h)
        calc 2 = ({z1.1, z2.1} : Finset ℝ²).card := (card_pair hne12).symm
          _ ≤ _ := card_le_card hsub2
      have hMG : M ∈ G := mem_filter.2 ⟨hMA, h2card⟩
      exact mem_biUnion.2 ⟨M, hMG,
        mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hz1M⟩, mem_filter.2 ⟨mem_univ _, hz2M⟩⟩⟩
    have hG_nat : (Pairs p q).card ≤ 16 * G.card := by
      calc (Pairs p q).card
          ≤ (G.biUnion (fun M => block M ×ˢ block M)).card := card_le_card hpairs_sub
        _ ≤ ∑ M ∈ G, (block M ×ˢ block M).card := card_biUnion_le
        _ = ∑ M ∈ G, (block M).card * (block M).card := by
              apply sum_congr rfl; intro M _; rw [card_product]
        _ = ∑ _M ∈ G, 16 := by
              apply sum_congr rfl
              intro M hM
              rw [hblock_card M (mem_filter.1 hM).1]
        _ = 16 * G.card := by simp [mul_comm]
    have hG_real : ((Pairs p q).card : ℝ) ≤ 16 * (G.card : ℝ) := by exact_mod_cast hG_nat
    exact k_bound G.card (by linarith only [hpq_pairs, hG_real])
  exact ⟨p.1, p.2, q.1, q.2, hpL₀, hqL₀, hpq_ne, G, hG_sub_R, hG_card,
    fun M hM => (mem_filter.1 hM).2⟩
