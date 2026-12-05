import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R2

/-!
# Scratch proofs for Erdos101.R1.H1.R1.H2.R1.H1.{R2, R3} H1 and H2
-/

namespace ScratchR1H1R1H2R1H1

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma line_eq_of_four_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

theorem r2_h1 :
    ∀ τ : ℝ, 0 < τ → ∃ N : ℕ,
      ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S →
      ∀ F : MvPolynomial (Fin 2) ℝ,
        (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card) →
        ∀ p ∈ T, ∃ A' : Finset (AffineSubspace ℝ ℝ²), (τ / 2) * S.card ≤ A'.card ∧
          ∀ L ∈ A', p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card ∧
            (∀ x ∈ L, x ≠ p → x 0 ≠ p 0) := by
  intro τ hτ
  refine ⟨Nat.ceil (2 / τ) + 1, ?_⟩
  intro S T hN _ F hrich p hp
  obtain ⟨A, hAcard, hA⟩ := hrich p hp
  let V := A.filter (fun L => ∃ x ∈ L, x ≠ p ∧ x 0 = p 0)
  have hVcard : V.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro L1 hL1 L2 hL2
    obtain ⟨hL1A, x1, hx1L, hx1ne, hx10⟩ := Finset.mem_filter.mp hL1
    obtain ⟨hL2A, x2, hx2L, hx2ne, hx20⟩ := Finset.mem_filter.mp hL2
    have hL1eq : line[ℝ, p, x1] = L1 := line_eq_of_four_line (hA L1 hL1A).2.1 (hA L1 hL1A).1 hx1L hx1ne.symm
    have hL2eq : line[ℝ, p, x2] = L2 := line_eq_of_four_line (hA L2 hL2A).2.1 (hA L2 hL2A).1 hx2L hx2ne.symm
    have hdy1 : x1 1 - p 1 ≠ 0 := by
      intro h0
      apply hx1ne
      ext i
      fin_cases i
      · exact hx10
      · change x1 1 = p 1; linarith
    have hx2_eq : AffineMap.lineMap p x1 ((x2 1 - p 1) / (x1 1 - p 1)) = x2 := by
      ext i
      fin_cases i
      · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        change ((x2 1 - p 1) / (x1 1 - p 1)) * (x1 0 - p 0) + p 0 = x2 0
        rw [hx10, hx20]; ring
      · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        change ((x2 1 - p 1) / (x1 1 - p 1)) * (x1 1 - p 1) + p 1 = x2 1
        field_simp [hdy1]; ring
    have hx2_in : x2 ∈ line[ℝ, p, x1] := hx2_eq ▸ AffineMap.lineMap_mem_affineSpan_pair _ p x1
    have hx2L1 : x2 ∈ L1 := by rwa [← hL1eq]
    have h21 : line[ℝ, p, x2] = L1 := line_eq_of_four_line (hA L1 hL1A).2.1 (hA L1 hL1A).1 hx2L1 hx2ne.symm
    exact h21.symm.trans hL2eq
  let A' := A.filter (fun L => ¬ ∃ x ∈ L, x ≠ p ∧ x 0 = p 0)
  have hpart : V.card + A'.card = A.card := Finset.card_filter_add_card_filter_not _
  have hSge : 2 / τ ≤ (S.card : ℝ) := by
    have h1 : 2 / τ ≤ (Nat.ceil (2 / τ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / τ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : Nat.ceil (2 / τ) ≤ S.card)
    linarith
  have h1le : (1 : ℝ) ≤ (τ / 2) * (S.card : ℝ) := by
    have := (div_le_iff₀ hτ).mp hSge
    linarith
  have hpartR : (V.card : ℝ) + (A'.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hpart
  have hV1 : (V.card : ℝ) ≤ 1 := by exact_mod_cast hVcard
  refine ⟨A', by linarith, ?_⟩
  intro L hL
  obtain ⟨hLA, hnv⟩ := Finset.mem_filter.mp hL
  obtain ⟨hpL, h4, h2⟩ := hA L hLA
  exact ⟨hpL, h4, h2, fun x hxL hne h0 => hnv ⟨x, hxL, hne, h0⟩⟩

end ScratchR1H1R1H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R2.H1 := ScratchR1H1R1H2R1H1.r2_h1
