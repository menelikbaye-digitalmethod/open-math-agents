import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1_H3_R2

/-!
# Reusable barycentric & tripartite geometry lemmas for Wave-6A Erdos101 Targets 4 & 5
-/

namespace Scratch101W6A2

open EuclideanGeometry
open scoped Classical BigOperators

private lemma line_eq_of_mem_of_ne {p q r : ℝ²} (_hpq : p ≠ q) (hpr : p ≠ r)
    (hr : r ∈ line[ℝ, p, q]) : line[ℝ, p, q] = line[ℝ, p, r] :=
  (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p q) hr hpr).symm

private lemma exists_lineMap_of_mem_line {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q]) :
    ∃ t : ℝ, r = (1 - t) • p + t • q := by
  have hmem : r -ᵥ p ∈ (line[ℝ, p, q]).direction :=
    AffineSubspace.vsub_mem_direction hr (left_mem_affineSpan_pair ℝ p q)
  rw [direction_affineSpan, vectorSpan_pair] at hmem
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨-s, ?_⟩
  rw [vsub_eq_sub, vsub_eq_sub] at hs
  have h1 : r = p + s • (p - q) := by rw [hs]; abel
  rw [h1]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma mem_line_of_bary {p q r : ℝ²} {t : ℝ} (hr : r = (1 - t) • p + t • q) :
    r ∈ line[ℝ, p, q] := by
  have heq : AffineMap.lineMap p q t = r := by
    rw [hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]
    abel
  exact heq ▸ AffineMap.lineMap_mem_affineSpan_pair t p q

private lemma four_card_on_line {S : Finset ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, hnc⟩ := hL
  have hset : ((S.filter (fun p => p ∈ line[ℝ, a, b]) : Finset ℝ²) : Set ℝ²) =
      (line[ℝ, a, b] : Set ℝ²) ∩ (S : Set ℝ²) := by ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, hset, hnc]

-- ============================================================================
-- Target 4: Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2 (.R1, .R2, .R3)
-- ============================================================================
-- ============================================================================
-- Target 5: Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R1.H2 (.R1, .R2, .R3)
-- ============================================================================
theorem t5_trip_distinct_x :
    ∀ S S1 S2 S3 : Finset ℝ²,
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
      ∀ T' : Finset (S × S × S),
        (∀ e ∈ T', (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
          (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
        ∀ e ∈ T', (e.1 : ℝ²) ≠ e.2.1 ∧ (e.1 : ℝ²) ≠ e.2.2 ∧ (e.2.1 : ℝ²) ≠ e.2.2 ∧
          (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧ (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 := by
  intro S S1 S2 S3 ⟨d12, d13, d23⟩ T' hT e he
  obtain ⟨h1, h2, h3, hmem, hx12⟩ := hT e he
  have hne12 : (e.1 : ℝ²) ≠ e.2.1 := fun h => Finset.disjoint_left.mp d12 h1 (h ▸ h2)
  have hne13 : (e.1 : ℝ²) ≠ e.2.2 := fun h => Finset.disjoint_left.mp d13 h1 (h ▸ h3)
  have hne23 : (e.2.1 : ℝ²) ≠ e.2.2 := fun h => Finset.disjoint_left.mp d23 h2 (h ▸ h3)
  obtain ⟨t, hlin⟩ := exists_lineMap_of_mem_line hmem
  have ht0 : t ≠ 0 := by
    intro h0; subst h0; simp at hlin; exact hne13 (congrArg Subtype.val hlin.symm)
  have ht1 : t ≠ 1 := by
    intro h1'; subst h1'; simp at hlin; exact hne23 (congrArg Subtype.val hlin.symm)
  have hx : (e.2.2 : ℝ²) 0 = (1 - t) * (e.1 : ℝ²) 0 + t * (e.2.1 : ℝ²) 0 := by
    have := congrArg (fun v : ℝ² => v 0) hlin; simpa using this
  have hx13 : (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 := by
    intro h; have : t * ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact ht0 h0
    · exact hx12 (by linarith)
  have hx23 : (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 := by
    intro h; have : (1 - t) * ((e.1 : ℝ²) 0 - (e.2.1 : ℝ²) 0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact ht1 (by linarith)
    · exact hx12 (by linarith)
  exact ⟨hne12, hne13, hne23, hx13, hx23⟩

theorem t5_trip_dual_weight :
    ∀ h1 h2 h3 s1 t : ℝ,
      h3 = (1 - s1) * h1 + s1 * h2 →
      t * h3 = s1 * h2 →
      (1 - t) * h3 = (1 - s1) * h1 := by
  intro h1 h2 h3 s1 t hsum hmul
  linarith

end Scratch101W6A2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1_H3_R2.H3 := Scratch101W6A2.t5_trip_dual_weight
