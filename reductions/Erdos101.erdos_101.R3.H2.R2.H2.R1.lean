import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
Choose a triangle on each four-point line. Distinct lines give edge-disjoint
chosen triangles. The Ruzsa–Szemerédi removal lemma then forces cubically
many additional triangles at any fixed positive line density. This reduces
the clean-anchor residual to a choice of triples with sparse completions.
The earlier PR 40754 already uses edge-disjoint triangles and removal on
lines with sixteen distinct supporting anchors. Here the graph and
the selected triples are chosen simultaneously over every rich line under
the clean-subfamily hypotheses of PR 40278.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1

open EuclideanGeometry SimpleGraph
open OMA.R_Erdos101_erdos_101_R3_H2_R2 (four_finite clean_bound)
open scoped Classical

/-- A triangle on each rich line obstructs every triangle-free deletion. -/
def H1 : Prop :=
  ∀ (T : Finset ℝ²) (G : SimpleGraph T) (ε : ℝ),
    ε * (T.card : ℝ)^2 ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard →
    (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      ∃ A ∈ G.cliqueFinset 3, ∀ p ∈ A, (p : ℝ²) ∈ L) →
    G.FarFromTriangleFree ε

/-- The open geometric step asks for one supported triangle per line and a
graph on the points with few triangles outside that chosen family. -/

def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ∃ (G : SimpleGraph T) (D : Finset (Finset T)),
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ A ∈ D,
        A ∈ G.cliqueFinset 3 ∧ ∀ p ∈ A, (p : ℝ²) ∈ L) ∧
      D.card ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard ∧
      (((G.cliqueFinset 3 \ D).card : ℝ) < η * (T.card : ℝ)^3)

private lemma determined {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {p q : T}
    (hp : (p : ℝ²) ∈ L) (hq : (q : ℝ²) ∈ L) (hne : p ≠ q) :
    line[ℝ,(p : ℝ²),(q : ℝ²)] = L := by
  obtain ⟨⟨_, _, _, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq (Subtype.val_injective.ne hne)

theorem packing : H1 := by
  intro T G ε dense cover
  let lines := (four_finite T).toFinset
  have membership (l : lines) := (four_finite T).mem_toFinset.mp l.prop
  choose triangle clique onLine using fun l : lines => cover l.val (membership l)
  have common {i j : lines} {p q : T} (hp : p ∈ triangle i) (hq : q ∈ triangle i)
      (hp' : p ∈ triangle j) (hq' : q ∈ triangle j) (ne : p ≠ q) : i = j :=
    Subtype.ext <| (determined (membership i) (onLine i p hp) (onLine i q hq) ne).symm.trans
      (determined (membership j) (onLine j p hp') (onLine j q hq') ne)
  have inject : Function.Injective triangle := by
    intro i j eq
    have size := (mem_cliqueFinset_iff.mp (clique i)).2
    obtain ⟨p, hp, q, hq, ne⟩ := Finset.one_lt_card.mp (show 1 < (triangle i).card by omega)
    exact common hp hq (eq ▸ hp) (eq ▸ hq) ne
  let family := Finset.univ.image triangle
  apply farFromTriangleFree_of_disjoint_triangles family
  · intro A hA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    exact clique i
  · intro A hA B hB ne p hp q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    by_contra hpq
    exact ne (congrArg triangle (common hp.1 hq.1 hp.2 hq.2 hpq))
  · simpa [family, Finset.card_image_of_injective _ inject, lines,
      Set.ncard_eq_toFinset_card _ (four_finite T)] using dense

private lemma line_bound (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ T.card ^ 2 := by
  have h := clean_bound T T ∅ (by
    intro L hL _
    obtain ⟨a, ha, b, hb, ne, eq⟩ := hL.1
    exact ⟨a, ha, b, hb, ne, eq⟩)
  simp only [Finset.card_empty, Nat.choose_zero_succ, Nat.add_zero] at h
  have twice := OMA.R_Erdos101_erdos_101_R3_H2_R2.twice_choose_two_le_square T.card
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2.H2 := by
  intro pack sparse s C hs
  let ε := (s : ℝ)⁻¹
  let δ := triangleRemovalBound ε / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hδ : 0 < δ := half_pos (triangleRemovalBound_pos hε)
  obtain ⟨K, hK⟩ := sparse s C hs δ hδ
  obtain ⟨J, hJ⟩ := exists_nat_gt δ⁻¹
  refine ⟨max K J, ?_⟩
  intro T B hT cap sub size gen hard
  obtain ⟨G, D, cover, bound, few⟩ := hK T B (le_trans (le_max_left ..) hT) cap sub size gen hard
  by_contra! dense
  have density : ε * (T.card : ℝ)^2 ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
    dsimp [ε]
    rw [← div_eq_inv_mul, div_le_iff₀ (by exact_mod_cast hs : 0 < (s : ℝ))]
    exact_mod_cast (by simpa [Nat.mul_comm] using dense)
  have big := (pack T G ε density (fun L hL => by
    obtain ⟨A, _, hA, onL⟩ := cover L hL
    exact ⟨A, hA, onL⟩)).le_card_cliqueFinset
  rw [Fintype.card_coe] at big
  have jle : J ≤ T.card := le_trans (le_max_right ..) hT
  have large : δ⁻¹ < (T.card : ℝ) := hJ.trans_le (by exact_mod_cast jle)
  have grow : 1 ≤ δ * T.card := by
    have := (inv_lt_iff_one_lt_mul₀ hδ).mp large
    linarith
  have absorb := mul_le_mul_of_nonneg_right grow (sq_nonneg (T.card : ℝ))
  have count := Finset.card_le_card (show G.cliqueFinset 3 ⊆ (G.cliqueFinset 3 \ D) ∪ D by
    intro A hA
    by_cases inD : A ∈ D
    · exact Finset.mem_union_right _ inD
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hA, inD⟩))
  have split := count.trans (Finset.card_union_le ..)
  have clean : D.card ≤ T.card^2 := bound.trans (line_bound T)
  have total : ((G.cliqueFinset 3).card : ℝ) ≤ ((G.cliqueFinset 3 \ D).card : ℝ) + (T.card : ℝ)^2 :=
    by exact_mod_cast (split.trans (Nat.add_le_add_left clean _))
  change ((G.cliqueFinset 3 \ D).card : ℝ) < δ * (T.card : ℝ)^3 at few
  dsimp [δ] at absorb few
  nlinarith

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1
