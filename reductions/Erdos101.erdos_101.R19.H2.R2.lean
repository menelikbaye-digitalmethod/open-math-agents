import OMAReductions.R_Erdos101_erdos_101_R19

-- Reduction Erdos101.erdos_101.R19.H2.R2 of step Erdos101.erdos_101.R19.H2
-- Credit: @Oceanswave

/-!
# Tripartite Rainbow Focal-Star Reduction for Rich Four-Point Triangles (`R19.H2.R2`)

Reduces `OMA.R_Erdos101_erdos_101_R19.H2` (subcubic sparsity of non-collinear triangles whose
three sides are four-point lines) to a focal-star incidence configuration:

1. `H1`: Any 3-uniform hypergraph `T ⊆ S.powersetCard 3` on a nonempty finite set `S ⊆ ℝ²` with
   `c * |S|^3 ≤ |T|` admits pairwise disjoint subsets `V1, V2, V3 ⊆ S` and a focal vertex
   `p₀ ∈ V1` belonging to at least `(2 * c / 9) * |S|^2` rainbow triples `{p₀, y, z} ∈ T` with
   `(y, z) ∈ V2 × V3`.
2. `H2`: When `E ⊆ V2 × V3` consists of `≥ η * |S|^2` pairs forming non-collinear rich triangles
   with `p₀`, four-point line occupancy forces at least `(η / 3) * |S|` distinct four-point lines
   through `p₀` and at least `(η / 12) * |S|^2` distinct transversal four-point lines `line[ℝ, y, z]`
   avoiding `p₀`.
3. `H3`: Sparsity of such focal-star rich-triangle configurations in five-free point sets.
-/

namespace OMA.R_Erdos101_erdos_101_R19_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Tripartite rainbow and focal-vertex link extraction for dense 3-uniform hypergraphs. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ S : Finset ℝ², 0 < S.card → ∀ T : Finset (Finset ℝ²),
    T ⊆ S.powersetCard 3 → c * (S.card : ℝ) ^ 3 ≤ (T.card : ℝ) →
    ∃ V1 V2 V3 : Finset ℝ²,
      V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
      ∃ p₀ ∈ V1,
        (2 * c / 9) * (S.card : ℝ) ^ 2 ≤
          (((V2 ×ˢ V3).filter (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).card : ℝ)

/-- Four-point star degree and transversal four-point line density from a dense focal link `E`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ S V2 V3 : Finset ℝ², V2 ⊆ S → V3 ⊆ S →
    ∀ p₀ ∈ S, p₀ ∉ V2 → p₀ ∉ V3 → Disjoint V2 V3 →
    ∀ E : Finset (ℝ² × ℝ²), E ⊆ V2 ×ˢ V3 → η * (S.card : ℝ) ^ 2 ≤ (E.card : ℝ) →
      (∀ yz ∈ E, ¬ Collinear ℝ ({p₀, yz.1, yz.2} : Set ℝ²) ∧
        line[ℝ, p₀, yz.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, p₀, yz.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, yz.1, yz.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (η / 3) * (S.card : ℝ) ≤ ((E.image (fun yz => line[ℝ, p₀, yz.1])).card : ℝ) ∧
      (η / 12) * (S.card : ℝ) ^ 2 ≤ ((E.image (fun yz => line[ℝ, yz.1, yz.2])).card : ℝ)

/-- Sparsity of focal-star rich-triangle configurations with linear star degree and quadratic
transversal four-point line count. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ V2 V3 : Finset ℝ², V2 ⊆ S → V3 ⊆ S →
    ∀ p₀ ∈ S, p₀ ∉ V2 → p₀ ∉ V3 → Disjoint V2 V3 →
    ∀ E : Finset (ℝ² × ℝ²), E ⊆ V2 ×ˢ V3 →
      (∀ yz ∈ E, ¬ Collinear ℝ ({p₀, yz.1, yz.2} : Set ℝ²) ∧
        line[ℝ, p₀, yz.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, p₀, yz.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, yz.1, yz.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (η / 3) * (S.card : ℝ) ≤ ((E.image (fun yz => line[ℝ, p₀, yz.1])).card : ℝ) →
      (η / 12) * (S.card : ℝ) ^ 2 ≤ ((E.image (fun yz => line[ℝ, yz.1, yz.2])).card : ℝ) →
      (E.card : ℝ) < η * (S.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R19.H2 := by
  intro h1 h2 h3 c hc
  let η : ℝ := 2 * c / 9
  have hη : 0 < η := by positivity
  obtain ⟨N, hN⟩ := h3 η hη
  refine ⟨max N 1, fun S hSN h5 => ?_⟩
  have hSpos : 0 < S.card := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hSN)
  have hSN' : N ≤ S.card := (le_max_left N 1).trans hSN
  set T := (S.powersetCard 3).filter (fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  by_contra hnot
  have hge : c * (S.card : ℝ) ^ 3 ≤ (T.card : ℝ) := le_of_not_gt hnot
  obtain ⟨V1, V2, V3, hV1, hV2, hV3, h12, h13, h23, p₀, hp₀1, hEcard⟩ :=
    h1 c hc S hSpos T (Finset.filter_subset _ _) hge
  set E := (V2 ×ˢ V3).filter (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)
  have hp₀S : p₀ ∈ S := hV1 hp₀1
  have hp₀2 : p₀ ∉ V2 := Finset.disjoint_left.mp h12 hp₀1
  have hp₀3 : p₀ ∉ V3 := Finset.disjoint_left.mp h13 hp₀1
  have hEprop : ∀ yz ∈ E, ¬ Collinear ℝ ({p₀, yz.1, yz.2} : Set ℝ²) ∧
      line[ℝ, p₀, yz.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, p₀, yz.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, yz.1, yz.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro yz hyz
    obtain ⟨hyzP, hmemT⟩ := Finset.mem_filter.mp hyz
    obtain ⟨hyV2, hzV3⟩ := Finset.mem_product.mp hyzP
    obtain ⟨hnc, hlines⟩ := (Finset.mem_filter.mp hmemT).2
    have hne1 : p₀ ≠ yz.1 := fun h => hp₀2 (h ▸ hyV2)
    have hne2 : p₀ ≠ yz.2 := fun h => hp₀3 (h ▸ hzV3)
    have hne3 : yz.1 ≠ yz.2 := fun h => Finset.disjoint_left.mp h23 hyV2 (h ▸ hzV3)
    have hcoe : (({p₀, yz.1, yz.2} : Finset ℝ²) : Set ℝ²) = {p₀, yz.1, yz.2} := by
      ext x; simp
    refine ⟨hcoe ▸ hnc, ?_, ?_, ?_⟩
    · exact hlines p₀ (by simp) yz.1 (by simp) hne1
    · exact hlines p₀ (by simp) yz.2 (by simp) hne2
    · exact hlines yz.1 (by simp) yz.2 (by simp) hne3
  obtain ⟨hstar, htrans⟩ :=
    h2 η hη S V2 V3 hV2 hV3 p₀ hp₀S hp₀2 hp₀3 h23 E (Finset.filter_subset _ _) hEcard hEprop
  have hlt :=
    hN S hSN' h5 V2 V3 hV2 hV3 p₀ hp₀S hp₀2 hp₀3 h23 E (Finset.filter_subset _ _) hEprop hstar htrans
  exact hlt.not_ge hEcard

end OMA.R_Erdos101_erdos_101_R19_H2_R2
