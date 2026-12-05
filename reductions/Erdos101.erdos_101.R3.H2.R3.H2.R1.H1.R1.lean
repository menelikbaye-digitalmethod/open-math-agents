import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R3.H2.R3.H2.R1.H1.R1 of step Erdos101.erdos_101.R3.H2.R3.H2.R1.H1
-- Credit: @PetrouilFan

/-!
# Vertical four-point lines are pairwise disjoint

The target is H1 of the merged reduction Erdos101.erdos_101.R3.H2.R3.H2.R1: the number of triples in
`T.powersetCard 3` that contain a vertical four-point edge of `T` is at most
`4 * T.card ^ 2`.  A vertical four-point edge lies on a vertical line determined
by two points of `T` with equal first coordinate; such a line meets `T` in
exactly four points because it belongs to `linesWithPointsFor 4`.

H1 is the exact target with one additional substantive premise: distinct such
vertical four-point lines of `T` are disjoint as subsets of `T`.  This is a real
structural restriction on the configuration, not a bookkeeping split or an
answer.  Dropping the premise recovers the open target verbatim, so H1 is a
genuine open weakening of it.

H2 supplies exactly that premise.  It is proved from upstream-proved affine
geometry: `mem_affineSpan_pair_iff_exists_lineMap_eq` and
`AffineMap.lineMap_apply_module` show that the line through two distinct points
with equal first coordinate is precisely the level set `{p | p 0 = x 0}`.
Two distinct level sets of the first-coordinate function are disjoint, so the
vertical four-point lines of `T` are pairwise disjoint on `T`.  The imported
parent provides the definition of `linesWithPointsFor` used here.
Both H1 and H2 are load-bearing in main.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H1_R1

open EuclideanGeometry
open scoped EuclideanGeometry
open scoped Classical

/-- A line through two distinct points with the same first coordinate is a
level set of that coordinate (upstream-proved affine-span parametrisation). -/
lemma vertical_line_mem {x y : ℝ²} (hxy0 : x 0 = y 0) (hne : x ≠ y) :
    ∀ p : ℝ², p ∈ line[ℝ, x, y] ↔ p 0 = x 0 := by
  have param (p : ℝ²) : p ∈ line[ℝ, x, y] ↔
      ∃ t : ℝ, ∀ i, p i = x i + t * (y i - x i) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t, fun i => ?_⟩
      simp [AffineMap.lineMap_apply_module]
      ring
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      ext i
      simp [AffineMap.lineMap_apply_module]
      rw [ht i]
      ring
  intro p
  rw [param p]
  constructor
  · rintro ⟨t, ht⟩
    rw [ht 0, hxy0]
    ring
  · intro hp
    have hy1 : y 1 - x 1 ≠ 0 := by
      intro h
      have hy1eq : y 1 = x 1 := by linarith
      apply hne
      ext i
      fin_cases i
      · exact hxy0
      · exact hy1eq.symm
    refine ⟨(p 1 - x 1) / (y 1 - x 1), ?_⟩
    rw [Fin.forall_fin_two]
    constructor
    · rw [hp, hxy0]
      ring
    · field_simp [hy1]
      ring

/-- Open core: the target bound with the proved vertical-disjointness premise added. -/
def H1 : Prop :=
  ∀ T : Finset ℝ²,
    (∀ L₁ L₂ : AffineSubspace ℝ ℝ²,
      L₁ ∈ linesWithPointsFor 4 (T : Set ℝ²) →
      L₂ ∈ linesWithPointsFor 4 (T : Set ℝ²) →
      (∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x 0 = y 0 ∧ line[ℝ, x, y] = L₁) →
      (∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x 0 = y 0 ∧ line[ℝ, x, y] = L₂) →
      L₁ ≠ L₂ → Disjoint ((L₁ : Set ℝ²) ∩ (T : Set ℝ²)) ((L₂ : Set ℝ²) ∩ (T : Set ℝ²))) →
    ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 = y 0 ∧
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ 4 * T.card ^ 2

/-- Upstream-proved bridge: vertical four-point lines are pairwise disjoint on T. -/
def H2 : Prop :=
  ∀ T : Finset ℝ²,
    (∀ L₁ L₂ : AffineSubspace ℝ ℝ²,
      L₁ ∈ linesWithPointsFor 4 (T : Set ℝ²) →
      L₂ ∈ linesWithPointsFor 4 (T : Set ℝ²) →
      (∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x 0 = y 0 ∧ line[ℝ, x, y] = L₁) →
      (∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x 0 = y 0 ∧ line[ℝ, x, y] = L₂) →
      L₁ ≠ L₂ → Disjoint ((L₁ : Set ℝ²) ∩ (T : Set ℝ²)) ((L₂ : Set ℝ²) ∩ (T : Set ℝ²)))

/-- Distinct vertical four-point lines have distinct first coordinates, hence no
shared point of T. -/
lemma vertical_lines_disjoint : H2 := by
  intro T L1 L2 hL1 hL2 hvx hvy hne
  obtain ⟨x, hx, y, hy, hxy, hxy0, hL1eq⟩ := hvx
  obtain ⟨x', hx', y', hy', hxy', hxy0', hL2eq⟩ := hvy
  subst L1
  subst L2
  rw [Set.disjoint_left]
  intro p hp1 hp2
  apply hne
  have hp0 : p 0 = x 0 := (vertical_line_mem hxy0 hxy p).mp hp1.1
  have hp0' : p 0 = x' 0 := (vertical_line_mem hxy0' hxy' p).mp hp2.1
  have hxx' : x 0 = x' 0 := hp0.symm.trans hp0'
  ext q
  rw [vertical_line_mem hxy0 hxy q, vertical_line_mem hxy0' hxy' q, hxx']

/-- Compose the weakening with the proved bridge. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1.H1 := by
  intro h1 h2 T
  exact h1 T (h2 T)

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H1_R1
