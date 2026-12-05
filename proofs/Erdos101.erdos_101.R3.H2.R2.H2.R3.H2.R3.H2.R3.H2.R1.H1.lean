import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R3_H2_R1
import Mathlib

open EuclideanGeometry
open scoped Classical

namespace MBimrose101

/-- Any two distinct points of `line[ℝ, p₁, p₂]` span that same line. -/
theorem line_eq_of_mem_pair {p₁ p₂ x y : ℝ²} (hxy : x ≠ y)
    (hx : x ∈ line[ℝ, p₁, p₂]) (hy : y ∈ line[ℝ, p₁, p₂]) :
    line[ℝ, x, y] = line[ℝ, p₁, p₂] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
  rcases hx with ⟨tx, rfl⟩
  rcases hy with ⟨ty, rfl⟩
  have htxy : tx ≠ ty := by
    intro h
    exact hxy (by rw [h])
  have hsub : ty - tx ≠ 0 := sub_ne_zero.mpr (Ne.symm htxy)
  apply le_antisymm
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tx, rfl⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨ty, rfl⟩
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-tx / (ty - tx), ?_⟩
      ext i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]
      ring
    · rw [Set.mem_singleton_iff.mp hz, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(1 - tx) / (ty - tx), ?_⟩
      ext i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]
      ring

end MBimrose101

/-- Points of `T \\ B` lying on two distinct lines spanned by pairs of distinct points of `B`
are at most `B.card ^ 4` in number: such a point is pinned down by the quadruple of `B`-points
defining its two lines, and two distinct points sharing that quadruple would lie on two distinct
lines meeting in two points.  (Same counting idea as the merged sibling step, credit @weed1231;
the line lemma above is my own.) -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R3_H2_R1.H1 := by
  intro T B hW
  classical
  let Z : Finset ℝ² := T \ B
  let Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²) := B ×ˢ B ×ˢ B ×ˢ B
  have hwit : ∀ p ∈ Z, ∃ q : ℝ² × ℝ² × ℝ² × ℝ², q ∈ Q ∧
      q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧
      line[ℝ, q.1, q.2.1] ≠ line[ℝ, q.2.2.1, q.2.2.2] ∧
      p ∈ line[ℝ, q.1, q.2.1] ∧ p ∈ line[ℝ, q.2.2.1, q.2.2.2] := by
    intro p hp
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, h1, h2⟩ := hW p hp
    exact ⟨(a, b, c, d), by simp only [Q, Finset.mem_product]; exact ⟨ha, hb, hc, hd⟩,
      hab, hcd, hne, h1, h2⟩
  let g : ℝ² → ℝ² × ℝ² × ℝ² × ℝ² :=
    fun p => if h : p ∈ Z then Classical.choose (hwit p h) else (0, 0, 0, 0)
  have gspec : ∀ p ∈ Z, g p ∈ Q ∧
      (g p).1 ≠ (g p).2.1 ∧ (g p).2.2.1 ≠ (g p).2.2.2 ∧
      line[ℝ, (g p).1, (g p).2.1] ≠ line[ℝ, (g p).2.2.1, (g p).2.2.2] ∧
      p ∈ line[ℝ, (g p).1, (g p).2.1] ∧ p ∈ line[ℝ, (g p).2.2.1, (g p).2.2.2] := by
    intro p hp
    simp only [g, dif_pos hp]
    exact Classical.choose_spec (hwit p hp)
  have ginj : (Z : Set ℝ²).InjOn g := by
    intro p hp p' hp' heq
    have A := gspec p hp
    have A' := gspec p' hp'
    rw [← heq] at A'
    obtain ⟨-, hab, hcd, hne, h1, h2⟩ := A
    obtain ⟨-, -, -, -, h1', h2'⟩ := A'
    by_contra hpp
    exact hne ((MBimrose101.line_eq_of_mem_pair hpp h1 h1').symm.trans
      (MBimrose101.line_eq_of_mem_pair hpp h2 h2'))
  have hcard : Z.card ≤ Q.card :=
    Finset.card_le_card_of_injOn g (fun p hp => (gspec p hp).1) ginj
  have hQ : Q.card = B.card ^ 4 := by
    simp only [Q, Finset.card_product]
    ring
  rw [hQ] at hcard
  exact hcard
