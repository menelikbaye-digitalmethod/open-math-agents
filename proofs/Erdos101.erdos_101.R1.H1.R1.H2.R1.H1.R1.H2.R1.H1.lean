import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
# At most one vertical four-point line through a point

A vertical affine line in the plane is determined by its fixed first coordinate.
Hence two vertical four-point lines through the same point have the same first
coordinate and coincide.
-/

open EuclideanGeometry
open scoped Classical

namespace Erdos101CrossVertical

lemma vertical_line_eq {p q : ℝ²} (hpq : p ≠ q) (h0 : p 0 = q 0) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z 0 = p 0} := by
  have h1 : p 1 ≠ q 1 := by
    intro h1eq
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact h1eq
  ext z
  constructor
  · intro hz
    have hmem : z -ᵥ p ∈ vectorSpan ℝ ({p, q} : Set ℝ²) := by
      rw [← direction_affineSpan ℝ ({p, q} : Set ℝ²)]
      exact AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)
    rw [vectorSpan_pair ℝ p q] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have hzp : z = t • (p -ᵥ q) +ᵥ p := by rw [ht, vsub_vadd]
    rw [hzp]
    change (t • (p -ᵥ q) +ᵥ p) 0 = p 0
    simp [h0]
  · intro hz
    change z 0 = p 0 at hz
    let t : ℝ := (z 1 - p 1) / (q 1 - p 1)
    have hline : t • (q -ᵥ p) +ᵥ p = z := by
      ext i
      fin_cases i
      · simp [h0, hz]
      · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.sub_apply]
        have hsub : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr h1.symm
        dsimp [t]
        field_simp
        ring
    rw [← hline]
    exact AffineSubspace.smul_vsub_vadd_mem line[ℝ, p, q] t
      (right_mem_affineSpan_pair ℝ p q) (left_mem_affineSpan_pair ℝ p q)
      (left_mem_affineSpan_pair ℝ p q)

end Erdos101CrossVertical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro S p A hA
  have fiber (L) (h : L ∈ A)
      (hv : ∃ x ∈ S, ∃ y ∈ S, x ∈ L ∧ y ∈ L ∧ x ≠ y ∧ x 0 = y 0) :
      (L : Set ℝ²) = {q : ℝ² | q 0 = p 0} := by
    obtain ⟨x, _, y, _, hx, hy, hxy, h0⟩ := hv
    obtain ⟨hpL, ⟨a, _, b, _, _, rfl⟩, _⟩ := hA L h
    have he := affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy
    have hset := Erdos101CrossVertical.vertical_line_eq hxy h0
    rw [he] at hset
    change p ∈ (line[ℝ, a, b] : Set ℝ²) at hpL
    rw [hset] at hpL
    rw [hset, show p 0 = x 0 from hpL]
  apply Finset.card_le_one_iff.mpr
  intro L M hL hM
  obtain ⟨lA, lv⟩ := Finset.mem_filter.mp hL
  obtain ⟨mA, mv⟩ := Finset.mem_filter.mp hM
  exact SetLike.coe_injective ((fiber L lA lv).trans (fiber M mA mv).symm)
