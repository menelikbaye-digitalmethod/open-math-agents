import OMAReductions.R_Erdos101_erdos_101_R36
import Mathlib

-- READY step Erdos101.erdos_101.R36.H1 | PR 110899 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3d101

open EuclideanGeometry


lemma mem_line_coord {p x y : ℝ²} (h : p ∈ line[ℝ, x, y]) :
    ∃ s : ℝ, p 0 = x 0 + s * (y 0 - x 0) ∧ p 1 = x 1 + s * (y 1 - x 1) := by
  obtain ⟨s, hs⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 h
  subst hs
  refine ⟨s, ?_, ?_⟩ <;> simp [AffineMap.lineMap_apply] <;> ring

lemma par_mem (o a b : ℝ²) (ha : a ≠ o)
    (hD : (a 0 - o 0) * (b 1 - o 1) - (b 0 - o 0) * (a 1 - o 1) = 0) :
    b ∈ line[ℝ, o, a] := by
  have hn : (a 0 - o 0) ^ 2 + (a 1 - o 1) ^ 2 ≠ 0 := by
    intro h0
    apply ha
    have h1 : a 0 - o 0 = 0 := by nlinarith [sq_nonneg (a 0 - o 0), sq_nonneg (a 1 - o 1)]
    have h2 : a 1 - o 1 = 0 := by nlinarith [sq_nonneg (a 0 - o 0), sq_nonneg (a 1 - o 1)]
    ext i
    fin_cases i
    · simp; linarith
    · simp; linarith
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨((a 0 - o 0) * (b 0 - o 0) + (a 1 - o 1) * (b 1 - o 1)) /
    ((a 0 - o 0) ^ 2 + (a 1 - o 1) ^ 2), ?_⟩
  ext i
  fin_cases i
  · simp [AffineMap.lineMap_apply]
    field_simp
    linear_combination (a 1 - o 1) * hD
  · simp [AffineMap.lineMap_apply]
    field_simp
    linear_combination (-(a 0 - o 0)) * hD

lemma cross_ne (o a b : ℝ²) (ha : a ≠ o) (hb : b ≠ o)
    (h : line[ℝ, o, a] ≠ line[ℝ, o, b]) :
    (a 0 - o 0) * (b 1 - o 1) - (b 0 - o 0) * (a 1 - o 1) ≠ 0 := by
  intro hD
  apply h
  have h1 : b ∈ line[ℝ, o, a] := par_mem o a b ha hD
  have h2 : a ∈ line[ℝ, o, b] := par_mem o b a hb (by linarith)
  apply le_antisymm
  · exact affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ o b) h2
  · exact affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ o a) h1

lemma pair_real (ox oy a1x a1y a2x a2y t1 t2 s r q0 q1 : ℝ)
    (D : (a1x - ox) * (a2y - oy) - (a2x - ox) * (a1y - oy) ≠ 0) (ht1 : t1 ≠ 1)
    (hq0 : q0 = a1x + s * (a2x - a1x)) (hq1 : q1 = a1y + s * (a2y - a1y))
    (hq0' : q0 = (ox + t1 * (a1x - ox)) +
      r * ((ox + t2 * (a2x - ox)) - (ox + t1 * (a1x - ox))))
    (hq1' : q1 = (oy + t1 * (a1y - oy)) +
      r * ((oy + t2 * (a2y - oy)) - (oy + t1 * (a1y - oy)))) :
    t1 ≠ t2 ∧
    (q0 - ox) * (t1 - t2) = t1 * (1 - t2) * (a1x - ox) - t2 * (1 - t1) * (a2x - ox) ∧
    (q1 - oy) * (t1 - t2) = t1 * (1 - t2) * (a1y - oy) - t2 * (1 - t1) * (a2y - oy) := by
  have e0 : (1 - s - (1 - r) * t1) * (a1x - ox) + (s - r * t2) * (a2x - ox) = 0 := by
    linear_combination hq0' - hq0
  have e1 : (1 - s - (1 - r) * t1) * (a1y - oy) + (s - r * t2) * (a2y - oy) = 0 := by
    linear_combination hq1' - hq1
  have hα : 1 - s - (1 - r) * t1 = 0 := by
    have : (1 - s - (1 - r) * t1) * ((a1x - ox) * (a2y - oy) - (a2x - ox) * (a1y - oy)) = 0 := by
      linear_combination (a2y - oy) * e0 - (a2x - ox) * e1
    exact (mul_eq_zero.1 this).resolve_right D
  have hβ : s - r * t2 = 0 := by
    have : (s - r * t2) * ((a1x - ox) * (a2y - oy) - (a2x - ox) * (a1y - oy)) = 0 := by
      linear_combination (a1x - ox) * e1 - (a1y - oy) * e0
    exact (mul_eq_zero.1 this).resolve_right D
  have hR : r * (t1 - t2) = t1 - 1 := by linear_combination hα + hβ
  have hne : t1 ≠ t2 := by
    intro h
    apply ht1
    have h0 : t1 - 1 = 0 := by rw [← hR, h]; ring
    linarith
  refine ⟨hne, ?_, ?_⟩
  · have : q0 - ox = (1 - s) * (a1x - ox) + s * (a2x - ox) := by linear_combination hq0
    rw [this]
    linear_combination ((a1x - ox) * (t1 - t2)) * hα + ((a2x - ox) * (t1 - t2)) * hβ
      + (-(a1x - ox) * t1 + (a2x - ox) * t2) * hR
  · have : q1 - oy = (1 - s) * (a1y - oy) + s * (a2y - oy) := by linear_combination hq1
    rw [this]
    linear_combination ((a1y - oy) * (t1 - t2)) * hα + ((a2y - oy) * (t1 - t2)) * hβ
      + (-(a1y - oy) * t1 + (a2y - oy) * t2) * hR

lemma pair_pt (o a1 a2 b1 b2 q : ℝ²) (t1 t2 : ℝ)
    (D : (a1 0 - o 0) * (a2 1 - o 1) - (a2 0 - o 0) * (a1 1 - o 1) ≠ 0) (ht1 : t1 ≠ 1)
    (hb10 : b1 0 = o 0 + t1 * (a1 0 - o 0)) (hb11 : b1 1 = o 1 + t1 * (a1 1 - o 1))
    (hb20 : b2 0 = o 0 + t2 * (a2 0 - o 0)) (hb21 : b2 1 = o 1 + t2 * (a2 1 - o 1))
    (hq : q ∈ line[ℝ, a1, a2]) (hq' : q ∈ line[ℝ, b1, b2]) :
    t1 ≠ t2 ∧
    (q 0 - o 0) * (t1 - t2) = t1 * (1 - t2) * (a1 0 - o 0) - t2 * (1 - t1) * (a2 0 - o 0) ∧
    (q 1 - o 1) * (t1 - t2) = t1 * (1 - t2) * (a1 1 - o 1) - t2 * (1 - t1) * (a2 1 - o 1) := by
  obtain ⟨s, hs0, hs1⟩ := mem_line_coord hq
  obtain ⟨r, hr0, hr1⟩ := mem_line_coord hq'
  rw [hb10, hb20] at hr0
  rw [hb11, hb21] at hr1
  exact pair_real (o 0) (o 1) (a1 0) (a1 1) (a2 0) (a2 1) t1 t2 s r (q 0) (q 1) D ht1
    hs0 hs1 hr0 hr1

lemma coords_of_mem {o a b : ℝ²} (hb : b ∈ line[ℝ, o, a]) (hab : a ≠ b) :
    ∃ t : ℝ, t ≠ 1 ∧ b 0 = o 0 + t * (a 0 - o 0) ∧ b 1 = o 1 + t * (a 1 - o 1) := by
  obtain ⟨t, h0, h1⟩ := mem_line_coord hb
  refine ⟨t, ?_, h0, h1⟩
  intro ht
  apply hab
  subst ht
  ext i
  fin_cases i
  · simp; linarith
  · simp; linarith

theorem desargues : ∀ (o a₁ a₂ a₃ b₁ b₂ b₃ q₁₂ q₁₃ q₂₃ : ℝ²),
    a₁ ≠ o → a₂ ≠ o → a₃ ≠ o →
    b₁ ≠ o → b₂ ≠ o → b₃ ≠ o →
    a₁ ≠ b₁ → a₂ ≠ b₂ → a₃ ≠ b₃ →
    b₁ ∈ line[ℝ, o, a₁] → b₂ ∈ line[ℝ, o, a₂] → b₃ ∈ line[ℝ, o, a₃] →
    line[ℝ, o, a₁] ≠ line[ℝ, o, a₂] →
    line[ℝ, o, a₁] ≠ line[ℝ, o, a₃] →
    line[ℝ, o, a₂] ≠ line[ℝ, o, a₃] →
    q₁₂ ∈ line[ℝ, a₁, a₂] → q₁₂ ∈ line[ℝ, b₁, b₂] →
    q₁₃ ∈ line[ℝ, a₁, a₃] → q₁₃ ∈ line[ℝ, b₁, b₃] →
    q₂₃ ∈ line[ℝ, a₂, a₃] → q₂₃ ∈ line[ℝ, b₂, b₃] →
    Collinear ℝ ({q₁₂, q₁₃, q₂₃} : Set ℝ²) := by
  intro o a₁ a₂ a₃ b₁ b₂ b₃ q₁₂ q₁₃ q₂₃ ha1 ha2 ha3 hb1 hb2 hb3 hab1 hab2 hab3
    hm1 hm2 hm3 hl12 hl13 hl23 h12a h12b h13a h13b h23a h23b
  obtain ⟨t1, ht1, hb10, hb11⟩ := coords_of_mem hm1 hab1
  obtain ⟨t2, ht2, hb20, hb21⟩ := coords_of_mem hm2 hab2
  obtain ⟨t3, ht3, hb30, hb31⟩ := coords_of_mem hm3 hab3
  have D12 := cross_ne o a₁ a₂ ha1 ha2 hl12
  have D13 := cross_ne o a₁ a₃ ha1 ha3 hl13
  have D23 := cross_ne o a₂ a₃ ha2 ha3 hl23
  obtain ⟨n12, e120, e121⟩ := pair_pt o a₁ a₂ b₁ b₂ q₁₂ t1 t2 D12 ht1 hb10 hb11 hb20 hb21 h12a h12b
  obtain ⟨n13, e130, e131⟩ := pair_pt o a₁ a₃ b₁ b₃ q₁₃ t1 t3 D13 ht1 hb10 hb11 hb30 hb31 h13a h13b
  obtain ⟨n23, e230, e231⟩ := pair_pt o a₂ a₃ b₂ b₃ q₂₃ t2 t3 D23 ht2 hb20 hb21 hb30 hb31 h23a h23b
  have d12 : t1 - t2 ≠ 0 := sub_ne_zero.2 n12
  have d13 : t1 - t3 ≠ 0 := sub_ne_zero.2 n13
  have d23 : t2 - t3 ≠ 0 := sub_ne_zero.2 n23
  have u1 : 1 - t1 ≠ 0 := sub_ne_zero.2 (Ne.symm ht1)
  have u2 : 1 - t2 ≠ 0 := sub_ne_zero.2 (Ne.symm ht2)
  have u3 : 1 - t3 ≠ 0 := sub_ne_zero.2 (Ne.symm ht3)
  have c12 : (t1 - t2) * (1 - t3) ≠ 0 := mul_ne_zero d12 u3
  have x120 : q₁₂ 0 = o 0 + (t1 * (1 - t2) * (a₁ 0 - o 0) - t2 * (1 - t1) * (a₂ 0 - o 0)) / (t1 - t2) := by
    field_simp; linear_combination e120
  have x121 : q₁₂ 1 = o 1 + (t1 * (1 - t2) * (a₁ 1 - o 1) - t2 * (1 - t1) * (a₂ 1 - o 1)) / (t1 - t2) := by
    field_simp; linear_combination e121
  have x130 : q₁₃ 0 = o 0 + (t1 * (1 - t3) * (a₁ 0 - o 0) - t3 * (1 - t1) * (a₃ 0 - o 0)) / (t1 - t3) := by
    field_simp; linear_combination e130
  have x131 : q₁₃ 1 = o 1 + (t1 * (1 - t3) * (a₁ 1 - o 1) - t3 * (1 - t1) * (a₃ 1 - o 1)) / (t1 - t3) := by
    field_simp; linear_combination e131
  have x230 : q₂₃ 0 = o 0 + (t2 * (1 - t3) * (a₂ 0 - o 0) - t3 * (1 - t2) * (a₃ 0 - o 0)) / (t2 - t3) := by
    field_simp; linear_combination e230
  have x231 : q₂₃ 1 = o 1 + (t2 * (1 - t3) * (a₂ 1 - o 1) - t3 * (1 - t2) * (a₃ 1 - o 1)) / (t2 - t3) := by
    field_simp; linear_combination e231
  have hmem : q₁₂ ∈ line[ℝ, q₁₃, q₂₃] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨-((t2 - t3) * (1 - t1)) / ((t1 - t2) * (1 - t3)), ?_⟩
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply]
      rw [x120, x130, x230]
      field_simp
      ring
    · simp [AffineMap.lineMap_apply]
      rw [x121, x131, x231]
      field_simp
      ring
  exact collinear_insert_of_mem_affineSpan_pair hmem


lemma line_eq_of_mem {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {o a : ℝ²}
    (ho : o ∈ L) (ha : a ∈ L) (hne : a ≠ o) : line[ℝ, o, a] = L := by
  obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ho ha (Ne.symm hne)

theorem H1 : OMA.R_Erdos101_erdos_101_R36.H1 := by
  refine ⟨desargues, ?_⟩
  intro S o L₁ L₂ L₃ hL₁ hL₂ hL₃ h12 h13 h23 ho₁ ho₂ ho₃ a₁ a₂ a₃ b₁ b₂ b₃ q₁₂ q₁₃ q₂₃
    ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ ha₁o hb₁o ha₂o hb₂o ha₃o hb₃o hab₁ hab₂ hab₃
    hq12a hq12b hq13a hq13b hq23a hq23b
  have e₁ := line_eq_of_mem hL₁ ho₁ ha₁ ha₁o
  have e₂ := line_eq_of_mem hL₂ ho₂ ha₂ ha₂o
  have e₃ := line_eq_of_mem hL₃ ho₃ ha₃ ha₃o
  refine desargues o a₁ a₂ a₃ b₁ b₂ b₃ q₁₂ q₁₃ q₂₃ ha₁o ha₂o ha₃o hb₁o hb₂o hb₃o hab₁ hab₂ hab₃
    ?_ ?_ ?_ ?_ ?_ ?_ hq12a hq12b hq13a hq13b hq23a hq23b
  · rw [e₁]; exact hb₁
  · rw [e₂]; exact hb₂
  · rw [e₃]; exact hb₃
  · rw [e₁, e₂]; exact h12
  · rw [e₁, e₃]; exact h13
  · rw [e₂, e₃]; exact h23

end LB3d101

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R36.H1 := LB3d101.H1
