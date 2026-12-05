/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3
import Mathlib

/-!
# A three-partite collinear-triple degree bound
(`Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R3.H2`)

Three pairwise disjoint finite point sets `W1`, `W2`, `W3` and a family `T` of triples
`e = (e.1, e.2.1, e.2.2)` with `e.1 ∈ W1`, `e.2.1 ∈ W2`, `e.2.2 ∈ W3` and `e.2.2` on the line through
`e.1` and `e.2.1`, with the property that `e ↦ line(e.1, e.2.1)` is injective on `T`. Then, for any
middle point `q ∈ W2`, the number of triples of `T` whose middle point is `q` is at most `W1.card`
and at most `W3.card`.

Both bounds are injections, and the second one uses the geometry: two of these triples with the same
`q` lie on *distinct* lines through `q`; since the three point sets are pairwise disjoint those lines
meet only in `q`, so the third points `e.2.2` are pairwise distinct.
-/

open EuclideanGeometry
open scoped Classical

namespace MBimrose101

/-- Any two distinct points of the line through `p₁` and `p₂` span that same line. -/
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

/-- Version with the two lines swapped. -/
theorem line_eq_of_mem_pair' {p₁ p₂ x y : ℝ²} (hxy : x ≠ y)
    (hx : x ∈ line[ℝ, p₁, p₂]) (hy : y ∈ line[ℝ, p₁, p₂]) :
    line[ℝ, p₁, p₂] = line[ℝ, x, y] :=
  (line_eq_of_mem_pair hxy hx hy).symm

end MBimrose101

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3.H2 := by
  intro W1 W2 W3 h12 h13 h23 T hT hinj q hq
  classical
  set Fq : Finset (ℝ² × ℝ² × ℝ²) := T.filter (fun e => e.2.1 = q) with hFq
  -- Membership package for a triple of the filtered family.
  have hmem : ∀ e ∈ Fq, e ∈ T ∧ e.1 ∈ W1 ∧ e.2.1 = q ∧ e.2.2 ∈ W3 ∧
      e.2.2 ∈ line[ℝ, e.1, e.2.1] := by
    intro e he
    rw [hFq, Finset.mem_filter] at he
    obtain ⟨heT, heq⟩ := he
    obtain ⟨h1, h2, h3, h4⟩ := hT e heT
    exact ⟨heT, h1, heq, h3, h4⟩
  -- Two triples with the same middle point and the same first point coincide.
  have hinj1 : Set.InjOn (fun e : ℝ² × ℝ² × ℝ² => e.1) (Fq : Set (ℝ² × ℝ² × ℝ²)) := by
    intro e he e' he' h1
    obtain ⟨heT, -, heq, -, -⟩ := hmem e he
    obtain ⟨he'T, -, he'q, -, -⟩ := hmem e' he'
    have hline : line[ℝ, e.1, e.2.1] = line[ℝ, e'.1, e'.2.1] := by
      rw [heq, he'q]
      exact congrArg (fun z : ℝ² => line[ℝ, z, q]) h1
    exact hinj heT he'T hline
  constructor
  · -- `#(Fq) ≤ W1.card`
    refine Finset.card_le_card_of_injOn (fun e : ℝ² × ℝ² × ℝ² => e.1) ?_ hinj1
    intro e he
    exact (hmem e he).2.1
  · -- `#(Fq) ≤ W3.card`
    have hinj3 : Set.InjOn (fun e : ℝ² × ℝ² × ℝ² => e.2.2) (Fq : Set (ℝ² × ℝ² × ℝ²)) := by
      intro e he e' he' h3
      obtain ⟨heT, -, heq, he3, hel⟩ := hmem e he
      obtain ⟨he'T, -, he'q, he'3, he'l⟩ := hmem e' he'
      have hzq : e.2.2 ≠ q := by
        intro h
        exact (Finset.disjoint_left.mp h23) hq (h ▸ he3)
      have hzq' : e'.2.2 ≠ q := by
        intro h
        exact (Finset.disjoint_left.mp h23) hq (h ▸ he'3)
      have hqL : q ∈ line[ℝ, e.1, e.2.1] := by
        rw [heq]
        exact right_mem_affineSpan_pair ℝ e.1 q
      have hqL' : q ∈ line[ℝ, e'.1, e'.2.1] := by
        rw [he'q]
        exact right_mem_affineSpan_pair ℝ e'.1 q
      have hline : line[ℝ, e.1, e.2.1] = line[ℝ, e'.1, e'.2.1] := by
        have hA : line[ℝ, e.1, e.2.1] = line[ℝ, e.2.2, q] :=
          MBimrose101.line_eq_of_mem_pair' (p₁ := e.1) (p₂ := e.2.1) (x := e.2.2) (y := q)
            hzq hel hqL
        have hB : line[ℝ, e.2.2, q] = line[ℝ, e'.1, e'.2.1] := by
          rw [show e.2.2 = e'.2.2 from h3]
          exact (MBimrose101.line_eq_of_mem_pair' (p₁ := e'.1) (p₂ := e'.2.1) (x := e'.2.2)
            (y := q) hzq' he'l hqL').symm
        exact hA.trans hB
      exact hinj heT he'T hline
    refine Finset.card_le_card_of_injOn (fun e : ℝ² × ℝ² × ℝ² => e.2.2) ?_ hinj3
    intro e he
    exact (hmem e he).2.2.2.1
