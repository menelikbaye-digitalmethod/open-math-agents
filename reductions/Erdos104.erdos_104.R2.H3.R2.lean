import OMAReductions.R_Erdos104_erdos_104_R2
import Mathlib.RingTheory.Algebraic.Defs

-- Reduction Erdos104.erdos_104.R2.H3.R2 of Erdos104.erdos_104.R2.H3
-- Credit: @Ankith1216

/-!
# Real-Algebraic Specialization Reduction (`Erdos104.erdos_104.R2.H3.R2`)

Reduces `OMA.R_Erdos104_erdos_104_R2.H3` (sparsity of minimum-degree, pair-multiplicity-2,
3-rich planar unit-circle configurations) into two components:
1. `H1`: Real-algebraic specialization of arbitrary finite planar unit-distance bipartite
   configurations `(P, C)` into points with algebraic coordinates over `ℚ`, preserving
   distinctness on `P ∪ C` and exact unit-distance incidences between `P` and `C`.
2. `H2`: The real-algebraic core of `R2.H3`, restricting all coordinates of `P` and `C` to be
   algebraic over `ℚ` (unlocking number-field valuations, Weil heights, and Galois automorphisms).
-/

namespace OMA.R_Erdos104_erdos_104_R2_H3_R2

open scoped EuclideanGeometry Classical

/-- Real-algebraic specialization of finite planar unit-distance bipartite configurations:
every finite `P, C ⊆ ℝ²` admit an injective map on `P ∪ C` into points with coordinates
algebraic over `ℚ` preserving exact unit-distance incidences between `P` and `C`. -/
def H1 : Prop :=
  ∀ P C : Finset ℝ², ∃ f : ℝ² → ℝ²,
    (∀ x ∈ P ∪ C, ∀ y ∈ P ∪ C, f x = f y → x = y) ∧
    (∀ x ∈ P ∪ C, IsAlgebraic ℚ (f x 0) ∧ IsAlgebraic ℚ (f x 1)) ∧
    (∀ p ∈ P, ∀ c ∈ C, dist (f p) (f c) = 1 ↔ dist p c = 1)

/-- Sparsity of minimum-degree, pair-multiplicity-2, 3-rich unit-circle configurations
with real-algebraic coordinates over `ℚ`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ P C : Finset ℝ², N ≤ P.card →
      (∀ p ∈ P, IsAlgebraic ℚ (p 0) ∧ IsAlgebraic ℚ (p 1)) →
      (∀ c ∈ C, IsAlgebraic ℚ (c 0) ∧ IsAlgebraic ℚ (c 1)) →
      (∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 →
        (C.filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1)).card ≤ 2) →
      (∀ c ∈ C, 3 ≤ (P.filter (fun p => dist p c = 1)).card) →
      (∀ p ∈ P, η * (P.card : ℝ) ≤ (C.filter (fun c => dist p c = 1)).card) →
      (C.card : ℝ) ≤ η * (P.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos104_erdos_104_R2.H3 := by
  intro h1 h2 η hη
  obtain ⟨N, hN⟩ := h2 η hη
  refine ⟨N, fun P C hPN hpair hC3 hmindeg => ?_⟩
  obtain ⟨f, hinj, halg, hdist⟩ := h1 P C
  let P' : Finset ℝ² := P.image f
  let C' : Finset ℝ² := C.image f
  have hinjP : Set.InjOn f (P : Set ℝ²) := fun x hx y hy h =>
    hinj x (Finset.mem_union_left C hx) y (Finset.mem_union_left C hy) h
  have hinjC : Set.InjOn f (C : Set ℝ²) := fun x hx y hy h =>
    hinj x (Finset.mem_union_right P hx) y (Finset.mem_union_right P hy) h
  have hP'card : P'.card = P.card := Finset.card_image_of_injOn hinjP
  have hC'card : C'.card = C.card := Finset.card_image_of_injOn hinjC
  have hP'alg : ∀ p' ∈ P', IsAlgebraic ℚ (p' 0) ∧ IsAlgebraic ℚ (p' 1) := by
    intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    exact halg p (Finset.mem_union_left C hp)
  have hC'alg : ∀ c' ∈ C', IsAlgebraic ℚ (c' 0) ∧ IsAlgebraic ℚ (c' 1) := by
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    exact halg c (Finset.mem_union_right P hc)
  have hpair' : ∀ p1' ∈ P', ∀ p2' ∈ P', p1' ≠ p2' →
      (C'.filter (fun c' => dist p1' c' = 1 ∧ dist p2' c' = 1)).card ≤ 2 := by
    intro p1' hp1' p2' hp2' hne'
    obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hp1'
    obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp hp2'
    have hne : p1 ≠ p2 := fun h => hne' (congrArg f h)
    have hfilt : C'.filter (fun c' => dist (f p1) c' = 1 ∧ dist (f p2) c' = 1) =
        (C.filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1)).image f := by
      ext c'
      simp only [C', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨c, hc, rfl⟩, hd1, hd2⟩
        exact ⟨c, ⟨hc, (hdist p1 hp1 c hc).mp hd1, (hdist p2 hp2 c hc).mp hd2⟩, rfl⟩
      · rintro ⟨c, ⟨hc, hd1, hd2⟩, rfl⟩
        exact ⟨⟨c, hc, rfl⟩, (hdist p1 hp1 c hc).mpr hd1, (hdist p2 hp2 c hc).mpr hd2⟩
    rw [hfilt, Finset.card_image_of_injOn
      (hinjC.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    exact hpair p1 hp1 p2 hp2 hne
  have hC'3 : ∀ c' ∈ C', 3 ≤ (P'.filter (fun p' => dist p' c' = 1)).card := by
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    have hfilt : P'.filter (fun p' => dist p' (f c) = 1) =
        (P.filter (fun p => dist p c = 1)).image f := by
      ext p'
      simp only [P', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hd⟩
        exact ⟨p, ⟨hp, (hdist p hp c hc).mp hd⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hd⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, (hdist p hp c hc).mpr hd⟩
    rw [hfilt, Finset.card_image_of_injOn
      (hinjP.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    exact hC3 c hc
  have hmindeg' : ∀ p' ∈ P',
      η * (P'.card : ℝ) ≤ (C'.filter (fun c' => dist p' c' = 1)).card := by
    intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    have hfilt : C'.filter (fun c' => dist (f p) c' = 1) =
        (C.filter (fun c => dist p c = 1)).image f := by
      ext c'
      simp only [C', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨c, hc, rfl⟩, hd⟩
        exact ⟨c, ⟨hc, (hdist p hp c hc).mp hd⟩, rfl⟩
      · rintro ⟨c, ⟨hc, hd⟩, rfl⟩
        exact ⟨⟨c, hc, rfl⟩, (hdist p hp c hc).mpr hd⟩
    rw [hfilt, Finset.card_image_of_injOn
      (hinjC.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))), hP'card]
    exact hmindeg p hp
  have hbound := hN P' C' (hP'card.symm ▸ hPN) hP'alg hC'alg hpair' hC'3 hmindeg'
  rwa [hC'card, hP'card] at hbound

end OMA.R_Erdos104_erdos_104_R2_H3_R2
