import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R1
import Mathlib

/-!
# Erdős 101: a popular third coordinate (Cauchy–Schwarz averaging)

In the bipartite graph on `X × X` whose edges are `(e.1, e.2.2)` for `e ∈ W`, some vertex
in the second part (a "third coordinate") is adjacent to a set `U ⊆ W` of at least the square
of the edge density times `|X|²` triples.

The proof is the usual degree averaging: writing `d x` for the number of `e ∈ W` with first
coordinate `x`, injectivity on `(e.1, e.2.2)` makes the third coordinates in each fibre
distinct, so the number of adjacent vertex pairs is `∑ x, d x ^ 2`.  Double counting that
number by second coordinate gives `∑ z, |U z| = ∑ x, d x ^ 2`, Cauchy–Schwarz gives
`(∑ d x)² ≤ |X| ∑ d x ^ 2`, and a maximal `U z` absorbs the second factor `|X|`.
-/

open Finset
open scoped Classical

namespace Erdos101PopularThird

/-- Averaging over the third coordinate: some `z` lies in at least the average number of
incident first-coordinate fibres, and the triples carrying those fibres form the required `U`. -/
lemma popular_third_coordinate {X : Type} [Fintype X] [Nonempty X]
    (W : Finset (X × X × X))
    (hi : (W : Set (X × X × X)).InjOn (fun e => (e.1, e.2.2))) :
    ∃ z : X, ∃ U ⊆ W, W.card ^ 2 ≤ U.card * (Fintype.card X) ^ 2 ∧
      ∀ e ∈ U, ∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z := by
  classical
  -- Fibre of `W` over a first coordinate, and the third coordinates occurring in it.
  let D (x : X) := W.filter (fun e => e.1 = x)
  let F (x : X) := (D x).image (fun e => e.2.2)
  -- Injectivity makes the third-coordinate map injective on each fibre.
  have cardF (x : X) : (F x).card = (D x).card := by
    apply Finset.card_image_of_injOn
    intro e he f hf h
    exact hi (mem_filter.mp he).1 (mem_filter.mp hf).1
      (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) h)
  -- Triples whose first coordinate is adjacent to `z` in the bipartite graph.
  let U (z : X) := W.filter (fun e => z ∈ F e.1)
  -- Cardinality of `U z` as a sum over first coordinates.
  have row (z : X) : (U z).card = ∑ x : X, if z ∈ F x then (D x).card else 0 := by
    rw [card_eq_sum_card_fiberwise (t := (univ : Finset X)) (f := Prod.fst)
      (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro x _
    by_cases h : z ∈ F x
    · rw [if_pos h]
      congr 1
      ext e
      simp [U, D, and_assoc]
      aesop
    · rw [if_neg h, card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      exact h ((mem_filter.mp he).2 ▸ (mem_filter.mp (mem_filter.mp he).1).2)
  -- Double counting: the adjacent vertex pairs, counted by second coordinate.
  have mass : ∑ z : X, (U z).card = ∑ x : X, (D x).card ^ 2 := by
    simp_rw [row]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp [cardF, sq]
  have total : W.card = ∑ x : X, (D x).card :=
    card_eq_sum_card_fiberwise (t := (univ : Finset X)) (f := Prod.fst) (fun _ _ => mem_univ _)
  -- A second coordinate of maximal degree.
  obtain ⟨z, _, hz⟩ := exists_max_image (univ : Finset X) (fun z => (U z).card) univ_nonempty
  refine ⟨z, U z, filter_subset .., ?_, ?_⟩
  · have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset X) (fun _ => (1 : ℕ)) (fun x => (D x).card)
    simp only [one_mul, one_pow, sum_const, card_univ, smul_eq_mul, mul_one] at cs
    rw [← total, ← mass] at cs
    have bound : (∑ t : X, (U t).card) ≤ Fintype.card X * (U z).card := by
      simpa using sum_le_sum (fun t (ht : t ∈ (univ : Finset X)) => hz t ht)
    exact cs.trans (by nlinarith [Nat.mul_le_mul_left (Fintype.card X) bound])
  · intro e he
    obtain ⟨p, hp, hp2⟩ := mem_image.mp (mem_filter.mp he).2
    exact ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2, hp2⟩

end Erdos101PopularThird

open Erdos101PopularThird

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R1.H2 := by
  intro X _ _ W hi
  exact popular_third_coordinate W hi
