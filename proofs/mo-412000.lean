import OMAStatements.S_mo_412000
import Mathlib

open OMA.S_mo_412000

theorem aux2 (n x y : ℕ) (hxy : x < y) (hcov : Covers {x, y} n) (hn : 6 < n) : False := by
  have key : (Finset.Icc 1 n).image (Nat.cast : ℕ → ℤ) ⊆
      ({(x : ℤ), (y : ℤ), 2 * (x : ℤ), 2 * (y : ℤ), (x : ℤ) + y, (y : ℤ) - x} : Finset ℤ) := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨u, hu, v, hv, l1, hl1, l2, hl2, e⟩ := hcov b hb
    simp only [Finset.mem_Icc] at hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hl1 hl2 ⊢
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hl1 with rfl | rfl | rfl <;>
      rcases hl2 with rfl | rfl | rfl <;> omega
  have c1 := Finset.card_le_card key
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc] at c1
  have c2 := Finset.card_le_six (a := (x : ℤ)) (b := (y : ℤ)) (c := 2 * (x : ℤ)) (d := 2 * (y : ℤ))
    (e := (x : ℤ) + y) (f := (y : ℤ) - x)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_412000.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨{1}, by decide, rfl, by unfold Covers; decide⟩
  · rintro n ⟨A, hA, hc, hcov⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    by_contra hn
    push_neg at hn
    obtain ⟨x, hx, y, hy, l1, hl1, l2, hl2, e1⟩ := hcov 1 (by simp; omega)
    obtain ⟨x', hx', y', hy', m1, hm1, m2, hm2, e3⟩ := hcov 3 (by simp; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hx' hy' hl1 hl2 hm1 hm2
    subst hx hy hx' hy'
    rcases hl1 with rfl | rfl | rfl <;> rcases hl2 with rfl | rfl | rfl <;>
      rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl <;> omega
  · exact ⟨{2, 3}, by decide, rfl, by unfold Covers; decide⟩
  · rintro n ⟨A, hA, hc, hcov⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
    by_contra hn
    push_neg at hn
    rcases lt_or_gt_of_ne hxy with h | h
    · exact aux2 n x y h hcov hn
    · rw [Finset.pair_comm] at hcov
      exact aux2 n y x h hcov hn
