import OMAStatements.S_mo_397273
import Mathlib
open Finset

-- Problem mo-397273: the degree of x in the power graph of ZMod n is
-- ∑_{o(x) ∣ d ∣ n} φ(d) + o(x) - φ(o(x)) - 1, and the formula quoted in the question fails (n = 5).
-- Upstream: statements/mo-397273.lean (declaration OMA.S_mo_397273.main)
--
-- Proof: in a finite cyclic group, y is a multiple of x iff o(y) ∣ o(x) (the multiples of x form a
-- set of o(x) elements inside {y | o(y) ∣ o(x)}, which also has ∑_{d ∣ o(x)} φ(d) = o(x)
-- elements). So the neighbours of x are the y ≠ x with o(y) ∣ o(x) or o(x) ∣ o(y), and
-- inclusion-exclusion with the φ(d) elements of each order d gives the count.

open OMA.S_mo_397273

namespace MO397273

section
variable {G : Type} [AddGroup G] [Fintype G] [IsAddCyclic G] [DecidableEq G]

lemma card_dvd_set (m : ℕ) (hm : m ∣ Fintype.card G) :
    (univ.filter fun y : G => addOrderOf y ∣ m).card = m := by
  rw [card_eq_sum_card_fiberwise (f := addOrderOf) (t := m.divisors)]
  · conv_rhs => rw [← Nat.sum_totient m]
    apply sum_congr rfl
    intro d hd
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    rw [← IsAddCyclic.card_addOrderOf_eq_totient (hdm.trans hm)]
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl; exact hdm
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy
    simp only [mem_coe, Nat.mem_divisors]
    exact ⟨hy, by rintro rfl; simp at hm⟩

lemma mem_mult_iff (x y : G) : (∃ k : ℕ, y = k • x) ↔ addOrderOf y ∣ addOrderOf x := by
  classical
  have hcard : addOrderOf x ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]; exact addOrderOf_dvd_natCard x
  let A : Finset G := univ.filter fun y => ∃ k : ℕ, y = k • x
  let B : Finset G := univ.filter fun y => addOrderOf y ∣ addOrderOf x
  have hAB : A ⊆ B := by
    intro y hy
    simp only [A, B, mem_filter, mem_univ, true_and] at hy ⊢
    obtain ⟨k, rfl⟩ := hy
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [smul_comm, addOrderOf_nsmul_eq_zero, smul_zero]
  have hA : A.card = addOrderOf x := by
    rw [← Nat.card_zmultiples x, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)
    simp only [A, mem_filter, mem_univ, true_and]
    rw [← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
  have hB : B.card = addOrderOf x := card_dvd_set _ hcard
  have hEq : A = B := eq_of_subset_of_card_le hAB (by rw [hA, hB])
  constructor
  · intro h
    have : y ∈ A := by simp only [A, mem_filter, mem_univ, true_and]; exact h
    rw [hEq] at this
    simpa [B] using this
  · intro h
    have : y ∈ B := by simp only [B, mem_filter, mem_univ, true_and]; exact h
    rw [← hEq] at this
    simpa [A] using this

end

lemma degree_formula (n : ℕ) (hn : 0 < n) (x : ZMod n) :
    Nat.card {y : ZMod n // PowAdj x y} =
      (∑ d ∈ n.divisors.filter (addOrderOf x ∣ ·), d.totient) + addOrderOf x -
        (addOrderOf x).totient - 1 := by
  classical
  haveI : NeZero n := ⟨hn.ne'⟩
  set o := addOrderOf x with ho
  have hcardG : Fintype.card (ZMod n) = n := ZMod.card n
  have hon : o ∣ n := by
    have := addOrderOf_dvd_natCard x; rwa [Nat.card_eq_fintype_card, hcardG] at this
  let B : Finset (ZMod n) := univ.filter fun y => addOrderOf y ∣ o
  let D : Finset (ZMod n) := univ.filter fun y => o ∣ addOrderOf y
  have hB : B.card = o := card_dvd_set o (by rw [hcardG]; exact hon)
  have hD : D.card = ∑ d ∈ n.divisors.filter (o ∣ ·), d.totient := by
    rw [card_eq_sum_card_fiberwise (f := addOrderOf) (t := n.divisors.filter (o ∣ ·))]
    · apply sum_congr rfl
      intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd
      rw [← IsAddCyclic.card_addOrderOf_eq_totient (by rw [hcardG]; exact hd.1.1)]
      congr 1
      ext y
      simp only [D, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl; exact hd.2
    · intro y hy
      simp only [D, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy
      simp only [coe_filter, Nat.mem_divisors, Set.mem_setOf_eq]
      refine ⟨⟨?_, hn.ne'⟩, hy⟩
      have := addOrderOf_dvd_natCard y; rwa [Nat.card_eq_fintype_card, hcardG] at this
  have hBD : (B ∩ D).card = o.totient := by
    have hod : o ∣ Fintype.card (ZMod n) := by rw [hcardG]; exact hon
    rw [← IsAddCyclic.card_addOrderOf_eq_totient hod]
    congr 1
    ext y
    simp only [B, D, mem_inter, mem_filter, mem_univ, true_and]
    exact ⟨fun h => Nat.dvd_antisymm h.1 h.2, fun h => ⟨h ▸ dvd_refl _, h ▸ dvd_refl _⟩⟩
  have hU := card_union_add_card_inter B D
  have hx : x ∈ B ∪ D := by simp [B, D, ← ho]
  have hN : Nat.card {y : ZMod n // PowAdj x y} = ((B ∪ D).erase x).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext y
    simp only [PowAdj, mem_filter, mem_univ, true_and, mem_erase,
      mem_union, B, D, mem_mult_iff, ← ho]
    exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h1, h2⟩, fun ⟨h1, h2⟩ => ⟨Ne.symm h1, h2⟩⟩
  rw [hN, card_erase_of_mem hx]
  have hpos : 0 < o.totient := Nat.totient_pos.mpr (addOrderOf_pos x)
  omega

end MO397273

open MO397273 in
theorem OMA.solution : type_of% @OMA.S_mo_397273.main := by
  refine ⟨degree_formula, fun h => ?_⟩
  have h5 := h 5 (by norm_num) 1
  rw [degree_formula 5 (by norm_num) 1, ZMod.addOrderOf_one] at h5
  revert h5
  decide
