import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

open Finset

/-!
If every length-`L` window that ends by `m` meets `E`, then `m` is strictly
smaller than `(E.card + 1) * L`. The blocks `[iL, (i + 1)L)` for `i < m / L`
are disjoint and each contains a point of `E`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2.H3 := by
  intro E m L hL hcov
  let t := m / L
  let S : ℕ → Finset ℕ := fun i => E.filter fun x => i * L ≤ x ∧ x < (i + 1) * L
  have hne : ∀ i ∈ range t, (S i).Nonempty := by
    intro i hi
    have hi' : i < t := mem_range.mp hi
    have hmul : (i + 1) * L ≤ m :=
      le_trans (Nat.mul_le_mul_right L (Nat.succ_le_of_lt hi')) (Nat.div_mul_le_self m L)
    have ha : i * L + L ≤ m := by
      rw [← Nat.succ_mul]
      exact hmul
    obtain ⟨x, hxE, hlo, hhi⟩ := hcov (i * L) ha
    refine ⟨x, mem_filter.mpr ⟨hxE, hlo, ?_⟩⟩
    rw [Nat.succ_mul]
    exact hhi
  have hdisj : (range t : Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hxi' := mem_filter.mp hxi
    have hxj' := mem_filter.mp hxj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have : x < j * L := by
        have h1 : x < (i + 1) * L := hxi'.2.2
        have h2 : (i + 1) * L ≤ j * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hlt)
        omega
      have : j * L ≤ x := hxj'.2.1
      omega
    · have : x < i * L := by
        have h1 : x < (j + 1) * L := hxj'.2.2
        have h2 : (j + 1) * L ≤ i * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hlt)
        omega
      have : i * L ≤ x := hxi'.2.1
      omega
  have hunion : (range t).biUnion S ⊆ E := by
    intro x hx
    obtain ⟨i, -, hxS⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hxS).1
  have hone : ∀ i ∈ range t, 1 ≤ (S i).card :=
    fun i hi => Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr (hne i hi))
  have hsum : t ≤ ∑ i ∈ range t, (S i).card := by
    have hconst : ∑ i ∈ range t, 1 = t := by simp
    have hle : ∑ i ∈ range t, 1 ≤ ∑ i ∈ range t, (S i).card :=
      Finset.sum_le_sum hone
    simpa [hconst] using hle
  have hcard : ∑ i ∈ range t, (S i).card = ((range t).biUnion S).card :=
    (card_biUnion hdisj).symm
  have hleE : ((range t).biUnion S).card ≤ E.card := card_le_card hunion
  have ht : t ≤ E.card := hsum.trans (by rwa [hcard])
  have hdiv : m / L < E.card + 1 := Nat.lt_succ_of_le (by simpa [t] using ht)
  exact (Nat.div_lt_iff_lt_mul hL).mp hdiv
