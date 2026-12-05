import OMAReductions.R_oeis_a000961_R2
import Mathlib

-- Step oeis-a000961.R2.H1: hypothesis H1 of reduction oeis-a000961.R2
-- Credit: @ehsanmok

namespace OMA.A961R2H1Proof

open Finset

theorem dsi (s : Finset ℕ) (p : ℕ) (hp : p ∉ s) :
    (∑ r ∈ insert p s, ∏ a ∈ (insert p s).erase r, (a : ℤ)) =
    (∏ a ∈ s, (a : ℤ)) + p * ∑ r ∈ s, ∏ a ∈ s.erase r, (a : ℤ) := by
  rw [sum_insert hp, erase_insert hp, mul_sum]
  congr 1
  apply sum_congr rfl
  intro r hr
  have ne : p ≠ r := fun e => hp (e.symm ▸ hr)
  rw [erase_insert_of_ne ne, prod_insert (fun h => hp (mem_of_mem_erase h))]

theorem key (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ Odd p) :
    jacobiSym (-(∑ p ∈ S, ∏ q ∈ S.erase p, (q : ℤ))) (∏ p ∈ S, p) =
      (-1 : ℤ) ^ ((S.filter fun p => p % 4 = 3).card + 1).choose 2 ∧
    (∏ p ∈ S, p) % 4 = (if (S.filter fun p => p % 4 = 3).card % 2 = 0 then 1 else 3) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert r S hr ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun p hp => hS p (mem_insert_of_mem hp))
    obtain ⟨hrp, hro⟩ := hS r (mem_insert_self r S)
    have htt : ((insert r S).filter fun p => p % 4 = 3).card =
        if r % 4 = 3 then (S.filter fun p => p % 4 = 3).card + 1
        else (S.filter fun p => p % 4 = 3).card := by
      rw [filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (fun hm => hr (mem_filter.mp hm).1)]
      · rfl
    rw [htt, dsi S r hr, prod_insert hr]
    generalize ht : (S.filter fun p => p % 4 = 3).card = t at ih1 ih2 ⊢
    have hP : ∏ a ∈ S, (a : ℤ) = ((∏ p ∈ S, p : ℕ) : ℤ) := by rw [Nat.cast_prod]
    rw [hP]
    generalize hσ : ∑ p ∈ S, ∏ q ∈ S.erase p, (q : ℤ) = σ at ih1 ⊢
    generalize hd : ∏ p ∈ S, p = d at ih1 ih2 ⊢
    have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by split_ifs at ih2 <;> omega
    have hdo : Odd d := Nat.odd_iff.mpr (by omega)
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd4
    have hcop : Nat.Coprime r d := by
      rw [← hd]
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes hrp (hS p (mem_insert_of_mem hp)).1).mpr
        (fun e => hr (e ▸ hp))
    have : NeZero r := ⟨hrp.ne_zero⟩
    have : NeZero d := ⟨hd0⟩
    have hJ : jacobiSym (-((d : ℤ) + r * σ)) (r * d) =
        (ZMod.χ₄ r * jacobiSym d r) * (jacobiSym r d * jacobiSym (-σ) d) := by
      rw [jacobiSym.mul_right]
      congr 1
      · rw [jacobiSym.mod_left' (a₂ := -1 * (d : ℤ))
          (Int.modEq_iff_dvd.mpr ⟨σ, by ring⟩), jacobiSym.mul_left,
          jacobiSym.at_neg_one hro]
      · rw [jacobiSym.mod_left' (a₂ := (r : ℤ) * -σ)
          (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩), jacobiSym.mul_left]
    have hsq : jacobiSym d r ^ 2 = 1 := by
      apply jacobiSym.sq_one
      rw [Int.gcd_natCast_natCast]
      exact hcop.symm
    rw [hJ, ih1]
    have hch : (t + 1 + 1).choose 2 = (t + 1).choose 2 + (t + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hro) with hr1 | hr3
    · have hrne : ¬ r % 4 = 3 := by omega
      simp only [hrne, if_false]
      rw [jacobiSym.quadratic_reciprocity_one_mod_four hr1 hdo, ZMod.χ₄_nat_one_mod_four hr1]
      refine ⟨?_, ?_⟩
      · linear_combination ((-1 : ℤ) ^ (t + 1).choose 2) * hsq
      · rw [Nat.mul_mod, hr1, one_mul, Nat.mod_mod, ih2]
    · simp only [hr3, if_true]
      rw [ZMod.χ₄_nat_three_mod_four hr3, hch, pow_add]
      rcases Nat.even_or_odd t with he | ho
      · have h1 : d % 4 = 1 := by
          rw [ih2]; simp [Nat.even_iff.mp he]
        rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) h1,
          (Even.add_one he).neg_one_pow]
        refine ⟨?_, ?_⟩
        · linear_combination (-(-1 : ℤ) ^ (t + 1).choose 2) * hsq
        · rw [Nat.mul_mod, hr3, h1]
          have : (t + 1) % 2 = 1 := by have := Nat.even_iff.mp he; omega
          simp [this]
      · have h3 : d % 4 = 3 := by
          rw [ih2]; simp [Nat.odd_iff.mp ho]
        rw [jacobiSym.quadratic_reciprocity_three_mod_four hr3 h3,
          (Odd.add_one ho).neg_one_pow]
        refine ⟨?_, ?_⟩
        · linear_combination ((-1 : ℤ) ^ (t + 1).choose 2) * hsq
        · rw [Nat.mul_mod, hr3, h3]
          have : (t + 1) % 2 = 0 := by have := Nat.odd_iff.mp ho; omega
          simp [this]

end OMA.A961R2H1Proof

theorem OMA.solution : OMA.R_oeis_a000961_R2.H1 := by
  intro S hS
  exact (OMA.A961R2H1Proof.key S hS).1
