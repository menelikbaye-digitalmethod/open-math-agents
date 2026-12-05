import OMAStatements.S_oeis_a392604
import Mathlib

-- Problem: A392604, Karttunen's binary-weight conjecture. Counterexample: the integer whose binary
-- digits sit at the prime indices of 2, 3, 541, 3221 and 1434164555051 (primality by Lucas).
-- The first 16 radices and places are checked by a kernel computation; beyond them all digits vanish.

namespace OMA.Sonnet_392604
open OMA.S_oeis_a392604

def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
def S : List ℕ := [2, 3, 541, 3221, 1434164555051]

lemma big : Nat.Prime 1434164555051 := by
  refine lucas_primality _ (2 : ZMod 1434164555051) (by reduce_mod_char) fun r hr hd => ?_
  rw [show 1434164555051 - 1 = 2 * 5 * 5 * 101161 * 283541 by norm_num] at hd
  simp only [hr.dvd_mul, fun p (h : p.Prime) => Nat.prime_dvd_prime_iff_eq hr h] at hd
  rcases hd with (((h | h) | h) | h) | h <;>
    (rw [Nat.prime_dvd_prime_iff_eq hr (by norm_num)] at h; subst h; reduce_mod_char; decide)

lemma rad (j : ℕ) (hj : j < 16) : radix j = L.getD j 0 := by
  have : ∀ i : Fin 16, (L.getD i 0).Prime ∧ Nat.count Nat.Prime (L.getD i 0) = i := by decide +kernel
  obtain ⟨h1, h2⟩ := this ⟨j, hj⟩
  have := Nat.nth_count h1
  rwa [h2] at this

lemma pl (j : ℕ) (hj : j ≤ 16) : place j = (L.take j).prod := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [place, ih (by omega), rad j (by omega), List.prod_take_succ _ _ (by simp [L]; omega),
      List.getD_eq_getElem _ _ (by simp [L]; omega)]

lemma pos (j : ℕ) : 0 < radix j := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j).pos

def W : ℕ := (S.map fun p => 2 ^ Nat.count Nat.Prime p).sum

lemma prm : ∀ p ∈ S, p.Prime := by
  intro p hp
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact big | norm_num

lemma bits : W.bitIndices = S.map (Nat.count Nat.Prime) := by
  have hS : S.SortedLT := by decide
  have := Nat.bitIndices_sum_map_two_pow (L := S.map (Nat.count Nat.Prime))
    (List.sortedLT_of_getElem_lt_getElem_of_lt fun i j hi hj hij => by
      simp only [List.getElem_map]
      exact Nat.count_strict_mono (prm _ (List.getElem_mem _)) (hS.getElem_lt_getElem_of_lt hij))
  rw [List.map_map] at this; exact this

lemma sel : selected W = S := by
  rw [selected, bits, List.map_map]
  conv_rhs => rw [← List.map_id S]
  exact List.map_congr_left fun p hp => Nat.nth_count (prm p hp)

lemma qual : qualifies W := by
  intro j
  rw [sel]
  by_cases hj : j < 16
  · rw [rad j hj]
    have : ∀ i : Fin 16, (S.map fun p => S.prod / p / (L.take i).prod % L.getD i 0).sum < L.getD i 0 := by
      decide +kernel
    simpa [digit, pl j hj.le, rad j hj] using this ⟨j, hj⟩
  · have hm : place 16 ≤ place j := monotone_nat_of_le_succ (fun j => Nat.le_mul_of_pos_right _ (pos j)) (by omega)
    rw [pl 16 le_rfl] at hm
    have : S.prod < (L.take 16).prod := by decide +kernel
    have z (p : ℕ) : digit (S.prod / p) j = 0 := by
      simp [digit, Nat.div_eq_of_lt ((Nat.div_le_self _ _).trans_lt (this.trans_le hm))]
    simpa [z] using pos j
end OMA.Sonnet_392604

open OMA.Sonnet_392604 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a392604.main) := fun h => by
  have := h W qual
  rw [bits, List.length_map] at this
  exact absurd this (by decide)
