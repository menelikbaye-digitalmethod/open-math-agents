import OMAStatements.S_oeis_a218832
import Mathlib

namespace OMA.P218832
open OMA.S_oeis_a218832 Finset PowerSeries

def S (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 m ×ˢ Icc 1 m ×ˢ Icc 1 m).filter fun p => p.1 + p.2.1 + 2 * p.2.2 = m

lemma a_eq (n : ℕ) : a n = (S (n ^ 2)).card := by
  unfold a
  rw [show {p : ℕ × ℕ × ℕ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + 2 * p.2.2 = n ^ 2} =
    ↑(S (n ^ 2)) by ext ⟨x, y, z⟩; simp [S]; omega, Set.ncard_coe_finset]

lemma card_step (m : ℕ) (hm : 1 ≤ m) : (S (m + 2)).card = (S m).card + (m - 1) := by
  rw [← card_filter_add_card_filter_not (fun p : ℕ × ℕ × ℕ => p.2.2 = 1), add_comm]
  congr 1
  · refine card_nbij' (fun p => (p.1, p.2.1, p.2.2 - 1)) (fun p => (p.1, p.2.1, p.2.2 + 1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [mem_coe, S, mem_filter, mem_product, mem_Icc] at hp ⊢; omega
    · intro p hp; simp only [mem_coe, S, mem_filter, mem_product, mem_Icc] at hp ⊢; omega
    · intro p hp; simp only [mem_coe, S, mem_filter, mem_product, mem_Icc] at hp; ext <;> simp; omega
    · intro p _; simp
  · rw [show m - 1 = (Icc 1 (m - 1)).card by simp]
    refine card_nbij' (fun p => p.1) (fun x => (x, m - x, 1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [mem_coe, S, mem_filter, mem_product, mem_Icc] at hp ⊢; omega
    · intro x hx; simp only [mem_coe, S, mem_filter, mem_product, mem_Icc, and_true] at hx ⊢; omega
    · intro p hp; simp only [mem_coe, S, mem_filter, mem_product, mem_Icc] at hp; ext <;> simp <;> omega
    · intro x _; simp

lemma key (m : ℕ) (hm : 1 ≤ m) :
    8 * ((S m).card : ℤ) = 2 * (m : ℤ) ^ 2 - 8 * m + 7 + (-1) ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | _ | k
    · omega
    · rw [show (S 1).card = 0 by decide]; norm_num
    · rw [show (S 2).card = 0 by decide]; norm_num
    · have h := ih (k + 1) (by omega) (by omega)
      rw [show k + 1 + 1 + 1 = (k + 1) + 2 by ring, card_step (k + 1) (by omega),
        show k + 1 - 1 = k by omega]
      push_cast at h ⊢; linear_combination h

lemma closed (n : ℕ) (hn : 1 ≤ n) :
    8 * (a n : ℤ) = 7 + (-1) ^ n - 8 * (n : ℤ) ^ 2 + 2 * (n : ℤ) ^ 4 := by
  have hp : (-1 : ℤ) ^ (n ^ 2) = (-1) ^ n := by
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow, (Nat.even_pow.2 ⟨h, two_ne_zero⟩).neg_one_pow]
    · rw [h.neg_one_pow, h.pow.neg_one_pow]
  rw [a_eq, key (n ^ 2) (Nat.one_le_pow _ _ hn), hp]; push_cast; ring

end OMA.P218832

open OMA.S_oeis_a218832 OMA.P218832 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a218832.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · have h := congrArg (Int.cast : ℤ → ℚ) (closed n hn)
    rw [eq_div_iff (by norm_num : (8 : ℚ) ≠ 0)]; push_cast at h; linarith
  · have hD : ((X - 1) ^ 5 * (X + 1) : PowerSeries ℤ) =
        X ^ 6 - C 4 * X ^ 5 + C 5 * X ^ 4 - C 5 * X ^ 2 + C 4 * X ^ 1 - 1 := by
      simp only [map_ofNat]; ring
    have hN : (-X ^ 2 * (X ^ 4 - 4 * X ^ 3 + 6 * X ^ 2 + 8 * X + 1) : PowerSeries ℤ) =
        C 4 * X ^ 5 - X ^ 6 - C 6 * X ^ 4 - C 8 * X ^ 3 - X ^ 2 := by
      simp only [map_ofNat]; ring
    rw [hD, hN]; ext n
    simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul,
      coeff_X_pow_mul', coeff_mk, coeff_X_pow]
    have c1 := closed 1 le_rfl; have c2 := closed 2 (by omega); have c3 := closed 3 (by omega)
    have c4 := closed 4 (by omega); have c5 := closed 5 (by omega); have c6 := closed 6 (by omega)
    norm_num at c1 c2 c3 c4 c5 c6
    have z : a 0 = 0 := by rw [a_eq]; decide
    rcases Nat.lt_or_ge n 7 with hn | hn
    · interval_cases n <;> simp [z] <;> omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have d1 := closed (m + 1) (by omega); have d2 := closed (m + 2) (by omega)
      have d3 := closed (m + 3) (by omega); have d5 := closed (m + 5) (by omega)
      have d6 := closed (m + 6) (by omega); have d7 := closed (m + 7) (by omega)
      simp (disch := omega) only [if_pos, if_neg, show m + 7 - 6 = m + 1 by omega,
        show m + 7 - 5 = m + 2 by omega, show m + 7 - 4 = m + 3 by omega,
        show m + 7 - 2 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      push_cast at d1 d2 d3 d5 d6 d7
      have : 8 * ((a (m + 1) : ℤ) - 4 * a (m + 2) + 5 * a (m + 3) - 5 * a (m + 5) +
          4 * a (m + 6) - a (m + 7)) = 0 := by
        linear_combination d1 - 4 * d2 + 5 * d3 - 5 * d5 + 4 * d6 - d7
      omega
