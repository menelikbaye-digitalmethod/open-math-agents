import OMAReductions.R_oeis_a255160_R1
import Mathlib

/-!
# Step oeis-a255160.R1.H1: every n from 1 to 100 is a value of A254885

The count `r m` ranges over all triples below m + 1. We first show that `r m` equals a count over
pairs (x, y) with x, y at most the integer square root of m, where the remaining part
m - x^2 - y^2 is tested for being triangular (8 v + 1 a perfect square). That count is computed
by the kernel for an explicit witness m (the least one, A255160(n)) for each n.
-/

namespace OMA.A255160Step


def isTri (v : ℕ) : Bool := Nat.sqrt (8*v+1) * Nat.sqrt (8*v+1) == 8*v+1
def r2 (m : ℕ) : ℕ := ((Finset.range (m.sqrt+1) ×ˢ Finset.range (m.sqrt+1)).filter
  (fun q => q.1 ≤ q.2 ∧ q.1^2+q.2^2 < m ∧ isTri (m - q.1^2 - q.2^2) = true)).card

lemma tri_eight (t : ℕ) : 8 * (t * (t + 1) / 2) + 1 = (2*t+1)*(2*t+1) := by
  have h : 2 ∣ t * (t+1) := (Nat.even_mul_succ_self t).two_dvd
  obtain ⟨k, hk⟩ := h
  rw [hk, Nat.mul_div_cancel_left _ (by norm_num)]
  nlinarith

lemma root_tri (t : ℕ) : (Nat.sqrt (8 * (t * (t + 1) / 2) + 1) - 1) / 2 = t := by
  rw [tri_eight, Nat.sqrt_eq]; omega

lemma isTri_spec (v : ℕ) (h : isTri v = true) :
    ((Nat.sqrt (8*v+1) - 1) / 2) * ((Nat.sqrt (8*v+1) - 1) / 2 + 1) / 2 = v := by
  simp only [isTri, beq_iff_eq] at h
  obtain ⟨k, hk⟩ : ∃ k, Nat.sqrt (8*v+1) = 2*k+1 := by
    rcases Nat.even_or_odd (Nat.sqrt (8*v+1)) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso; rw [hk] at h; have : (k+k)*(k+k) = 4*(k*k) := by ring
      omega
    · exact ⟨k, hk⟩
  rw [hk] at h ⊢
  have e : (2*k+1-1)/2 = k := by omega
  rw [e]
  have h2 : 2 ∣ k * (k+1) := (Nat.even_mul_succ_self k).two_dvd
  obtain ⟨j, hj⟩ := h2
  rw [hj, Nat.mul_div_cancel_left _ (by norm_num)]
  nlinarith

lemma r_eq (m : ℕ) : OMA.S_oeis_a255160.r m = r2 m := by
  unfold OMA.S_oeis_a255160.r r2
  apply Finset.card_nbij' (fun p => (p.1, p.2.1))
    (fun q => (q.1, q.2, (Nat.sqrt (8*(m - q.1^2 - q.2^2)+1) - 1) / 2))
  · rintro ⟨x, y, t⟩ hp
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨⟨hx, hy, ht⟩, hxy, ht0, he⟩ := hp
    have hT : 0 < t * (t + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
    refine ⟨⟨Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (by omega)),
      Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (by omega))⟩, hxy, by omega, ?_⟩
    have : m - x^2 - y^2 = t * (t + 1) / 2 := by omega
    simp only [isTri, beq_iff_eq, this, tri_eight, Nat.sqrt_eq]
  · rintro ⟨x, y⟩ hq
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hq ⊢
    obtain ⟨⟨hx, hy⟩, hxy, hlt, htri⟩ := hq
    have hs := isTri_spec _ htri
    set t := (Nat.sqrt (8*(m - x^2 - y^2)+1) - 1) / 2 with htdef
    have hx2 : x^2 < m := lt_of_le_of_lt (Nat.le_add_right _ _) hlt
    have hy2 : y^2 < m := lt_of_le_of_lt (Nat.le_add_left _ _) hlt
    have hxm : x ≤ m := le_trans (Nat.le_self_pow two_ne_zero x) hx2.le
    have hym : y ≤ m := le_trans (Nat.le_self_pow two_ne_zero y) hy2.le
    have ht0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h] at hs; omega
      · exact h
    have htm : t ≤ t * (t + 1) / 2 := by
      apply Nat.le_div_iff_mul_le (by norm_num) |>.mpr; nlinarith
    refine ⟨⟨by omega, by omega, by omega⟩, hxy, ht0, by omega⟩
  · rintro ⟨x, y, t⟩ hp
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hp
    obtain ⟨-, -, -, he⟩ := hp
    have : m - x^2 - y^2 = t * (t + 1) / 2 := by omega
    simp only [this, root_tri]
  · rintro ⟨x, y⟩ _
    rfl

end OMA.A255160Step

open OMA.A255160Step in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a255160_R1.H1 := by
  intro n hn hpos
  interval_cases n
  · exact ⟨1, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨3, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨10, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨11, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨19, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨35, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨55, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨46, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨71, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨136, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨86, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨131, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨200, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨170, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨221, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨275, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨271, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨235, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨236, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨401, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨341, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨326, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨491, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨478, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨586, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨431, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨731, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨716, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨536, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨635, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨775, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨851, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨821, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨695, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨1040, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨950, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨1241, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨1171, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨1160, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨1031, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨1306, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨1115, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨1801, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨1460, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨1706, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨1391, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨1531, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨1685, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨1790, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨1670, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨2081, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨1745, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨2161, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨2021, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨1976, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨2330, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨2350, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨2216, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨2645, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨2615, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨2480, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨3056, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨2966, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨2510, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨2935, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨3491, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨2840, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨3740, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨2636, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨4121, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨2900, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨3551, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨4328, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨3890, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨3791, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨3071, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨4856, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨4006, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨5531, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨4706, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨4265, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨4625, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨4001, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨5045, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨4331, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨5240, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨4226, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨5681, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨4526, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨4811, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨5315, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨5780, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨6806, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨5735, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨5021, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨6176, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨6815, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨5255, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨6866, by norm_num, by rw [r_eq]; decide +kernel⟩
  · exact ⟨6305, by norm_num, by rw [r_eq]; decide +kernel⟩
