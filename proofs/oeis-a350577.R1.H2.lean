import OMAReductions.R_oeis_a350577_R1

namespace OMA.Sol_oeis_a350577_R1_H2

lemma binary_count_append_bit' (m b : ℕ) (hb : b < 2) :
    (Nat.digits 2 (b + 2 * m)).count 1 = (Nat.digits 2 m).count 1 + b := by
  by_cases hz : b ≠ 0 ∨ m ≠ 0
  · rw [Nat.digits_add 2 (by decide) b m hb hz]
    interval_cases b <;> simp
  · have hm : m = 0 := by omega
    have hb0 : b = 0 := by omega
    simp [hm, hb0]

lemma sum_range_binary_split' (w : ℕ) (f : ℕ → ℕ) :
    (∑ m ∈ Finset.range (2 ^ (w + 1)), f m) =
      ∑ m ∈ Finset.range (2 ^ w), (f (0 + 2 * m) + f (1 + 2 * m)) := by
  have split :
      (∑ m ∈ Finset.range (2 ^ (w + 1)), f m) =
        ∑ p ∈ Finset.range (2 ^ w) ×ˢ Finset.range 2, f (p.2 + 2 * p.1) := by
    refine Finset.sum_bij (fun m _ => (m / 2, m % 2)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      rw [Finset.mem_range, pow_succ] at hm
      omega
    · intro a _ b _ hab
      have hq := congrArg Prod.fst hab
      have hr := congrArg Prod.snd hab
      omega
    · intro p hp
      rcases p with ⟨a, b⟩
      simp only [Finset.mem_product, Finset.mem_range] at hp
      refine ⟨b + 2 * a, Finset.mem_range.mpr ?_, Prod.ext ?_ ?_⟩
      · rw [pow_succ]
        omega
      · simpa using (show (b + 2 * a) / 2 = a by omega)
      · simpa using (show (b + 2 * a) % 2 = b by omega)
    · intro m _
      congr 1
      omega
  rw [split, Finset.sum_product]
  simp [Finset.sum_range_succ]

lemma sum_binary_zero_weights' (w : ℕ) :
    (∑ m ∈ Finset.range (2 ^ w), 2 ^ (w - (Nat.digits 2 m).count 1)) = 3 ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
      rw [sum_range_binary_split', pow_succ]
      calc
        (∑ m ∈ Finset.range (2 ^ w),
          (2 ^ (w + 1 - (Nat.digits 2 (0 + 2 * m)).count 1) +
            2 ^ (w + 1 - (Nat.digits 2 (1 + 2 * m)).count 1))) =
            ∑ m ∈ Finset.range (2 ^ w), 2 ^ (w - (Nat.digits 2 m).count 1) * 3 := by
          refine Finset.sum_congr rfl ?_
          intro m hm
          have hcount : (Nat.digits 2 m).count 1 ≤ w :=
            List.count_le_length.trans
              ((Nat.digits_length_le_iff (by decide : 1 < 2) m).mpr (Finset.mem_range.mp hm))
          rw [binary_count_append_bit' m 0 (by decide), binary_count_append_bit' m 1 (by decide)]
          simp only [add_zero]
          rw [show w + 1 - (Nat.digits 2 m).count 1 = w - (Nat.digits 2 m).count 1 + 1 by omega,
            show w + 1 - ((Nat.digits 2 m).count 1 + 1) = w - (Nat.digits 2 m).count 1 by omega,
            pow_succ]
          omega
        _ = 3 ^ w * 3 := by rw [← Finset.sum_mul, ih]

theorem few_low_weight' (s : ℕ) :
    4 ^ s * ((Finset.range (2 ^ (3 * s))).filter (fun m => (Nat.digits 2 m).count 1 < s)).card ≤
      27 ^ s := by
  let low := (Finset.range (2 ^ (3 * s))).filter (fun m => (Nat.digits 2 m).count 1 < s)
  change 4 ^ s * low.card ≤ 27 ^ s
  calc
    4 ^ s * low.card = ∑ _m ∈ low, 4 ^ s := by simp [mul_comm]
    _ ≤ ∑ m ∈ low, 2 ^ (3 * s - (Nat.digits 2 m).count 1) := by
      refine Finset.sum_le_sum ?_
      intro m hm
      have hlow := (Finset.mem_filter.mp hm).2
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ m ∈ Finset.range (2 ^ (3 * s)), 2 ^ (3 * s - (Nat.digits 2 m).count 1) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (by intros; exact Nat.zero_le _)
    _ = 27 ^ s := by rw [sum_binary_zero_weights', pow_mul]; rfl

end OMA.Sol_oeis_a350577_R1_H2

theorem OMA.solution : OMA.R_oeis_a350577_R1.H2 := by
  intro s
  exact OMA.Sol_oeis_a350577_R1_H2.few_low_weight' s
