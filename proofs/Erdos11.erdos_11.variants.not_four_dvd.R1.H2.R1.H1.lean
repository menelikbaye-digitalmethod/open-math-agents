import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1
import Mathlib

/-! A kernel-checked search: every `n ≤ 1000` with `n % 4 = 2` has `l < 5` with `n - 2 ^ l`
positive and free of square divisors `d * d` for `1 < d < 32`. -/

set_option maxRecDepth 99999 in
theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1.H1 := by
  intro n h0 hN
  have key : ∀ m < 1001, m % 4 = 2 → ∃ l < 5, 2 ^ l ≤ m ∧ ∀ d < 32, d * d ∣ m - 2 ^ l → d = 1 := by
    decide +kernel
  obtain ⟨l, -, hl, hd⟩ := key n (by omega) h0
  refine ⟨n - 2 ^ l, l, fun x hx => ?_, (Nat.sub_add_cancel hl).symm⟩
  have hk : n - 2 ^ l ≠ 0 := fun h => by simpa [h] using hd 2 (by norm_num)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hx
  exact Nat.isUnit_iff.2 (hd x (by nlinarith [Nat.sub_le n (2 ^ l)]) hx)
