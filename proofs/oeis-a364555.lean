import OMAStatements.S_oeis_a364555
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a364555.main := by
  intro m hm
  have T : ∀ k n : ℕ, k * (k + 1) / 2 = n ↔ k * (k + 1) = 2 * n := fun k n => by
    have := (Nat.even_mul_succ_self k).two_dvd; omega
  have E : ∀ d r, m = d * r → d ∈ m.divisors ∧ m / d = r ∧ 0 < d ∧ 0 < r := by
    rintro d r rfl
    have := Nat.pos_of_mul_pos_left hm
    have := Nat.pos_of_mul_pos_right hm
    exact ⟨by simp; omega, Nat.mul_div_cancel_left r (by omega), by omega, by omega⟩
  unfold OMA.S_oeis_a364555.InSeq
  simp only [hm, true_and, not_exists, not_and, T]
  constructor
  · intro h d hd q hq
    obtain ⟨r, hr⟩ := (Nat.mem_divisors.1 hd).1
    obtain ⟨-, e, -, h0⟩ := E d r hr
    rw [e]
    refine ⟨fun c => h (q * d) q hq ?_, fun c => h (2 * r) q hq ?_, fun c => h (q * (2 * d)) q hq ?_,
      fun c => h r q hq ?_⟩ <;> nlinarith [Nat.sub_add_cancel (show 1 ≤ 2 * r by omega), Nat.sub_add_cancel (show 1 ≤ r by omega)]
  · intro h k p hp hk
    have H : ∀ d r, m = d * r → _ := fun d r e => (E d r e).2.1 ▸ h d (E d r e).1 p hp
    rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
    · rcases hp.dvd_mul.1 (show p ∣ r * (2 * r + 1) from ⟨m, by linarith⟩) with ⟨s, rfl⟩ | ⟨d, hd⟩
      · exact (H s (2 * (p * s) + 1) (Nat.eq_of_mul_eq_mul_left hp.pos (by linarith))).2.2.1 (by rw [mul_left_comm]; omega)
      · exact (H d r (Nat.eq_of_mul_eq_mul_left hp.pos (by nlinarith [hd]))).2.1 hd
    · rcases hp.dvd_mul.1 (show p ∣ (2 * r + 1) * (r + 1) from ⟨m, by linarith⟩) with ⟨d, hd⟩ | ⟨s, hs⟩
      · exact (H d (r + 1) (Nat.eq_of_mul_eq_mul_left hp.pos (by nlinarith [hd]))).1 (by omega)
      · exact (H s (2 * r + 1) (Nat.eq_of_mul_eq_mul_left hp.pos (by nlinarith [hs]))).2.2.2 (by rw [mul_left_comm]; omega)
