import OMAReductions.R_oeis_a073341_R1

open OMA.S_oeis_a073341 OMA.R_oeis_a073341_R1

namespace OMA.R_oeis_a073341_R1

lemma half_reaches (a : ℕ) (ha : 0 < a) (b : ℕ) (hb : b % 2 = 1) :
    ∃ k : ℕ, ∃ m : ℤ, step^[k] (((a * b + 1 : ℕ) : ℚ) / 2) = (m : ℚ) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases he : a % 2 = 0
    · let c := a / 2
      have hac : a = 2 * c := by dsimp [c]; omega
      have hc : 0 < c := by omega
      have hlt : c < a := by omega
      let d := b * (2 * c * b + 3)
      have hd : d % 2 = 1 := by
        dsimp [d]
        rw [Nat.mul_mod, hb, one_mul, mul_assoc 2 c b]
        omega
      obtain ⟨k, m, hm⟩ := ih c hlt hc d hd
      refine ⟨k + 1, m, ?_⟩
      change step^[k] (step (((a * b + 1 : ℕ) : ℚ) / 2)) = (m : ℚ)
      have hceil : ⌈((a * b + 1 : ℕ) : ℚ) / 2⌉ = (c * b + 1 : ℤ) := by
        rw [Int.ceil_eq_iff, hac]
        push_cast
        constructor <;> linarith
      have hs : step (((a * b + 1 : ℕ) : ℚ) / 2) = ((c * d + 1 : ℕ) : ℚ) / 2 := by
        unfold step
        rw [hceil, hac]
        dsimp [d]
        push_cast
        ring
      rwa [hs]
    · have hab : a * b % 2 = 1 := by
        rw [Nat.mul_mod, hb, mul_one, show a % 2 = 1 by omega]
      have heq : a * b + 1 = 2 * ((a * b + 1) / 2) := by omega
      refine ⟨0, ((a * b + 1) / 2 : ℕ), ?_⟩
      change ((a * b + 1 : ℕ) : ℚ) / 2 = _
      generalize (a * b + 1) / 2 = t at heq ⊢
      conv_lhs => rw [heq]
      push_cast
      ring

end OMA.R_oeis_a073341_R1

theorem OMA.solution : OMA.R_oeis_a073341_R1.H3 := by
  intro n hn hr
  let q := n / 4
  have hq : n = 4 * q + 2 := by dsimp [q]; omega
  let N := 2 * n + 1
  let h := N * (q + 1)
  have hN : N / 4 + 1 = 2 * (q + 1) := by dsimp [N]; omega
  have hh : 1 < h := by
    dsimp [h, N]
    nlinarith [Nat.zero_le (n * q)]
  obtain ⟨k, m, hm⟩ := half_reaches (h - 1) (by omega) 1 (by decide)
  rw [mul_one, Nat.sub_add_cancel (by omega : 1 ≤ h)] at hm
  refine ⟨k + 1, m, ?_⟩
  change step^[k] (step ((2 * (n : ℚ) + 1) / 4)) = (m : ℚ)
  have hs : step ((2 * (n : ℚ) + 1) / 4) = (h : ℚ) / 2 := by
    have hx : 2 * (n : ℚ) + 1 = (N : ℚ) := by dsimp [N]; push_cast; ring
    rw [hx, step_quarter N (by dsimp [N]; omega), hN]
    dsimp [h]
    push_cast
    ring
  rwa [hs]
