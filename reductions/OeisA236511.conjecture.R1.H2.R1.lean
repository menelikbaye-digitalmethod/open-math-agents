import OMAReductions.R_OeisA236511_conjecture_R1

-- Reduction OeisA236511.conjecture.R1.H2.R1 of step OeisA236511.conjecture.R1.H2
-- Credit: @Alewawa

/-! # Odd-part representations for totient-generated prime quadruplets -/

namespace OMA.R_OeisA236511_conjecture_R1_H2_R1

/-- Weighted totient sums one above a prime quadruplet start in the class 11 mod 30. -/
private def QuadrupletSum (s : ℕ) : Prop :=
  ∃ t : ℕ, s = 30 * t + 12 ∧
    (30 * t + 11).Prime ∧ (30 * t + 13).Prime ∧
    (30 * t + 17).Prime ∧ (30 * t + 19).Prime

/-- An odd total has one odd summand and one even summand. Either can carry weight three. -/
def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → Odd n →
    ∃ u v e : ℕ, Odd u ∧ Odd v ∧ u + 2 ^ (e + 1) * v = n ∧
      (QuadrupletSum (3 * u.totient + 2 ^ e * v.totient) ∨
        QuadrupletSum (3 * (2 ^ e * v.totient) + u.totient))

/-- An even total has summands of the same parity, expressed using their odd parts. -/
def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    ∃ u v i j : ℕ, Odd u ∧ Odd v ∧ (i = 0 ↔ j = 0) ∧
      2 ^ i * u + 2 ^ j * v = n ∧
      QuadrupletSum (3 * (2 ^ (i - 1) * u.totient) + 2 ^ (j - 1) * v.totient)

private theorem totient_pow_two_mul {u : ℕ} (hu : Odd u) (i : ℕ) :
    (2 ^ i * u).totient = 2 ^ (i - 1) * u.totient := by
  cases i with
  | zero => simp
  | succ e =>
    have hcop : (2 : ℕ).Coprime u :=
      (Nat.coprime_or_dvd_of_prime Nat.prime_two u).resolve_right hu.not_two_dvd_nat
    rw [Nat.totient_mul (hcop.pow_left _), Nat.totient_prime_pow_succ Nat.prime_two]
    simp

private theorem positive_of_sum {n u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hsum : u + v = n) (hquad : QuadrupletSum (3 * u.totient + v.totient)) :
    0 < OeisA236511.a n := by
  obtain ⟨t, hs, hp, hp2, hp6, hp8⟩ := hquad
  have hstart : 3 * u.totient + (n - u).totient - 1 = 30 * t + 11 := by
    rw [show n - u = v by omega, hs]
    omega
  unfold OeisA236511.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨u, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  have htests : (30 * t + 11).Prime ∧ (30 * t + 11 + 2).Prime ∧
      (30 * t + 11 + 6).Prime ∧ (30 * t + 11 + 8).Prime :=
    ⟨hp, hp2, hp6, hp8⟩
  rw [hstart, if_pos htests]
  exact Nat.zero_lt_one

theorem main : H1 → H2 → OMA.R_OeisA236511_conjecture_R1.H2 := by
  intro hOdd hEven n hn
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨u, v, i, j, hu, hv, _, hnuv, hq⟩ := hEven n hn he
    have hpu : 0 < 2 ^ i * u := Nat.mul_pos (pow_pos (by decide) _) hu.pos
    have hpv : 0 < 2 ^ j * v := Nat.mul_pos (pow_pos (by decide) _) hv.pos
    apply positive_of_sum hpu hpv hnuv
    simpa only [totient_pow_two_mul hu, totient_pow_two_mul hv] using hq
  · obtain ⟨u, v, e, hu, hv, hnuv, hq | hq⟩ := hOdd n hn ho
    · apply positive_of_sum hu.pos (Nat.mul_pos (pow_pos (by decide) _) hv.pos) hnuv
      simpa only [totient_pow_two_mul hv, Nat.add_sub_cancel] using hq
    · apply positive_of_sum (Nat.mul_pos (pow_pos (by decide) _) hv.pos) hu.pos
        ((Nat.add_comm _ _).trans hnuv)
      simpa only [totient_pow_two_mul hv, Nat.add_sub_cancel] using hq

end OMA.R_OeisA236511_conjecture_R1_H2_R1
