import OMAReductions.R_oeis_a051783_R1

-- Reduction oeis-a051783.R1.H2.R1 of step oeis-a051783.R1.H2
-- Credit: @journeyseeker29-dotcom

/-! The case `k ≡ 5 (mod 6)` is proved here: then `7 ∣ 3 ^ k + 2` (as `3 ^ 6 ≡ 1` and
`3 ^ 5 + 2 = 245 = 7 * 35`), while `2` has order `3` modulo `7`, so `2 ^ x mod 7 ∈ {1, 2, 4}` is
never `6 ≡ n k - 1 (mod 7)`. Hence the base-2 Euler condition fails and the implication holds.
The remaining odd residues `k ≡ 1, 3 (mod 6)` are the new steps. Numerically no composite
`3 ^ k + 2` with odd `k < 400` satisfies the base-2 condition. -/

namespace OMA.R_oeis_a051783_R1_H2_R1

open OMA.S_oeis_a051783

/-- Odd `k ≡ 1 (mod 6)`. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 6 = 1 → 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k] → Nat.Prime (n k)

/-- Odd `k ≡ 3 (mod 6)`. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 6 = 3 → 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k] → Nat.Prime (n k)

lemma pow_two_mod_seven (x : ℕ) : 2 ^ x % 7 = 1 ∨ 2 ^ x % 7 = 2 ∨ 2 ^ x % 7 = 4 := by
  rw [← Nat.div_add_mod x 3, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num
  have h := Nat.mod_lt x (show 3 > 0 by norm_num)
  interval_cases (x % 3) <;> simp

lemma seven_dvd (k : ℕ) (hk : k % 6 = 5) : (n k) % 7 = 0 := by
  unfold n
  rw [← Nat.div_add_mod k 6, hk, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

lemma case_five (k : ℕ) (hk : k % 6 = 5) :
    ¬ 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k] := by
  intro h
  have h7 := seven_dvd k hk
  have hpos : 1 ≤ n k := Nat.succ_le_of_lt (by unfold n; positivity)
  have hmod : 2 ^ ((n k - 1) / 2) % 7 = (n k - 1) % 7 :=
    (h.of_dvd (Nat.dvd_of_mod_eq_zero h7))
  have hr : (n k - 1) % 7 = 6 := by omega
  rcases pow_two_mod_seven ((n k - 1) / 2) with h1 | h1 | h1 <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a051783_R1.H2 := by
  intro h1 h2 k hodd hcong
  have hk2 : k % 2 = 1 := Nat.odd_iff.mp hodd
  have : k % 6 = 1 ∨ k % 6 = 3 ∨ k % 6 = 5 := by omega
  rcases this with h | h | h
  · exact h1 k h hcong
  · exact h2 k h hcong
  · exact absurd hcong (case_five k h)

end OMA.R_oeis_a051783_R1_H2_R1
