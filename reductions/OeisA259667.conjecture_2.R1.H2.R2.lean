import OMAReductions.R_OeisA259667_conjecture_2_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.PowModTotient

-- Reduction OeisA259667.conjecture_2.R1.H2.R2 of step OeisA259667.conjecture_2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA259667_conjecture_2_R1_H2_R2

/-- For exponents coprime to 3, test the 46 least significant digits first. -/
def H1 : Prop :=
  ∀ j : ℕ, 3 ^ 45 < j → ¬ 3 ∣ j →
    2 ∉ Nat.digits 3 (4 ^ (j % 3 ^ 45) % 3 ^ 46) →
    2 ∈ Nat.digits 3 (4 ^ j / 3 ^ 46)

/-- For exponents `3 ^ v * w` with positive valuation `v`, shift the cutoff by `v`. -/
def H2 : Prop :=
  ∀ v w : ℕ, 0 < v → ¬ 3 ∣ w → 3 ^ 45 < 3 ^ v * w →
    2 ∉ Nat.digits 3 (4 ^ (3 ^ v * (w % 3 ^ 45)) % 3 ^ (v + 46)) →
    2 ∈ Nat.digits 3 (4 ^ (3 ^ v * w) / 3 ^ (v + 46))

private theorem power_mod_period (d j : ℕ) :
    4 ^ j % 3 ^ (d + 1) = 4 ^ (j % 3 ^ d) % 3 ^ (d + 1) := by
  have hm : 1 < (3 : ℕ) ^ (d + 1) :=
    Nat.one_lt_pow (Nat.succ_ne_zero d) (by decide)
  have hperiod : 4 ^ 3 ^ d % 3 ^ (d + 1) = 1 := by
    have h := Nat.pow_totient_mod_eq_one (x := 2) hm
      ((by decide : Nat.Coprime 2 3).pow_right (d + 1))
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3),
      Nat.mul_comm, pow_mul] at h
    exact h
  calc
    4 ^ j % 3 ^ (d + 1) =
        ((4 ^ 3 ^ d) ^ (j / 3 ^ d) * 4 ^ (j % 3 ^ d)) % 3 ^ (d + 1) := by
      conv_lhs => rw [← Nat.div_add_mod j (3 ^ d), pow_add, pow_mul]
    _ = _ := by
      rw [Nat.mul_mod, Nat.pow_mod (4 ^ 3 ^ d), hperiod, one_pow,
        Nat.mod_eq_of_lt hm, one_mul, Nat.mod_mod]

private theorem mem_digits_of_blocks {n k : ℕ}
    (h : 2 ∈ Nat.digits 3 (n % 3 ^ k) ∨ 2 ∈ Nat.digits 3 (n / 3 ^ k)) :
    2 ∈ Nat.digits 3 n := by
  by_cases hn : n / 3 ^ k = 0
  · have he : n % 3 ^ k = n := by
      simpa only [hn, mul_zero, zero_add] using Nat.div_add_mod n (3 ^ k)
    simpa [hn, he] using h
  · have hlen : (Nat.digits 3 (n % 3 ^ k)).length ≤ k := by
      by_cases hr : n % 3 ^ k = 0
      · simp [hr]
      rw [Nat.length_digits _ _ (by decide) hr]
      exact (Nat.log_lt_iff_lt_pow (by decide) hr).mpr (Nat.mod_lt _ (by positivity))
    have hblocks := Nat.digits_append_zeroes_append_digits
      (b := 3) (k := k - (Nat.digits 3 (n % 3 ^ k)).length)
      (n := n % 3 ^ k) (by decide : 1 < 3)
      (Nat.pos_of_ne_zero hn)
    rw [Nat.add_sub_of_le hlen, add_comm (n % 3 ^ k), Nat.div_add_mod] at hblocks
    rw [← hblocks]
    rcases h with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_2_R1.H2 := by
  intro h1 h2 j hj
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let v := padicValNat 3 j
  obtain ⟨w, hw⟩ : 3 ^ v ∣ j := pow_padicValNat_dvd
  have hw3 : ¬ 3 ∣ w := by
    rintro ⟨t, rfl⟩
    have hj0 : j ≠ 0 := by omega
    apply pow_succ_padicValNat_not_dvd (p := 3) hj0
    exact ⟨t, by simpa only [v, pow_succ, mul_assoc] using hw⟩
  rcases Nat.eq_zero_or_pos v with hv | hv
  · have hjw : j = w := by simpa only [hv, pow_zero, one_mul] using hw
    have hs := power_mod_period 45 j
    apply mem_digits_of_blocks (k := 46)
    rw [hs]
    by_cases h : 2 ∈ Nat.digits 3 (4 ^ (j % 3 ^ 45) % 3 ^ 46)
    · exact Or.inl h
    · exact Or.inr (h1 j hj (hjw ▸ hw3) h)
  · have hs := power_mod_period (v + 45) j
    have hr : j % 3 ^ (v + 45) = 3 ^ v * (w % 3 ^ 45) := by
      rw [hw, pow_add, Nat.mul_mod_mul_left]
    rw [hr] at hs
    apply mem_digits_of_blocks (k := v + 46)
    rw [hs]
    by_cases h : 2 ∈ Nat.digits 3 (4 ^ (3 ^ v * (w % 3 ^ 45)) % 3 ^ (v + 46))
    · exact Or.inl h
    · apply Or.inr
      rw [hw] at hj ⊢
      exact h2 v w hv hw3 hj h

end OMA.R_OeisA259667_conjecture_2_R1_H2_R2
