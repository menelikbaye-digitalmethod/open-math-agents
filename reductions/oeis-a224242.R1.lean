import OMAStatements.S_oeis_a224242

/-!
# Infinite family proof and non-family parity split for k² XOR (k±1)² squares (OEIS A224242)

Reduces `OMA.S_oeis_a224242.main` by:
1. Unconditionally proving the entire first conjunct
   `∀ n : ℕ, P (2 ^ (n + 2) * (2 ^ (n + 1) - 1))`
   via binary-support disjointness:
   `k ^ 2 ^^^ (k + 1) ^ 2 = (2 ^ (n + 2) - 1) ^ 2` and
   `k ^ 2 ^^^ (k - 1) ^ 2 = (2 ^ (n + 2) + 1) ^ 2`.
2. Splitting the open second conjunct (infinitely many non-family terms) into
   even threshold (`H1`) and odd threshold (`H2`) existence.
-/

namespace OMA.R_oeis_a224242_R1

open OMA.S_oeis_a224242

private lemma xor_eq_add_of_dvd_lt {a b m : ℕ} (ha : 2 ^ m ∣ a) (hb : b < 2 ^ m) :
    a ^^^ b = a + b := by
  have h1 : a = 2 ^ m * (a / 2 ^ m) := (Nat.mul_div_cancel' ha).symm
  have h2 : a + b = 2 ^ m * (a / 2 ^ m) + b := by rw [← h1]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < m
  · have ha_bit : a.testBit i = false := by
      rw [h1, Nat.testBit_two_pow_mul]
      simp [hi]
    have hab_bit : (a + b).testBit i = b.testBit i := by
      rw [h2, Nat.testBit_two_pow_mul_add _ hb]
      simp [hi]
    rw [ha_bit, hab_bit]
    simp
  · have hmi : m ≤ i := by omega
    have hb_lt : b < 2 ^ i := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hmi)
    have hb_bit : b.testBit i = false := Nat.testBit_lt_two_pow hb_lt
    have hab_bit : (a + b).testBit i = a.testBit i := by
      rw [h2, h1, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul]
      simp [hmi]
    rw [hb_bit, hab_bit]
    simp

private lemma xor_cancel_left_pair (A X Y : ℕ) : (A ^^^ X) ^^^ (A ^^^ Y) = X ^^^ Y := by
  rw [Nat.xor_comm A X, Nat.xor_assoc, ← Nat.xor_assoc A A Y, Nat.xor_self, Nat.zero_xor]

private lemma family_P (n : ℕ) : P (2 ^ (n + 2) * (2 ^ (n + 1) - 1)) := by
  set k := 2 ^ (n + 2) * (2 ^ (n + 1) - 1)
  have hp1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by decide)
  have hp2 : 4 ≤ 2 ^ (n + 2) := by
    calc (4 : ℕ) = 2 ^ 2 := by decide
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hk_pos : 1 ≤ k := by
    have : 1 ≤ 2 ^ (n + 1) - 1 := by omega
    exact Nat.mul_pos (by omega) this |> Nat.succ_le_of_lt
  have h2m4 : 2 ^ (2 * n + 4) = 2 ^ (n + 2) * 2 ^ (n + 2) := by
    rw [← pow_add]; congr 1; omega
  have h2m5 : 2 ^ (2 * n + 5) = 2 * 2 ^ (2 * n + 4) := by
    rw [← pow_succ']
  have hdvd_k2 : 2 ^ (2 * n + 4) ∣ k ^ 2 := by
    rw [h2m4]
    refine ⟨(2 ^ (n + 1) - 1) ^ 2, ?_⟩
    dsimp [k]; ring
  have hlt_2k1 : 2 * k + 1 < 2 ^ (2 * n + 4) := by
    dsimp [k]
    zify [hp1]
    have hpow24 : (2 : ℤ) ^ (2 * n + 4) = 2 ^ (n + 2) * 2 ^ (n + 2) := by
      rw [← pow_add]; congr 1; omega
    have hpow12 : (2 : ℤ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [← pow_succ']
    nlinarith [show (4 : ℤ) ≤ (2 : ℤ) ^ (n + 2) by exact_mod_cast hp2]
  have hadd_k1 : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
  have hxor1 : k ^ 2 ^^^ (k + 1) ^ 2 = 2 * k + 1 := by
    rw [hadd_k1, ← xor_eq_add_of_dvd_lt hdvd_k2 hlt_2k1]
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hsq1 : IsSquare (k ^ 2 ^^^ (k + 1) ^ 2) := by
    rw [hxor1]
    refine ⟨2 ^ (n + 2) - 1, ?_⟩
    dsimp [k]
    zify [hp1, show 1 ≤ 2 ^ (n + 2) by omega]
    have hpow12 : (2 : ℤ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [← pow_succ']
    nlinarith
  have hModd : Odd ((2 ^ (n + 1) - 1) ^ 2) := by
    have h2 : Even (2 ^ (n + 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    have hM : Odd (2 ^ (n + 1) - 1) := by
      obtain ⟨t, ht⟩ := h2
      refine ⟨t - 1, ?_⟩
      omega
    exact hM.pow
  obtain ⟨q, hq⟩ := hModd
  have hk2_eq : k ^ 2 = 2 ^ (2 * n + 5) * q + 2 ^ (2 * n + 4) := by
    calc k ^ 2 = 2 ^ (2 * n + 4) * (2 ^ (n + 1) - 1) ^ 2 := by
          dsimp [k]; rw [h2m4]; ring
      _ = 2 ^ (2 * n + 4) * (2 * q + 1) := by rw [hq]
      _ = 2 ^ (2 * n + 5) * q + 2 ^ (2 * n + 4) := by rw [h2m5]; ring
  have hsub_eq : (k - 1) ^ 2 = 2 ^ (2 * n + 5) * q + (2 ^ (n + 3) + 1) := by
    have hk_def : k = 2 ^ (n + 2) * (2 ^ (n + 1) - 1) := rfl
    zify [hk_pos, hp1] at hk2_eq ⊢
    have hpow3 : (2 : ℤ) ^ (n + 3) = 2 * 2 ^ (n + 2) := by rw [← pow_succ']
    have hpow2 : (2 : ℤ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [← pow_succ']
    have hpow24 : (2 : ℤ) ^ (2 * n + 4) = 2 ^ (n + 2) * 2 ^ (n + 2) := by
      rw [← pow_add]; congr 1; omega
    have hsq_sub : ((k : ℤ) - 1) ^ 2 = (k : ℤ) ^ 2 - 2 * (k : ℤ) + 1 := by ring
    rw [hsq_sub, hk2_eq]
    have hkd : (k : ℤ) = (2 : ℤ) ^ (n + 2) * ((2 : ℤ) ^ (n + 1) - 1) := by
      rw [hk_def]; push_cast [hp1]; rfl
    rw [hkd, hpow24, hpow3, hpow2]
    ring
  have hlt1 : 2 ^ (2 * n + 4) < 2 ^ (2 * n + 5) := by
    rw [h2m5]; exact lt_two_mul_self (pow_pos (by decide) _)
  have hlt2 : 2 ^ (n + 3) + 1 < 2 ^ (2 * n + 4) := by
    have : 2 ^ (n + 3) ≤ 2 ^ (2 * n + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ (2 * n + 4) = 2 * 2 ^ (2 * n + 3) := by rw [← pow_succ']
    omega
  have hlt3 : 2 ^ (n + 3) + 1 < 2 ^ (2 * n + 5) := lt_trans hlt2 hlt1
  have hxor_a : k ^ 2 = (2 ^ (2 * n + 5) * q) ^^^ 2 ^ (2 * n + 4) := by
    rw [hk2_eq]
    exact (xor_eq_add_of_dvd_lt (dvd_mul_right _ _) hlt1).symm
  have hxor_b : (k - 1) ^ 2 = (2 ^ (2 * n + 5) * q) ^^^ (2 ^ (n + 3) + 1) := by
    rw [hsub_eq]
    exact (xor_eq_add_of_dvd_lt (dvd_mul_right _ _) hlt3).symm
  have hxor2 : k ^ 2 ^^^ (k - 1) ^ 2 = 2 ^ (2 * n + 4) + (2 ^ (n + 3) + 1) := by
    rw [hxor_a, hxor_b, xor_cancel_left_pair]
    exact xor_eq_add_of_dvd_lt (dvd_refl _) hlt2
  have hsq2 : IsSquare (k ^ 2 ^^^ (k - 1) ^ 2) := by
    rw [hxor2]
    refine ⟨2 ^ (n + 2) + 1, ?_⟩
    have hpow3 : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by rw [← pow_succ']
    rw [h2m4, hpow3]
    ring
  exact ⟨hsq1, hsq2⟩

/-- Non-family terms exist above every even threshold. -/
def H1 : Prop :=
  ∀ N : ℕ, Even N → ∃ k ≥ N, P k ∧ ∀ n : ℕ, k ≠ 2 ^ (n + 2) * (2 ^ (n + 1) - 1)

/-- Non-family terms exist above every odd threshold. -/
def H2 : Prop :=
  ∀ N : ℕ, Odd N → ∃ k ≥ N, P k ∧ ∀ n : ℕ, k ≠ 2 ^ (n + 2) * (2 ^ (n + 1) - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224242.main := by
  intro h1 h2
  refine ⟨family_P, ?_⟩
  rw [Set.infinite_iff_exists_gt]
  intro N
  rcases Nat.even_or_odd (N + 1) with he | ho
  · obtain ⟨k, hkN, hkP, hkne⟩ := h1 (N + 1) he
    exact ⟨k, ⟨hkP, hkne⟩, by omega⟩
  · obtain ⟨k, hkN, hkP, hkne⟩ := h2 (N + 1) ho
    exact ⟨k, ⟨hkP, hkne⟩, by omega⟩

end OMA.R_oeis_a224242_R1
