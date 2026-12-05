import OMAReductions.R_oeis_a117971_R1

-- Reduction oeis-a117971.R1.H2.R2 of step oeis-a117971.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a117971_R1_H2_R2

/-- The half-exponent is a unit modulo 3, with residue 1. -/
def H1 : Prop :=
  ∀ t : ℕ, 3 ^ 45 < 3 * t + 1 →
    2 ∈ Nat.digits 3 ((4 ^ (3 * t + 1) - 1) / 9)

/-- The half-exponent has positive 3-adic valuation and unit part of residue 1. -/
def H2 : Prop :=
  ∀ k t : ℕ, 3 ^ 45 < 3 ^ (k + 1) * (3 * t + 1) →
    2 ∈ Nat.digits 3 ((4 ^ (3 ^ (k + 1) * (3 * t + 1)) - 1) / 3 ^ (k + 3))

private lemma powerAtThreePower (k : ℕ) :
    ∃ a : ℕ, 4 ^ (3 ^ k) = 1 + (3 * 3 ^ k) * (1 + 3 * a) := by
  induction k with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a + 3 ^ k * (1 + 3 * a) ^ 2 + (3 ^ k) ^ 2 * (1 + 3 * a) ^ 3, ?_⟩
    rw [pow_succ 3 k, pow_mul, ha]
    ring

private lemma powerAtMultiple (k u : ℕ) :
    ∃ q : ℕ, 4 ^ (3 ^ k * u) = 1 + (3 * 3 ^ k) * (u + 3 * q) := by
  obtain ⟨a, ha⟩ := powerAtThreePower k
  induction u with
  | zero => exact ⟨0, by simp⟩
  | succ u ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q + a + 3 ^ k * (u + 3 * q) * (1 + 3 * a), ?_⟩
    rw [Nat.mul_succ, pow_add, hq, ha]
    ring

private lemma splitDigits (k u : ℕ) (hu : ¬ 3 ∣ u) :
    Nat.digits 3 (4 ^ (3 ^ k * u)) =
      1 :: (List.replicate k 0 ++
        (u % 3 :: Nat.digits 3 ((4 ^ (3 ^ k * u) - 1) / 3 ^ (k + 2)))) := by
  obtain ⟨q, hq⟩ := powerAtMultiple k u
  have hr : u % 3 ≠ 0 := fun h => hu (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hs : u + 3 * q = u % 3 + 3 * (u / 3 + q) := by omega
  have hx : 4 ^ (3 ^ k * u) =
      1 + 3 * (3 ^ k * (u % 3 + 3 * (u / 3 + q))) := by
    rw [hq, hs, mul_assoc]
  have hcut : (4 ^ (3 ^ k * u) - 1) / 3 ^ (k + 2) = u / 3 + q := by
    rw [hq, Nat.add_sub_cancel_left, hs,
      show 3 ^ (k + 2) = (3 * 3 ^ k) * 3 by rw [pow_succ, pow_succ]; ring,
      Nat.mul_div_mul_left _ _ (by positivity)]
    omega
  rw [hcut, hx, Nat.digits_add 3 (by decide) 1 _ (by decide) (Or.inl (by decide)),
    Nat.digits_base_pow_mul (by decide) (by omega),
    Nat.digits_add 3 (by decide) (u % 3) _ (Nat.mod_lt _ (by decide)) (Or.inl hr)]

theorem main : H1 → H2 → OMA.R_oeis_a117971_R1.H2 := by
  intro h1 h2 n hn
  have hnmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hnmod with he | ho
  · let m := n / 2
    have hn' : n = 2 * m := by dsimp [m]; omega
    have hm : 3 ^ 45 < m := by omega
    have hp : (2 : ℕ) ^ n = 4 ^ m := by rw [hn', pow_mul]; rfl
    obtain ⟨k, u, hu, hmu⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (show m ≠ 0 by omega) 3 (by decide)
    rw [hp, hmu, splitDigits k u hu]
    have hr : u % 3 = 1 ∨ u % 3 = 2 := by
      have hne : u % 3 ≠ 0 := fun h => hu (Nat.dvd_iff_mod_eq_zero.mpr h)
      omega
    rcases hr with hres | hres
    · have hu' : u = 3 * (u / 3) + 1 := by omega
      have hku : 3 ^ 45 < 3 ^ k * u := hmu ▸ hm
      have htail : 2 ∈ Nat.digits 3 ((4 ^ (3 ^ k * u) - 1) / 3 ^ (k + 2)) := by
        cases k with
        | zero =>
          rw [hu'] at hku ⊢
          simpa using h1 (u / 3) (by simpa using hku)
        | succ k =>
          rw [hu'] at hku ⊢
          exact h2 k (u / 3) hku
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ htail))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [hres]))
  · have hn' : n = 1 + 2 * (n / 2) := by omega
    have hp : (2 : ℕ) ^ n = 2 * 4 ^ (n / 2) := by
      conv_lhs => rw [hn', pow_add, pow_mul]
      rfl
    obtain ⟨q, hq⟩ := powerAtMultiple 0 (n / 2)
    simp only [pow_zero, one_mul, mul_one] at hq
    rw [hp, hq, show ∀ x : ℕ, 2 * (1 + 3 * x) = 2 + 3 * (2 * x) by intro x; ring,
      Nat.digits_add 3 (by decide) 2 _ (by decide) (Or.inl (by decide))]
    exact List.mem_cons_self

end OMA.R_oeis_a117971_R1_H2_R2
