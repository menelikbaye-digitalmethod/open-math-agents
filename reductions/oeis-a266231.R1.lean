import OMAStatements.S_oeis_a266231

-- Credit: @gblacher2

namespace OMA.R_oeis_a266231_R1

/-- Positive inputs up to 512. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 512 → 0 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 = n + y ^ 3 + z ^ 3

/-- Larger inputs with no nontrivial sixth-power divisor which are outside the
progression represented by the polynomial identity below. -/
def H2 : Prop :=
  ∀ n : ℕ, 512 < n → (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n) →
    (¬ ∃ t : ℕ, n = 192 * t + 464) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 = n + y ^ 3 + z ^ 3

lemma scale (k m : ℕ) (hk : 0 < k)
    (h : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 = m + y ^ 3 + z ^ 3) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 = k ^ 6 * m + y ^ 3 + z ^ 3 := by
  obtain ⟨x, y, z, hx, hy, hz, heq⟩ := h
  refine ⟨k ^ 3 * x, k ^ 2 * y, k ^ 2 * z, by positivity, by positivity, by positivity, ?_⟩
  calc
    (k ^ 3 * x) ^ 2 = k ^ 6 * x ^ 2 := by ring
    _ = k ^ 6 * m + (k ^ 2 * y) ^ 3 + (k ^ 2 * z) ^ 3 := by rw [heq]; ring

lemma progression (t : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 = 192 * t + 464 + y ^ 3 + z ^ 3 := by
  refine ⟨4 * (t + 2) ^ 3 + 12 * (t + 2) + 12, 2 * (t + 2) ^ 2 + 2 * (t + 2) + 4,
    2 * (t + 2) * (t + 1), by positivity, by positivity, by positivity, ?_⟩
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266231.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n ≤ 512
    · exact h1 n hsmall hn
    · by_cases hp : ∃ t : ℕ, n = 192 * t + 464
      · obtain ⟨t, rfl⟩ := hp
        exact progression t
      · by_cases hd : ∃ k : ℕ, 1 < k ∧ k ^ 6 ∣ n
        · obtain ⟨k, hk, m, rfl⟩ := hd
          have hm : 0 < m := by
            by_contra! h
            have : m = 0 := by omega
            simp [this] at hn
          have hpow : 1 < k ^ 6 := by
            calc
              1 = (1 : ℕ) ^ 6 := by decide
              _ < k ^ 6 := by gcongr
          have hmn : m < k ^ 6 * m := by
            simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hpow hm
          exact scale k m (by omega) (ih m hmn hm)
        · exact h2 n (by omega) (fun k hk hdiv => hd ⟨k, hk, hdiv⟩) hp

end OMA.R_oeis_a266231_R1
