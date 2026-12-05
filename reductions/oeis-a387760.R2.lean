import OMAStatements.S_oeis_a387760

namespace OMA.R_oeis_a387760_R2

/-- No `k = 0 mod 4` with `k >= 8` makes both `64 * 3 ^ k - 1` and `64 * 3 ^ k + 1` prime. -/
def H1 : Prop := ∀ k : ℕ, 8 ≤ k → k % 4 = 0 →
  ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime)

/-- The same for `k = 1 mod 4`. -/
def H2 : Prop := ∀ k : ℕ, 8 ≤ k → k % 4 = 1 →
  ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime)

/-- The same for `k = 3 mod 4`. -/
def H3 : Prop := ∀ k : ℕ, 8 ≤ k → k % 4 = 3 →
  ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime)

lemma small (k : ℕ) (hk : k ≤ 7) :
    (((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime) ↔ (k = 1 ∨ k = 7)) := by
  interval_cases k <;> norm_num

/-- The class `k = 2 mod 4` is always composite: 5 divides `64 * 3 ^ k - 1`. -/
lemma class2 (k : ℕ) (hk : 8 ≤ k) (h : k % 4 = 2) : ¬ (64 * 3 ^ k - 1).Prime := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 4 * t + 2 := ⟨k / 4, by omega⟩
  have hmod : 3 ^ (4 * t + 2) % 5 = 4 := by
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hbig : 575 ≤ 64 * 3 ^ (4 * t + 2) - 1 := by
    have : 9 ≤ 3 ^ (4 * t + 2) := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (4 * t + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hdvd : 5 ∣ 64 * 3 ^ (4 * t + 2) - 1 := by omega
  intro hp
  rcases (Nat.dvd_prime hp).1 hdvd with h5 | h5 <;> omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a387760.main := by
  intro h1 h2 h3
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    by_cases hk : k ≤ 7
    · exact (small k hk).1 h
    · exfalso
      have hk8 : 8 ≤ k := by omega
      have : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases this with c | c | c | c
      · exact h1 k hk8 c h
      · exact h2 k hk8 c h
      · exact class2 k hk8 c h.1
      · exact h3 k hk8 c h
  · intro h
    exact (small k (by omega)).2 h

end OMA.R_oeis_a387760_R2
