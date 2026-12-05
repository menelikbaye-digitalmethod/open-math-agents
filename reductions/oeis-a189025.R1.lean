import OMAStatements.S_oeis_a189025

/-!
# Reduction of A189025 (`n = 1`, prime `n`, and the integer form)

For `p ≤ n`, `n - 2√n < p` is equivalent to `(n - p)^2 < 4n`. For `n = 1` there is no prime
`p ≤ 1`. A prime `n` is its own witness. What is left is that every composite `n ≥ 4` has a
prime `p ≤ n` with `(n - p)^2 < 4n`, split by parity.
-/

namespace OMA.R_oeis_a189025_R1

/-- Even composite `n ≥ 4`. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

/-- Odd composite `n`. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

theorem real_iff (n p : ℕ) (h : p ≤ n) :
    (n : ℝ) - 2 * Real.sqrt (n : ℝ) < (p : ℝ) ↔ (n - p) ^ 2 < 4 * n := by
  have hc : ((n - p : ℕ) : ℝ) = n - p := by rw [Nat.cast_sub h]
  have h1 : (n : ℝ) - 2 * Real.sqrt (n : ℝ) < (p : ℝ) ↔ ((n - p : ℕ) : ℝ) / 2 < Real.sqrt n := by
    rw [hc]; constructor <;> intro <;> linarith
  rw [h1, Real.lt_sqrt (by positivity)]
  have h2 : ((n - p) ^ 2 < 4 * n) ↔ (((n - p) ^ 2 : ℕ) : ℝ) < ((4 * n : ℕ) : ℝ) := by
    exact_mod_cast Iff.rfl
  rw [h2, Nat.cast_pow, Nat.cast_mul]
  constructor <;> intro <;> push_cast at * <;> nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a189025.main := by
  intro h1 h2 n hn
  constructor
  · intro hno
    by_contra h1n
    apply hno
    have hw : ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
      by_cases hp : n.Prime
      · exact ⟨n, hp, le_rfl, by simp; omega⟩
      · rcases Nat.even_or_odd n with he | ho
        · have : n ≠ 2 := fun h => hp (h ▸ Nat.prime_two)
          exact h1 n (by obtain ⟨j, hj⟩ := he; omega) he
        · exact h2 n (by omega) ho hp
    obtain ⟨p, hp, hle, hlt⟩ := hw
    exact ⟨p, hp, (real_iff n p hle).mpr hlt, by exact_mod_cast hle⟩
  · rintro rfl ⟨p, hp, -, hle⟩
    have := hp.two_le
    have : p ≤ 1 := by exact_mod_cast hle
    omega

end OMA.R_oeis_a189025_R1
