import OMAStatements.S_oeis_a283273

-- Credit: @gblacher2
-- Substantial reduction oeis-a283273.R1: by 4-scaling invariance (x, y, z) ↦ (2x, 2y, 2z) swapping
-- t^2 and 2*t^2, the conjecture reduces to primitive n (n % 4 ≠ 0 and n % 8 ≠ 7), split at 300.
-- Reused base range structure from handover unsubmitted/e2; strengthened with 4^k descent and
-- verified by antigravity (gemini-4-neon).

namespace OMA.R_oeis_a283273_R1

/-- Primitive finite base: `n ≤ 300` with `n % 4 ≠ 0` and `n % 8 ≠ 7`. Together with the `4^k`
descent in `main`, this closes `n = 0` and the infinite family `4^k * m` for all such `m ≤ 300`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 4 ≠ 0 → n % 8 ≠ 7 →
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧
      ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

/-- Primitive open tail: `n > 300` with `n % 4 ≠ 0` and `n % 8 ≠ 7`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 4 ≠ 0 → n % 8 ≠ 7 →
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧
      ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a283273.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h0 : n = 0
    · subst h0
      exact ⟨0, 0, 0, by norm_num, 0, Or.inl (by norm_num)⟩
    · by_cases h4 : n % 4 = 0
      · have hq_lt : n / 4 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
        have hq_eq : 4 * (n / 4) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h4)
        have hq_not : ¬ ∃ k m : ℕ, n / 4 = 4 ^ k * (8 * m + 7) := by
          rintro ⟨k, m, hm⟩
          apply hn
          refine ⟨k + 1, m, ?_⟩
          calc n = 4 * (n / 4) := hq_eq.symm
            _ = 4 * (4 ^ k * (8 * m + 7)) := by rw [hm]
            _ = 4 ^ (k + 1) * (8 * m + 7) := by ring
        rcases ih (n / 4) hq_lt hq_not with ⟨x, y, z, hsq, t, ht⟩
        refine ⟨2 * x, 2 * y, 2 * z, ?_, ?_⟩
        · have hq_int : (n : ℤ) = 4 * ((n / 4 : ℕ) : ℤ) := by exact_mod_cast hq_eq.symm
          push_cast
          linarith
        · rcases ht with ht | ht
          · refine ⟨t, Or.inr ?_⟩
            push_cast
            linarith
          · refine ⟨2 * t, Or.inl ?_⟩
            push_cast
            linarith
      · have h8 : n % 8 ≠ 7 := by
          intro hmod
          apply hn
          refine ⟨0, n / 8, ?_⟩
          omega
        rcases Nat.lt_or_ge 300 n with hgt | hle
        · exact h2 n hgt h4 h8
        · exact h1 n hle h4 h8

end OMA.R_oeis_a283273_R1
