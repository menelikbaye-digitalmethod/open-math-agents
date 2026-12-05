import OMAStatements.S_oeis_a257856

-- Reduction oeis-a257856.R1: square gaps on primitive prime-index rays.
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a257856_R1

open OMA.S_oeis_a257856

/-- An integer ratio whose first pair has no square gap needs a positive even square
gap at a larger scale. The first scale is handled directly in the reduction. -/
def H1 : Prop :=
  ∀ a : ℕ, 1 < a → ¬ IsSquare (prime a - 2) →
    ∃ k t : ℕ, 2 ≤ k ∧ 0 < t ∧ prime (a * k) - prime k = 4 * t ^ 2

/-- A reduced noninteger ratio has two odd primes at every scale. Its gap therefore
has to be four times a positive square. -/
def H2 : Prop :=
  ∀ a b : ℕ, 2 ≤ b → b < a → a.Coprime b →
    ∃ k t : ℕ, 0 < k ∧ 0 < t ∧ prime (a * k) - prime (b * k) = 4 * t ^ 2

theorem square_of_four_mul_sq {d t : ℕ} (h : d = 4 * t ^ 2) : IsSquare d :=
  ⟨2 * t, by rw [h]; ring⟩

theorem integer_ray (h1 : H1) {a : ℕ} (ha : 1 < a) :
    ∃ k : ℕ, 0 < k ∧ IsSquare (prime (a * k) - prime k) := by
  by_cases h : IsSquare (prime a - 2)
  · have hp : prime 1 = 2 := Nat.nth_prime_zero_eq_two
    exact ⟨1, by decide, by simpa only [Nat.mul_one, hp] using h⟩
  · obtain ⟨k, t, hk, _, ht⟩ := h1 a ha h
    exact ⟨k, by omega, square_of_four_mul_sq ht⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257856.main := by
  intro h1 h2
  constructor
  · intro n hn
    by_cases h : n = 1
    · subst n
      exact ⟨1, le_rfl, by simp⟩
    · obtain ⟨k, hk, hs⟩ := integer_ray h1 (a := n) (by omega)
      exact ⟨k, by omega, by simpa only [Nat.mul_comm k n] using hs⟩
  · intro r hr
    let a := r.num.natAbs
    let b := r.den
    have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr (by linarith)
    have ha : (a : ℚ) = (r.num : ℚ) := by
      change (r.num.natAbs : ℚ) = (r.num : ℚ)
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum]
    have hrepr : r = (a : ℚ) / b := by rw [ha, Rat.num_div_den]
    have hb : 0 < b := r.den_pos
    have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
    have hba : b < a := by
      have hlt := (lt_div_iff₀ hbQ).mp (hrepr ▸ hr)
      exact_mod_cast (one_mul (b : ℚ) ▸ hlt)
    have hcop : a.Coprime b := r.reduced
    have hwitness : ∃ k : ℕ, 0 < k ∧ IsSquare (prime (a * k) - prime (b * k)) := by
      by_cases hb1 : b = 1
      · obtain ⟨k, hk, hs⟩ := integer_ray h1 (a := a) (by omega)
        exact ⟨k, hk, by simpa only [hb1, Nat.one_mul] using hs⟩
      · obtain ⟨k, t, hk, _, ht⟩ := h2 a b (by omega) hba hcop
        exact ⟨k, hk, square_of_four_mul_sq ht⟩
    obtain ⟨k, hk, hs⟩ := hwitness
    refine ⟨a * k, b * k, Nat.mul_pos hb hk, Nat.mul_lt_mul_of_pos_right hba hk, ?_, hs⟩
    have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [hrepr, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hkQ]

end OMA.R_oeis_a257856_R1
