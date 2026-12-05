import OMAReductions.R_oeis_a099019_R1

-- Reduction oeis-a099019.R1.H2.R1 of step oeis-a099019.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a099019_R1_H2_R1

/-- Signed primes in the class 1 modulo 6 at distance `12 * n + 6`. -/
def H1 : Prop :=
  ∀ n : ℤ, 0 < n →
    ∃ a : ℤ, (6 * a + 1).natAbs.Prime ∧ (6 * (a + 2 * n + 1) + 1).natAbs.Prime

/-- Sums in the same signed prime class, after accounting for the prime 3. -/
def H2 : Prop :=
  ∀ n : ℤ, ¬ (12 * n - 1).natAbs.Prime → ¬ (12 * n + 5).natAbs.Prime →
    ∃ a : ℤ, (6 * a + 1).natAbs.Prime ∧ (6 * (2 * n - a) + 1).natAbs.Prime

private theorem of_signed_sum {x y : ℤ} {k : ℕ}
    (hx : x.natAbs.Prime) (hy : y.natAbs.Prime) (hk : (x + y).natAbs = k) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  have hsum := Int.natAbs_eq_iff.mp hk
  have h : x.natAbs + y.natAbs = k ∨ x.natAbs - y.natAbs = k ∨
      y.natAbs - x.natAbs = k := by
    rcases Int.natAbs_eq x with hx' | hx' <;>
      rcases Int.natAbs_eq y with hy' | hy' <;> omega
  rcases h with h | h | h
  · exact ⟨x.natAbs, y.natAbs, hx, hy, Or.inl h⟩
  · exact ⟨x.natAbs, y.natAbs, hx, hy, Or.inr h⟩
  · exact ⟨y.natAbs, x.natAbs, hy, hx, Or.inr h⟩

theorem main : H1 → H2 → OMA.R_oeis_a099019_R1.H2 := by
  intro h1 h2 k hk hk4
  by_cases hk6 : k = 6
  · subst k
    exact ⟨3, 3, Nat.prime_three, Nat.prime_three, Or.inl rfl⟩
  suffices h : ∃ x y : ℤ, x.natAbs.Prime ∧ y.natAbs.Prime ∧ (x + y).natAbs = k by
    obtain ⟨x, y, hx, hy, hxy⟩ := h
    exact of_signed_sum hx hy hxy
  by_cases hk12 : k % 12 = 6
  · let n : ℤ := (k : ℤ) / 12
    have hkn : 12 * n + 6 = (k : ℤ) := by
      dsimp [n]
      omega
    obtain ⟨a, ha, hb⟩ := h1 n (by omega)
    refine ⟨6 * (a + 2 * n + 1) + 1, -(6 * a + 1), hb, ?_, ?_⟩
    · simpa only [Int.natAbs_neg] using ha
    · exact Int.natAbs_eq_iff.mpr (Or.inl (by omega))
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (12 * n + 2).natAbs = k := by
    rcases (by omega : k % 12 = 2 ∨ k % 12 = 10) with h | h
    · exact ⟨(k : ℤ) / 12, Int.natAbs_eq_iff.mpr (Or.inl (by omega))⟩
    · exact ⟨-((k : ℤ) / 12) - 1, Int.natAbs_eq_iff.mpr (Or.inr (by omega))⟩
  by_cases hm : (12 * n - 1).natAbs.Prime
  · refine ⟨12 * n - 1, 3, hm, Nat.prime_three, ?_⟩
    rwa [show 12 * n - 1 + 3 = 12 * n + 2 by omega]
  by_cases hp : (12 * n + 5).natAbs.Prime
  · refine ⟨12 * n + 5, -3, hp, by norm_num, ?_⟩
    rwa [show 12 * n + 5 + -3 = 12 * n + 2 by omega]
  obtain ⟨a, ha, hb⟩ := h2 n hm hp
  refine ⟨6 * a + 1, 6 * (2 * n - a) + 1, ha, hb, ?_⟩
  rwa [show 6 * a + 1 + (6 * (2 * n - a) + 1) = 12 * n + 2 by omega]

end OMA.R_oeis_a099019_R1_H2_R1
