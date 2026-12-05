import OMAStatements.S_oeis_a186267

-- Reduction oeis-a186267.R1 of A186267: a(n) = b_f(n) where f is the 3-periodic sequence [-1,1,5] (see comments).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a186267_R1

open OMA.S_oeis_a186267

private lemma recurrence_step {k : ℕ} (hk : 2 ≤ k) :
    u k = |u (k - 1) - (Int.gcd (u (k - 1)) ((k : ℤ) + f k) : ℤ)| := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, k = b + 2 := ⟨k - 2, by omega⟩
  rw [show b + 2 - 1 = b + 1 by omega, u, Nat.cast_add, Nat.cast_ofNat]

/-- At each relevant zero, the sequence has a terminal run of unit decrements
long enough to test common prime divisors through all three phases. -/
def H1 : Prop :=
  ∀ n : ℕ, 14 ≤ n → let t := a n
    7 ≤ t ∧ 3 * Nat.sqrt (t + 6) < t ∧
      ∀ j : ℕ, j ≤ 3 * Nat.sqrt (t + 6) → u (t - j) = (j : ℤ)

/-- Recognize a prime triple from coprimality tests in the three periodic phases. -/
def H2 : Prop :=
  ∀ t : ℕ, 7 ≤ t → 3 * Nat.sqrt (t + 6) < t →
    (∀ j : ℕ, 1 ≤ j → j ≤ 3 * Nat.sqrt (t + 6) →
      j.Coprime (((t - j + 1 : ℕ) : ℤ) + f (t - j + 1)).natAbs) →
    t.Prime ∧ (t + 2).Prime ∧ (t + 6).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186267.main := by
  intro hRun hTest n hn
  obtain ⟨ht, hLength, hRun⟩ := hRun n hn
  apply hTest (a n) ht hLength
  intro j hj hjLength
  let k := a n - j + 1
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hBefore : u (k - 1) = (j : ℤ) := by
    simpa only [k, Nat.add_sub_cancel] using hRun j hjLength
  have hAfter : u k = ((j - 1 : ℕ) : ℤ) := by
    have hIndex : k = a n - (j - 1) := by dsimp [k]; omega
    rw [hIndex]
    exact hRun (j - 1) (by omega)
  have hstep := recurrence_step hk
  rw [hBefore, hAfter, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] at hstep
  let d := j.gcd (((k : ℤ) + f k).natAbs)
  have hD : d ≤ j := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  change ((j - 1 : ℕ) : ℤ) = |(j : ℤ) - (d : ℤ)| at hstep
  rw [abs_of_nonneg (by omega)] at hstep
  change d = 1
  omega

end OMA.R_oeis_a186267_R1
