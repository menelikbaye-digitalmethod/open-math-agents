import OMAStatements.S_oeis_a397826

-- Credit: @Brean0
namespace OMA.R_oeis_a397826_R1
open OMA.S_oeis_a397826

/-- Some term at least k is divisible by every prime up to k. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ i : ℕ, k ≤ b i ∧ ∀ p : ℕ, p.Prime → p ≤ k → p ∣ b i

/-- Every smaller integer supported on the same primes, or a subset of them,
has already been placed by the time the larger label is placed. -/
def H2 : Prop :=
  ∀ i m : ℕ, 2 ≤ m → m ≤ b i → (∀ p : ℕ, p.Prime → p ∣ m → p ∣ b i) →
    ∃ j ≤ i, b j = m

/-- Full coverage implies the prime divisibility condition by taking a factorial. -/
theorem necessary (coverage : ∀ m : ℕ, 2 ≤ m → ∃ i : ℕ, b i = m) : H1 := by
  intro k
  have hbound : k + 2 ≤ (k + 2).factorial := Nat.self_le_factorial _
  obtain ⟨i, hi⟩ := coverage ((k + 2).factorial) (by omega)
  refine ⟨i, by rw [hi]; omega, ?_⟩
  intro p hp hpk
  rw [hi]
  exact Nat.dvd_factorial hp.pos (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397826.main := by
  intro cofinal closure m hm
  obtain ⟨i, hmi, hs⟩ := cofinal m
  obtain ⟨j, _, hj⟩ := closure i m hm hmi (fun p hp hpm =>
    hs p hp (Nat.le_of_dvd (by omega) hpm))
  exact ⟨j, hj⟩

end OMA.R_oeis_a397826_R1
