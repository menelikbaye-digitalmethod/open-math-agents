import OMAStatements.S_oeis_a014688

/-!
The composite-run conjunct follows from the strings of congruent primes theorem of
D. K. L. Shiu (J. London Math. Soc. 61 (2000), 359–373,
https://doi.org/10.1112/S0024610799007863). A factorial modulus makes each offset
produce its own strict divisor after aligning the starting index.
-/

namespace OMA.R_oeis_a014688_R2

/-- The prime terms occur at unbounded indices. -/
def H1 : Prop :=
  {n : ℕ | 1 ≤ n ∧ (Nat.nth Nat.Prime (n - 1) + n).Prime}.Infinite

/-- Shiu's strings theorem specialized to residue 1. -/
def H2 : Prop :=
  ∀ q length : ℕ, 3 ≤ q → ∃ a : ℕ, 1 ≤ a ∧
    ∀ j < length, Nat.ModEq q (Nat.nth Nat.Prime (a + j - 1)) 1

/-- A suitably aligned subblock gives a different proper divisor at each offset. -/
theorem composite_runs (strings : H2) :
    ∀ L : ℕ, ∃ n : ℕ, 1 ≤ n ∧
      ∀ j < L, ¬ (Nat.nth Nat.Prime (n + j - 1) + (n + j)).Prime := by
  intro L
  let q := (L + 3).factorial
  have hqL : L + 3 < q := Nat.lt_factorial_self (by omega)
  have hq : 3 ≤ q := by omega
  obtain ⟨a, ha, haBlock⟩ := strings q (2 * q + L + 2) hq
  let n := q * (a / q + 2) + 1
  have haDiv := Nat.mod_add_div a q
  have haMod := Nat.mod_lt a (by omega : 0 < q)
  have hnExpand : n = q * (a / q) + 2 * q + 1 := by
    dsimp [n]
    rw [Nat.mul_add, Nat.mul_comm q 2]
  have hn : a ≤ n := by omega
  have hnLarge : q < n := by omega
  have hnBound : n ≤ a + 2 * q + 1 := by omega
  have hnMod : Nat.ModEq q n 1 := Nat.ModEq.modulus_mul_add
  refine ⟨n, by omega, ?_⟩
  intro j hj hPrime
  have hjBlock : n - a + j < 2 * q + L + 2 := by omega
  have hIndex : a + (n - a + j) - 1 = n + j - 1 := by omega
  have hPrimeMod := haBlock (n - a + j) hjBlock
  rw [hIndex] at hPrimeMod
  have hSumMod : Nat.ModEq q (Nat.nth Nat.Prime (n + j - 1) + (n + j)) (j + 2) := by
    simpa only [show 1 + (1 + j) = j + 2 by omega] using hPrimeMod.add (hnMod.add_right j)
  have hjDvd : j + 2 ∣ q := Nat.dvd_factorial (by omega) (by omega)
  have hZero : Nat.ModEq (j + 2) (j + 2) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hDvd : j + 2 ∣ Nat.nth Nat.Prime (n + j - 1) + (n + j) :=
    Nat.modEq_zero_iff_dvd.mp ((hSumMod.of_dvd hjDvd).trans hZero)
  rcases hPrime.eq_one_or_self_of_dvd (j + 2) hDvd with h | h <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a014688.main := by
  intro h1 h2
  exact ⟨h1, composite_runs h2⟩

end OMA.R_oeis_a014688_R2
