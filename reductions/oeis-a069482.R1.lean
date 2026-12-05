import OMAStatements.S_oeis_a069482

-- Reduction oeis-a069482.R1 of A069482: a(n) = prime(n+1)^2 - prime(n)^2.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The conjecture asks that every value m of sopfr (m >= 2, since sopfr k >= 2 for k >= 2) outside
{2,3,4,6,7,10,13,15} equals sopfr (a n) for some n. It has a finite part and an open part.

* H1, finite: every m with 2 <= m <= 45 outside the excluded set is hit. Explicit witnesses exist
  with n <= 204 (primes at most 1259). A complete search shows that the m <= 45 never hit are exactly
  the excluded ones, since sopfr x = m forces x <= 3^(m/3).
* H2, open: every m > 45 is hit.

`main` proves sopfr k >= 2 for k >= 2 (the head of `primeFactorsList`) and splits on m <= 45.
-/

namespace OMA.R_oeis_a069482_R1

/-- Finite part: every m in [2, 45] outside the excluded set is sopfr (a n) for some n >= 1. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 45 → m ∉ OMA.S_oeis_a069482.excluded →
    ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a069482.sopfr (OMA.S_oeis_a069482.a n) = m

/-- Open part: every m > 45 is sopfr (a n) for some n >= 1. -/
def H2 : Prop :=
  ∀ m : ℕ, 45 < m →
    ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a069482.sopfr (OMA.S_oeis_a069482.a n) = m

theorem sopfr_ge_two (k : ℕ) (hk : 2 ≤ k) : 2 ≤ OMA.S_oeis_a069482.sopfr k := by
  unfold OMA.S_oeis_a069482.sopfr
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [Nat.primeFactorsList_add_two, List.sum_cons]
  have := (Nat.minFac_prime (by omega : j + 2 ≠ 1)).two_le
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069482.main := by
  intro h1 h2 m ⟨k, hk, hm⟩ hex
  by_cases hle : m ≤ 45
  · exact h1 m (hm ▸ sopfr_ge_two k hk) hle hex
  · exact h2 m (by omega)

end OMA.R_oeis_a069482_R1
