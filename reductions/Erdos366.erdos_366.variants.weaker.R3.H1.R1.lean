import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R3

-- Reduction Erdos366.erdos_366.variants.weaker.R3.H1.R1 of step Erdos366.erdos_366.variants.weaker.R3.H1
-- Credit: @Saschadss

/-!
# Canonical Cubefree Thue Equation Reduction of the Mordell Curve Step `R3.H1` (Erdős Problem 366)

Reduces `Erdos366.erdos_366.variants.weaker.R3.H1` (integral points on `w^2 = D z^3 + 1` with
`32 ∣ D z^3` and odd-prime radical divisibility) into two clean components:

* `H1` (Cubefree Mordell parameter normalization, standalone provable theorem):
  factoring prime cubes out of `D₀` into `z₀` preserves `D * z^3 = D₀ * z₀^3` and odd-prime
  radical divisibility while making `D` cubefree.
* `H2` (Canonical cubefree Thue unit-gap equation `A * X^3 + 1 = B * Y^3`):
  eliminates the quadratic parameter `w` and the `2`-adic factor `32`, splitting the Mordell
  product into two coprime cubefree cubic terms with `rad(A) ∣ X` and `rad(B) ∣ Y`.
-/

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1

/-- Cubefree Mordell parameter normalization: any positive `(D₀, z₀)` satisfying
`∀ p ∈ D₀.primeFactors, p ≠ 2 → p ∣ z₀` normalizes to a cubefree `D > 0` and `z > 0` with
`D * z^3 = D₀ * z₀^3` and the same odd-prime divisibility into `z`. -/
def H1 : Prop :=
  ∀ D₀ z₀ : ℕ, 0 < D₀ → 0 < z₀ →
    (∀ p ∈ D₀.primeFactors, p ≠ 2 → p ∣ z₀) →
    ∃ D z : ℕ, 0 < D ∧ 0 < z ∧ D * z ^ 3 = D₀ * z₀ ^ 3 ∧
      (∀ p ∈ D.primeFactors, ¬ p ^ 3 ∣ D) ∧
      (∀ p ∈ D.primeFactors, p ≠ 2 → p ∣ z)

/-- Canonical cubefree Thue unit-gap equation: there exist coprime cubefree `A, B > 0` and
positive `X, Y` with `rad(A) ∣ X`, `rad(B) ∣ Y`, and `A * X^3 + 1 = B * Y^3`.
Lossless: every consecutive `3`-full pair `(n, n + 1)` decomposes uniquely into cubefree cores
`n = A * X^3` and `n + 1 = B * Y^3` with `rad(A) ∣ X` and `rad(B) ∣ Y`. -/
def H2 : Prop :=
  ∃ A B X Y : ℕ,
    0 < A ∧ 0 < B ∧ 0 < X ∧ 0 < Y ∧ Nat.Coprime A B ∧
    (∀ p ∈ A.primeFactors, p ∣ X ∧ ¬ p ^ 3 ∣ A) ∧
    (∀ p ∈ B.primeFactors, p ∣ Y ∧ ¬ p ^ 3 ∣ B) ∧
    A * X ^ 3 + 1 = B * Y ^ 3

lemma two_dvd_base_of_dvd_term {A X : ℕ} (hA : 0 < A)
    (hArad : ∀ p ∈ A.primeFactors, p ∣ X ∧ ¬ p ^ 3 ∣ A)
    (h2 : 2 ∣ A * X ^ 3) : 2 ∣ X := by
  rcases Nat.prime_two.dvd_mul.mp h2 with h2A | h2X3
  · exact (hArad 2 (Nat.prime_two.mem_primeFactors h2A hA.ne')).1
  · exact Nat.prime_two.dvd_of_dvd_pow h2X3

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R3.H1 := by
  rintro hNorm ⟨A, B, X, Y, hA, hB, hX, hY, _, hArad, hBrad, hthue⟩
  have h8 : 8 ∣ (A * B) * (X * Y) ^ 3 := by
    by_cases h2n : 2 ∣ A * X ^ 3
    · have h2X : 2 ∣ X := two_dvd_base_of_dvd_term hA hArad h2n
      have h8X3 : 8 ∣ X ^ 3 := by
        simpa using pow_dvd_pow_of_dvd h2X 3
      exact dvd_trans h8X3 ⟨A * B * Y ^ 3, by ring⟩
    · have h2n1 : 2 ∣ B * Y ^ 3 := by omega
      have h2Y : 2 ∣ Y := two_dvd_base_of_dvd_term hB hBrad h2n1
      have h8Y3 : 8 ∣ Y ^ 3 := by
        simpa using pow_dvd_pow_of_dvd h2Y 3
      exact dvd_trans h8Y3 ⟨A * B * X ^ 3, by ring⟩
  have hodd : ∀ p ∈ (4 * (A * B)).primeFactors, p ≠ 2 → p ∣ X * Y := by
    intro p hp hne2
    obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpAB : p ∣ A * B := by
      rcases hpPrime.dvd_mul.mp hpDvd with hp4 | hpAB
      · have hp2 : p ∣ 2 := hpPrime.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hp4)
        exact absurd ((Nat.prime_dvd_prime_iff_eq hpPrime Nat.prime_two).mp hp2) hne2
      · exact hpAB
    rcases hpPrime.dvd_mul.mp hpAB with hpA | hpB
    · exact dvd_mul_of_dvd_left (hArad p (hpPrime.mem_primeFactors hpA hA.ne')).1 Y
    · exact dvd_mul_of_dvd_right (hBrad p (hpPrime.mem_primeFactors hpB hB.ne')).1 X
  obtain ⟨D, z, hD, hz, hEqDz, hfree, hlocal⟩ :=
    hNorm (4 * (A * B)) (X * Y) (by positivity) (mul_pos hX hY) hodd
  have hn_pos : 0 < A * X ^ 3 := mul_pos hA (pow_pos hX 3)
  refine ⟨D, z, 2 * (A * X ^ 3) + 1, hD, hz, by omega, ⟨A * X ^ 3, rfl⟩, ?_, ?_, hfree, hlocal⟩
  · calc
      (2 * (A * X ^ 3) + 1) ^ 2
          = 4 * (A * X ^ 3) * (A * X ^ 3 + 1) + 1 := by ring
      _ = 4 * (A * X ^ 3) * (B * Y ^ 3) + 1 := by rw [hthue]
      _ = 4 * (A * B) * (X * Y) ^ 3 + 1 := by ring
      _ = D * z ^ 3 + 1 := by rw [← hEqDz]
  · rw [hEqDz]
    rcases h8 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc
      4 * (A * B) * (X * Y) ^ 3 = 4 * (A * B * (X * Y) ^ 3) := by ring
      _ = 4 * (8 * k) := by rw [hk]
      _ = 32 * k := by ring

end OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1
