import OMAReductions.R_oeis_a275169_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Reduction oeis-a275169.R1.H2.R1 of step oeis-a275169.R1.H2
-- Credit: @barislabs

/-!
After choosing the cube, the remaining problem is representation by the norm
`z^2 + 2*y^2`. These norms form a multiplicative submonoid. The prime 2 has an
explicit representation, primes congruent to 1 or 3 modulo 8 are handled by H1,
and an even power of any prime is a square. Conversely, an inert prime cannot
divide a norm with coprime coordinates. Its entire contribution to a nonzero
norm therefore comes from the square of the gcd of the coordinates. This
isolates the open assertion H2 as a condition on the prime factorisations
of the remainders in the bounded cube search.
-/

namespace OMA.R_oeis_a275169_R1_H2_R1

/-- The prime representation theorem for the two split residue classes. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → ∃ y z : ℕ, p = 2 * y ^ 2 + z ^ 2

/-- A cube whose remainder has even valuations at every inert prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 375565 < n → ∃ x : ℕ, x ^ 3 ≤ n ∧
    ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((n - x ^ 3).factorization p)

section NormCriterion

/-- The prime criterion is sufficient by factorisation and norm multiplication. -/
private theorem norm_of_even (hs : H1) (m : ℕ)
    (hm : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (m.factorization p)) :
    ∃ y z : ℕ, m = 2 * y ^ 2 + z ^ 2 := by
  let norms : Submonoid ℕ := {
    carrier := {m | ∃ y z : ℕ, m = 2 * y ^ 2 + z ^ 2}
    one_mem' := ⟨0, 1, rfl⟩
    mul_mem' := by
      rintro _ _ ⟨y, z, rfl⟩ ⟨u, v, rfl⟩
      refine ⟨y * v + z * u, ((z : ℤ) * v - 2 * y * u).natAbs, ?_⟩
      zify
      simp only [sq_abs]
      ring }
  change m ∈ norms
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨0, 0, rfl⟩
  rw [Nat.prod_primeFactors_pow_factorization hm0]
  apply norms.prod_mem
  intro p hp
  have hPrime := Nat.prime_of_mem_primeFactors hp
  by_cases h2 : p = 2
  · exact norms.pow_mem ⟨1, 0, by simp [h2]⟩ _
  by_cases hSplit : p % 8 = 1 ∨ p % 8 = 3
  · exact norms.pow_mem (hs p hPrime hSplit) _
  have hOdd := Nat.odd_iff.mp (hPrime.odd_of_ne_two h2)
  obtain ⟨k, hk⟩ := hm p hPrime (by omega)
  exact ⟨0, p ^ k, by simp [hk, ← mul_two, pow_mul]⟩

/-- An inert prime cannot divide the norm of a coprime pair. -/
private theorem inert_not_dvd {p u v : ℕ} [Fact p.Prime] (hp : ¬ IsSquare (-2 : ZMod p))
    (hc : u.Coprime v) : ¬ p ∣ 2 * u ^ 2 + v ^ 2 := by
  intro hd
  have h := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at h
  by_cases hu : (u : ZMod p) = 0
  · have hv : (v : ZMod p) = 0 := by simpa [hu] using h
    rw [ZMod.natCast_eq_zero_iff] at hu hv
    exact Nat.not_coprime_of_dvd_of_dvd (Fact.out : p.Prime).one_lt hu hv hc
  apply hp
  refine (isSquare_iff_exists_sq _).mpr ⟨(v : ZMod p) / u, ?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero _ hu)]
  linear_combination -h

/-- The valuation at an inert prime comes entirely from the square of the coordinate gcd. -/
private theorem even_of_norm (p : ℕ) (hp : p.Prime) (hi : p % 8 = 5 ∨ p % 8 = 7)
    (m : ℕ) : (∃ y z : ℕ, m = 2 * y ^ 2 + z ^ 2) → Even (m.factorization p) := by
  rintro ⟨y, z, rfl⟩
  let : Fact p.Prime := ⟨hp⟩
  have hn : ¬ IsSquare (-2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_two_iff (by omega)]
    omega
  by_cases h : y = 0 ∧ z = 0
  · simp [h.1, h.2]
  obtain ⟨g, u, v, hg, hc, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.pos_of_ne_zero (mt Nat.gcd_eq_zero_iff.mp h))
  have hd := inert_not_dvd hn hc
  have hn0 : 2 * u ^ 2 + v ^ 2 ≠ 0 := fun h0 => hd (h0 ▸ dvd_zero p)
  rw [mul_pow, mul_pow, ← mul_assoc, ← add_mul, Nat.factorization_mul hn0 (pow_ne_zero _ hg.ne')]
  simp [Nat.factorization_eq_zero_of_not_dvd hd, Nat.factorization_pow, two_smul]

end NormCriterion

/-- The original tail implies the prime-factor condition with the same nonnegative cube. -/
theorem sieve_of_tail (ht : OMA.R_oeis_a275169_R1.H2) : H2 := by
  intro n hn
  obtain ⟨x, y, z, he⟩ := ht n hn
  exact ⟨x, by omega, fun p hp hi => even_of_norm p hp hi _ ⟨y, z, by omega⟩⟩

/-- A suitable remainder and the prime norm theorem give an exact representation. -/
theorem main : H1 → H2 → OMA.R_oeis_a275169_R1.H2 := by
  intro hs ht n hn
  obtain ⟨x, hx, h⟩ := ht n hn
  obtain ⟨y, z, he⟩ := norm_of_even hs (n - x ^ 3) h
  exact ⟨x, y, z, by omega⟩

end OMA.R_oeis_a275169_R1_H2_R1
