import OMAReductions.R_oeis_a352629_R1

-- Reduction oeis-a352629.R1.H2.R1 of step oeis-a352629.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a352629_R1_H2_R1

private def quartic (c d : ℕ) : ℕ :=
  c ^ 4 + 9 * d ^ 4 + 3 * c ^ 2 * d ^ 2

private def evenInertExponents (m : ℕ) : Prop :=
  ∀ p ∈ m.primeFactors, (p % 8 = 5 ∨ p % 8 = 7) → Even (m.factorization p)

/-- Find a quartic shift for inputs with a prime of odd exponent in class 5 or 7. -/
def H1 : Prop :=
  ∀ n : ℕ, 200 < n → ¬ evenInertExponents n →
    ∃ c d : ℕ, quartic c d ≤ n ∧ evenInertExponents (n - quartic c d)

/-- Represent the primes in the two odd splitting classes of ℤ[√-2]. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) →
    ∃ a b : ℕ, a ^ 2 + 2 * b ^ 2 = p

private def IsNorm (m : ℕ) : Prop :=
  ∃ a b : ℕ, a ^ 2 + 2 * b ^ 2 = m

private theorem isNorm_mul (m n : ℕ) (hm : IsNorm m) (hn : IsNorm n) :
    IsNorm (m * n) := by
  obtain ⟨a, b, rfl⟩ := hm
  obtain ⟨c, d, rfl⟩ := hn
  refine ⟨((a : ℤ) * c - 2 * b * d).natAbs, a * d + b * c, ?_⟩
  zify
  rw [sq_abs]
  ring

private theorem isNorm_one : IsNorm 1 := ⟨1, 0, by norm_num⟩

private theorem isNorm_pow {m : ℕ} (hm : IsNorm m) (k : ℕ) : IsNorm (m ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using isNorm_one
  | succ k ih => simpa only [pow_succ] using isNorm_mul (m ^ k) m ih hm

private theorem isNorm_of_exponents
    (split : ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → IsNorm p)
    {m : ℕ} (hm : evenInertExponents m) : IsNorm m := by
  by_cases hzero : m = 0
  · subst m
    exact ⟨0, 0, by norm_num⟩
  rw [Nat.prod_primeFactors_pow_factorization hzero]
  refine Finset.prod_induction _ IsNorm isNorm_mul isNorm_one ?_
  intro p hp
  by_cases hinert : p % 8 = 5 ∨ p % 8 = 7
  · obtain ⟨k, hk⟩ := hm p hp hinert
    rw [hk, ← two_mul, pow_mul']
    exact ⟨p ^ k, 0, by simp⟩
  · have hprime := Nat.prime_of_mem_primeFactors hp
    apply isNorm_pow
    rcases hprime.eq_two_or_odd with rfl | hodd
    · exact ⟨0, 1, by norm_num⟩
    · exact split p hprime (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a352629_R1.H2 := by
  intro hshift hsplit n hn
  have hfind : ∃ c d : ℕ, quartic c d ≤ n ∧ evenInertExponents (n - quartic c d) := by
    by_cases h : evenInertExponents n
    · exact ⟨0, 0, by simp [quartic], by simpa [quartic] using h⟩
    · exact hshift n hn h
  obtain ⟨c, d, hle, hexponents⟩ := hfind
  obtain ⟨a, b, hab⟩ := isNorm_of_exponents hsplit hexponents
  refine ⟨a, b, c, d, ?_⟩
  calc
    a ^ 2 + 2 * b ^ 2 + c ^ 4 + 9 * d ^ 4 + 3 * c ^ 2 * d ^ 2 =
        (a ^ 2 + 2 * b ^ 2) + quartic c d := by unfold quartic; ac_rfl
    _ = n := by rw [hab, Nat.sub_add_cancel hle]

end OMA.R_oeis_a352629_R1_H2_R1
