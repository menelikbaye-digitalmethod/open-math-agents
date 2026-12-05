import OMAStatements.S_oeis_a002981

-- Reduction oeis-a002981.R1 of A002981: Numbers k such that k! + 1 is prime.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a002981_R1

-- Wilson's theorem: a prime p divides (p - 1)! + 1.
-- Reference: Mathlib/NumberTheory/Wilson.lean, Nat.prime_iff_fac_equiv_neg_one.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Nat.factorial (p - 1) + 1

-- The remaining case has two consecutive composite indices n + 1 and n + 2.
-- The Wilson cases are omitted from this still-open specialization.
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → ¬ (n + 1).Prime → ¬ (n + 2).Prime →
    (Nat.factorial n + 1).Prime → ¬ (Nat.factorial (n + 1) + 1).Prime

lemma wilson_exclusion (h : H1) (m : ℕ) (hm : 2 < m)
    (hp : (m + 1).Prime) : ¬ (Nat.factorial m + 1).Prime := by
  intro hf
  have hd : m + 1 ∣ Nat.factorial m + 1 := by
    simpa using h (m + 1) hp
  have he := (Nat.prime_dvd_prime_iff_eq hp hf).mp hd
  have hl := Nat.lt_factorial_self (show 3 ≤ m by omega)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002981.main := by
  intro hWilson hResidual n hn hf hg
  have hnp : ¬ (n + 1).Prime := by
    intro hp
    exact wilson_exclusion hWilson n hn hp hf
  have hnpp : ¬ (n + 2).Prime := by
    intro hp
    exact wilson_exclusion hWilson (n + 1) (by omega)
      (by simpa [Nat.add_assoc] using hp) hg
  exact hResidual n hn hnp hnpp hf hg

end OMA.R_oeis_a002981_R1
