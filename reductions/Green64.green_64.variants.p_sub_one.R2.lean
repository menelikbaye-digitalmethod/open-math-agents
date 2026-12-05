import FormalConjectures.GreensOpenProblems.«64»

-- Reduction Green64.green_64.variants.p_sub_one.R2 of problem Green64.green_64.variants.p_sub_one
-- The affine-prime-form route toward the twin Green64.green_64 proof.
-- Write each odd candidate prime as p = 2 * m + 1 with m odd, so that
-- p - 1 = 2 * m and Omega (p - 1) = 1 + Omega m. H1 is the analytic core:
-- infinitely many shifted primes 2 * m + 1 with m odd and Omega m even
-- (the even-parity branch of the sieve, matching the twin argument with the
-- form N(u) = 2 * u + 1 in place of N(u) = u + 2). H2 is the elementary
-- parity transfer: even Omega m forces odd Omega ((2 * m + 1) - 1).
-- H2 is proved from cardFactors_mul in the accompanying lemmas file;
-- H1 carries the whole parity obstruction, as in the twin development.

namespace OMA.R_Green64_green_64_variants_p_sub_one_R2

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

def H1 : Prop :=
  {m : ℕ | Odd m ∧ (2 * m + 1).Prime ∧ Even (Ω m)}.Infinite

def H2 : Prop :=
  ∀ m : ℕ, Odd m → Even (Ω m) → Odd (Ω ((2 * m + 1) - 1))

theorem main : H1 → H2 → type_of% @Green64.green_64.variants.p_sub_one := by
  intro h1 h2
  show {p : ℕ | p.Prime ∧ Odd (Ω (p - 1))}.Infinite
  have hinj : Set.InjOn (fun m : ℕ => 2 * m + 1)
      {m : ℕ | Odd m ∧ (2 * m + 1).Prime ∧ Even (Ω m)} := by
    intro a _ b _ h
    have h' : 2 * a + 1 = 2 * b + 1 := h
    omega
  refine (h1.image hinj).mono ?_
  rintro p ⟨m, ⟨hodd, hp, heven⟩, rfl⟩
  exact ⟨hp, h2 m hodd heven⟩

end OMA.R_Green64_green_64_variants_p_sub_one_R2
