import Mathlib

/-!
# Equation (16) of Matomäki–Radziwiłł, Lemma 12

Source: https://mathoverflow.net/questions/250529 ("a question on a paper by Matomaki and
Radziwill"). The asker doubts Equation (16) in Lemma 12 of *Multiplicative functions in short
intervals* (Ann. of Math. 2016), which they state as independent of the context of the lemma:

  Σ_{X ≤ n ≤ 2X} a_n / n^s
    = Σ_{P ≤ p ≤ Q} Σ_{X/p ≤ m ≤ 2X/p} a_{pm}/(pm)^s · 1/(#{P ≤ q ≤ Q : q | m, q prime} + 1)
      + Σ_{X ≤ n ≤ 2X, (n, 𝒫) = 1} a_n / n^s,     𝒫 = ∏_{P ≤ p ≤ Q} p,

with p, q ranging over primes, n, m over positive integers, and asks whether it is true
(they suspect the term n = P² with X ≤ P² ≤ 2X is counted only half on the right).

`main` is this identity exactly as displayed, for all real `X, P, Q` with `2 ≤ P ≤ Q ≤ X`,
every sequence `a : ℕ → ℂ` and every `s : ℂ` (with `n ^ s` the complex power); the ranges
are the integers in the stated real intervals (`natsIn A B` = naturals `n` with
`A ≤ n ≤ B`, `primesIn P Q` = primes in `[P, Q]`).
-/

namespace OMA.S_mo_250529

/-- The natural numbers `n` with `A ≤ n ≤ B` (as real numbers). -/
noncomputable def natsIn (A B : ℝ) : Finset ℕ :=
  (Finset.range (⌊B⌋₊ + 1)).filter (fun n => A ≤ (n : ℝ))

/-- The primes `p` with `P ≤ p ≤ Q`. -/
noncomputable def primesIn (P Q : ℝ) : Finset ℕ :=
  (Finset.range (⌊Q⌋₊ + 1)).filter (fun p => p.Prime ∧ P ≤ (p : ℝ))

theorem main : ∀ (X P Q : ℝ) (a : ℕ → ℂ) (s : ℂ), 2 ≤ P → P ≤ Q → Q ≤ X →
    ∑ n ∈ natsIn X (2 * X), a n / (n : ℂ) ^ s =
      (∑ p ∈ primesIn P Q, ∑ m ∈ natsIn (X / p) (2 * X / p),
          a (p * m) / ((p * m : ℕ) : ℂ) ^ s *
            (1 / ((((primesIn P Q).filter (fun q => q ∣ m)).card : ℂ) + 1))) +
      ∑ n ∈ (natsIn X (2 * X)).filter (fun n => Nat.Coprime n (∏ p ∈ primesIn P Q, p)),
          a n / (n : ℂ) ^ s := by
  sorry

end OMA.S_mo_250529
