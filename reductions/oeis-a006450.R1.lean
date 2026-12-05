import OMAStatements.S_oeis_a006450

-- Reduction oeis-a006450.R1 of A006450: Prime-indexed primes: primes with prime subscripts.
-- Credit: @hafidh561
-- Split of Zhi-Wei Sun's conjecture (OEIS A006450 comment, Aug 2015) into a finite part and a tail.
-- The finite part H1 is a computation over the first 1000 terms (no counterexample is known; a
-- counterexample search over n <= 10^6 found none, and the margin grows like log n).

namespace OMA.R_oeis_a006450_R1

/-- Finite part: strict decrease of the roots for `1 ≤ n < 1000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 1000 →
    (Nat.nth Nat.Prime (Nat.nth Nat.Prime ((n + 1) - 1) - 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) <
      (Nat.nth Nat.Prime (Nat.nth Nat.Prime (n - 1) - 1) : ℝ) ^ (1 / (n : ℝ))

/-- Tail: strict decrease of the roots for all `n ≥ 1000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n →
    (Nat.nth Nat.Prime (Nat.nth Nat.Prime ((n + 1) - 1) - 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) <
      (Nat.nth Nat.Prime (Nat.nth Nat.Prime (n - 1) - 1) : ℝ) ^ (1 / (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006450.main := by
  intro h1 h2
  let f : ℕ → ℝ := fun n =>
    (Nat.nth Nat.Prime (Nat.nth Nat.Prime (n - 1) - 1) : ℝ) ^ (1 / (n : ℝ))
  have hstep : ∀ n : ℕ, 1 ≤ n → f (n + 1) < f n := by
    intro n hn
    by_cases h : n < 1000
    · exact h1 n hn h
    · exact h2 n (by omega)
  have key : ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m → f m < f k := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hm k hk hkm
      rcases Nat.lt_or_ge k m with hlt | hge
      · exact lt_trans (hstep m (by omega)) (ih (by omega) k hk hlt)
      · have hkeq : k = m := by omega
        subst hkeq
        exact hstep k hk
  intro a ha b hb hab
  show f b < f a
  exact key b hb a ha hab

end OMA.R_oeis_a006450_R1
