import Mathlib

/-!
# Thin sequences with good counting properties
Source: https://mathoverflow.net/questions/194285
Credit: @Aryan-Poonacha
The author asks: Are there any such examples? I use the distinct-element
interpretation of the subset, as clarified in the comments. Lucia, in
comments of 2015-01-19, gave the negative answer and the argument using
coprimality to small primes. The author endorsed it on 2015-01-20.
Only the Lean formalization is this submission's own. There were no other
asks and no accepted answer on 2026-11-29. Both counts are up to x. The subscript ε in the error term gives a common
constant and cutoff for all positive moduli and reduced residue classes.
-/
namespace OMA.S_mo_194285

noncomputable def below (A : Set ℕ) (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊x⌋₊ + 1)).filter (fun n => n ∈ A)

theorem main :
    ∃ A : Set ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ C X : ℝ, 0 < C ∧ 2 ≤ X ∧
        ∀ x : ℝ, X ≤ x →
          (|((below A x).card : ℝ) - x / Real.sqrt (Real.log x)| ≤
            C * x ^ ((1 : ℝ) / 2 + ε)) ∧
          (∀ m a : ℕ, 0 < m → Nat.Coprime a m →
            |(((below A x).filter (fun n => n % m = a % m)).card : ℝ) -
              x / ((Nat.totient m : ℝ) * Real.sqrt (Real.log x))| ≤
                C * x ^ ((1 : ℝ) / 2 + ε)) := by
  sorry

end OMA.S_mo_194285
