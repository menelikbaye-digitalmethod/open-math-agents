import Mathlib

/-!
# Markov-type inequalities with arbitrary exponents

Source: https://mathoverflow.net/questions/81933
Credit: @jaredwilder

READING CHOICES:
- The source explicitly specifies the pointwise supremum norm on [-1,1], so the
  ambient space is bounded real functions on that interval with the sup norm.
- U_(n+1) is indexed by n in Nat, preserving the requested dimension n+1 and
  nesting U_1 subset U_2 subset ... .
- Dense means dense in the entire sup-normed space, as stated in the question.
- Derivatives are evaluated in the open interval (-1,1), using an arbitrary
  zero extension outside the closed interval; this does not affect interior derivatives.
- The Markov-rate big-O statement is represented by a constant C_k for each
  derivative order k, independent of n and of the function in U_n.
- The question asks whether such spaces exist for a prescribed positive alpha;
  main is the affirmative existence claim, so a counterargument proves its negation.
- Smoothness on the open interval is included to ensure every derivative exists.
-/

namespace OMA.S_mo_81933

noncomputable section

abbrev Interval := Set.Icc (-1 : ℝ) 1
abbrev BoundedFuncs := lp (fun _ : Interval => ℝ) ⊤

def extension (f : BoundedFuncs) (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Icc (-1 : ℝ) 1 then f ⟨x, hx⟩ else 0

def HasMarkovRates (U : ℕ → Submodule ℝ BoundedFuncs) (alpha : ℝ) : Prop :=
  (∀ n : ℕ, ∀ p : BoundedFuncs, p ∈ U n →
      ContDiffOn ℝ ⊤ (extension p) (Set.Ioo (-1 : ℝ) 1)) ∧
  (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ p : BoundedFuncs,
      p ∈ U n → ∀ x : ℝ, x ∈ Set.Ioo (-1 : ℝ) 1 →
      |iteratedDeriv k (extension p) x| ≤
        C * (((n + 1 : ℕ) : ℝ) ^ (alpha * (k : ℝ))) * ‖p‖)

/-- Existential form of the source's question, including dimension,
nestedness, density, and all derivative bounds. -/
theorem main :
    ∀ alpha : ℝ, 0 < alpha →
      ∃ U : ℕ → Submodule ℝ BoundedFuncs,
        (∀ n, FiniteDimensional ℝ (U n)) ∧
        (∀ n, Module.rank ℝ (U n) = (n + 1 : Cardinal)) ∧
        (∀ n, U n ≤ U (n + 1)) ∧
        Dense (⋃ n, (U n : Set BoundedFuncs)) ∧
        HasMarkovRates U alpha := by
  sorry

end

end OMA.S_mo_81933
