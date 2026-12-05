import FormalConjectures.GreensOpenProblems.«47»

-- Reduction Green47.green_47.variants.finite_exceptions.R5 of Green's Open Problem 47 — finite exceptions
-- Credit: @TeranUpchurch
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
This split follows the trichotomy of Green and Harper, Inverse questions for the large sieve,
GAFA 24 (2014), arXiv:1311.6176, Theorem 1.6.

* `H1` (a known result): GH14 Theorem 1.6. A set obeying the residue bound satisfies one of three
  options. (i) Up to finitely many elements, it lies in the integer values of one rational
  quadratic; GH14 Appendix A puts the rational values of a quadratic, intersected with the
  integers, inside the integer image of another quadratic. (ii) For every `k`, its counting
  function is below `sqrt X / (log X)^k` for arbitrarily large `X`. (iii) For every rational
  quadratic `P`, at most `X^(1/4 + ε)` of its elements up to `X` are rational values of `P`.
* `H2` (open; the core of Green and Harper's conjecture that option (iii) is redundant): a set
  in option (iii) obeys the eventual bound `sqrt X / (log X)^100`.
* `H3` (open; it comes from the eventual big-O form of this statement, which is stronger than
  option (ii)): a set in option (ii) obeys the eventual bound or lies in one quadratic up to
  finitely many elements.

`main` is a case split on `H1`.
-/

namespace OMA.R_Green47_green_47_variants_finite_exceptions_R5

open Filter

def H1 : Prop :=
  ∀ A : Set ℕ,
    (∀ᶠ p in atTop, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    (∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite)
    ∨ (∀ k : ℕ, ∃ᶠ X : ℕ in atTop,
        ((A ∩ Set.Iic X).ncard : ℝ) < Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ k)
    ∨ (∀ P : Polynomial ℚ, P.degree = 2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
        ((A ∩ Set.Iic X ∩ {a : ℕ | ∃ q : ℚ, (a : ℚ) = P.eval q}).ncard : ℝ) ≤
          (X : ℝ) ^ ((1 : ℝ) / 4 + ε))

def H2 : Prop :=
  ∀ A : Set ℕ,
    (∀ᶠ p in atTop, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    (∀ P : Polynomial ℚ, P.degree = 2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
        ((A ∩ Set.Iic X ∩ {a : ℕ | ∃ q : ℚ, (a : ℚ) = P.eval q}).ncard : ℝ) ≤
          (X : ℝ) ^ ((1 : ℝ) / 4 + ε)) →
    ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100))

def H3 : Prop :=
  ∀ A : Set ℕ,
    (∀ᶠ p in atTop, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    (∀ k : ℕ, ∃ᶠ X : ℕ in atTop,
        ((A ∩ Set.Iic X).ncard : ℝ) < Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ k) →
    ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100))
    ∨ (∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite)

theorem main : H1 → H2 → H3 → type_of% @Green47.green_47.variants.finite_exceptions := by
  intro h1 h2 h3 A hA
  rcases h1 A hA with hq | hsmall | hfar
  · exact Or.inr hq
  · exact h3 A hA hsmall
  · exact Or.inl (h2 A hA hfar)

end OMA.R_Green47_green_47_variants_finite_exceptions_R5
