import Mathlib

/-!
# Strict row majorities in a selection of columns

Source: https://mathoverflow.net/questions/234032
Credit: @koganei

The source specifies power-of-two dimensions even for real exponents. We take
`2 ^ floor (n ^ α)` columns, which agrees at every integral exponent. Bounds
are for fixed α as n tends to infinity. The variable margin must lie in the
stated interval eventually, since finitely many small n do not affect growth.
The three clauses for the variable margin record the answers to the proposed
alternatives: a uniform polynomial, a polynomial for each g, and growth faster
than every polynomial for every unbounded admissible g.
-/

namespace OMA.S_mo_234032

private noncomputable def colCount (n : ℕ) (α : ℝ) : ℕ := 2 ^ ⌊(n : ℝ) ^ α⌋₊

/-- Worst-case minimum size of a column selection giving each row a strict majority. -/
noncomputable def worst (n : ℕ) (α β : ℝ) : ℕ :=
  sInf {k : ℕ | ∀ A : Fin (2^n) → Fin (colCount n α) → Bool,
    (∀ i, β * (colCount n α : ℝ) < ((Finset.univ.filter (fun j => A i j = true)).card : ℝ)) →
    ∃ S : Finset (Fin (colCount n α)), S.card ≤ k ∧
      ∀ i, S.card < 2 * (S.filter (fun j => A i j = true)).card}

/-- `F(n) = O(n^p)`. -/
def boundedByPower (F : ℕ → ℕ) (p : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N, (F n : ℝ) ≤ K * (n : ℝ)^p

/-- `F(n) = ω(n^p)`. -/
def dominatesPower (F : ℕ → ℕ) (p : ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ N : ℕ, ∀ n ≥ N, K * (n : ℝ)^p < (F n : ℝ)

/-- The source's nondecreasing g, dimension cap, and eventually valid positive margin. -/
def admissible (g : ℝ → ℝ) (ζ : ℝ) : Prop :=
  Monotone g ∧ (∀ n : ℕ, g n ≤ (2 : ℝ)^((n : ℝ)^ζ)) ∧
    ∃ N : ℕ, ∀ n ≥ N, 2 ≤ g n

noncomputable def variableWorst (α : ℝ) (g : ℝ → ℝ) (n : ℕ) : ℕ :=
  worst n α (1/2 + 1 / g n)

theorem main :
    (∀ α : ℝ, 0 < α → ∃ γ : ℝ, 0 ≤ γ ∧ boundedByPower (fun n => worst n α (3/4)) (α*γ)) ∧
    (∀ α ζ : ℝ, 1 ≤ ζ → ζ ≤ α →
      (¬ ∃ γ : ℝ, 0 ≤ γ ∧ ∀ g, admissible g ζ → boundedByPower (variableWorst α g) (α*γ)) ∧
      (¬ ∀ g, admissible g ζ → ∃ γ : ℝ, 0 ≤ γ ∧ boundedByPower (variableWorst α g) (α*γ)) ∧
      (¬ ∀ g, admissible g ζ → Filter.Tendsto g Filter.atTop Filter.atTop →
        ∀ δ : ℝ, 0 < δ → dominatesPower (variableWorst α g) (α*δ))) := by
  sorry

end OMA.S_mo_234032
