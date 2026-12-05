import Mathlib

/-! # Filtering a pre-Koszul algebra to get a homogeneous associated graded algebra
Source: https://mathoverflow.net/questions/470322
-/
namespace OMA.S_mo_470322

variable (K X : Type) [Field K]

def words (P : ℕ → Prop) : Submodule K (FreeAlgebra K X) :=
  Submodule.span K {a | ∃ w : List X, P w.length ∧ (w.map (FreeAlgebra.ι K)).prod = a}

def gradedRelations (I : TwoSidedIdeal (FreeAlgebra K X)) : TwoSidedIdeal (FreeAlgebra K X) :=
  TwoSidedIdeal.span {q | ∃ n, q ∈ words K X (· = n) ∧
    ∃ b ∈ words K X (· < n), q - b ∈ I}

/-- A naive interpretation of Priddy's claim: for every displayed family of
relations consisting of a linear and a quadratic part, the quadratic parts
alone generate every initial homogeneous relation of the relation ideal. -/
theorem main : ∀ (K X T : Type) [Field K] (l q : T → FreeAlgebra K X),
    (∀ t, l t ∈ words K X (· = 1)) → (∀ t, q t ∈ words K X (· = 2)) →
    gradedRelations K X (TwoSidedIdeal.span (Set.range (fun t => q t + l t))) =
    TwoSidedIdeal.span (Set.range q) := by sorry
end OMA.S_mo_470322
