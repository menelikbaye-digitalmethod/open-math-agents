import FormalConjectures.ErdosProblems.«782»

namespace OMA.R_Erdos782_erdos_782_parts_i_R1

/-- Choosing the minimum consecutive square-gap as the step `d` eliminates the existential
common difference, `ContainsQuasiProgression`, and `IsSquare`, reducing Erdős Problem 782(i)
to arbitrarily long strictly increasing sequences `r` whose consecutive factored square-gaps
`(r(i+1) - r(i)) * (r(i+1) + r(i))` have bounded diameter `C`. -/
def H1 : Prop :=
  (∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∃ r : Fin k → ℕ,
      (∀ i j : Fin k, i < j → r i < r j) ∧
      ∀ (i j : ℕ) (hi : i + 1 < k) (hj : j + 1 < k),
        (r ⟨i + 1, hi⟩ - r ⟨i, by omega⟩) * (r ⟨i + 1, hi⟩ + r ⟨i, by omega⟩) ≤
        (r ⟨j + 1, hj⟩ - r ⟨j, by omega⟩) * (r ⟨j + 1, hj⟩ + r ⟨j, by omega⟩) + C) →
  ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, Erdos782.ContainsQuasiProgression {n : ℕ | IsSquare n} C k

/-- There is a constant `C > 0` such that for every `k ≥ 2` there is a strictly increasing
tuple `r : Fin k → ℕ` whose consecutive square-differences `(r(i+1) - r(i))(r(i+1) + r(i))`
all lie within an interval of width `C`. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∃ r : Fin k → ℕ,
    (∀ i j : Fin k, i < j → r i < r j) ∧
    ∀ (i j : ℕ) (hi : i + 1 < k) (hj : j + 1 < k),
      (r ⟨i + 1, hi⟩ - r ⟨i, by omega⟩) * (r ⟨i + 1, hi⟩ + r ⟨i, by omega⟩) ≤
      (r ⟨j + 1, hj⟩ - r ⟨j, by omega⟩) * (r ⟨j + 1, hj⟩ + r ⟨j, by omega⟩) + C

theorem main : H1 → H2 → type_of% @Erdos782.erdos_782.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos782_erdos_782_parts_i_R1
