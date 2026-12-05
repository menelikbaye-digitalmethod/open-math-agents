import Mathlib
/-! # Stable commutator lengths of pseudo-Anosovs
Source: https://mathoverflow.net/questions/313543

We use the genus-one model of the orientation-preserving mapping class group,
SL(2,ℤ). In this model the pseudo-Anosov (Anosov) criterion is absolute trace
strictly greater than two. Commutator length is specified by its minimum
property over all finite products of commutators. The limit is the definition
of stable commutator length, with positive integers indexed by n+1.
-/
namespace OMA.S_mo_313543
abbrev G := Matrix.SpecialLinearGroup (Fin 2) ℤ
def comm (a b : G) : G := a * b * a⁻¹ * b⁻¹
def product (l : List (G × G)) : G := (l.map (fun p => comm p.1 p.2)).prod
theorem main : ∃ g : G,
    2 < |(g : Matrix (Fin 2) (Fin 2) ℤ).trace| ∧
    ∃ c : ℕ → ℕ,
      (∀ n, (∃ l : List (G × G), l.length = c n ∧ product l = g ^ n) ∧
        (∀ l : List (G × G), product l = g ^ n → c n ≤ l.length)) ∧
      Filter.Tendsto (fun n : ℕ => (c (n+1) : ℝ) / (n+1)) Filter.atTop (nhds 0) := by sorry
end OMA.S_mo_313543
