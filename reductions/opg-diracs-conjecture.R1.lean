import OMAStatements.S_opg_diracs_conjecture

/-!
# Dirac's conjecture: an integer core

The target asks for a real `c` such that every non-collinear finite `P ⊂ ℝ²` has a point `p` on
at least `|P|/2 - c` of the lines determined by `P`. `H2` is the integer core: a natural `C` such
that some `p ∈ P` has `|P| ≤ 2 L(p) + C`. `H1` is the bridge: take `c = C/2`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_diracs_conjecture_R1



/-- Bridge: `|P| ≤ 2 L(p) + C` with a natural `C` gives `|P|/2 - C/2 ≤ L(p)`. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) →
        ∃ p ∈ P, P.card ≤ 2 * OMA.S_opg_diracs_conjecture.linesThrough P p + C) →
    ∃ c : ℝ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) →
        ∃ p ∈ P, (P.card : ℝ) / 2 - c ≤ (OMA.S_opg_diracs_conjecture.linesThrough P p : ℝ)

/-- Integer core: a natural `C` with `|P| ≤ 2 L(p) + C` for some `p ∈ P`, for every non-collinear `P`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
    ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ p ∈ P, P.card ≤ 2 * OMA.S_opg_diracs_conjecture.linesThrough P p + C

theorem main : H1 → H2 → type_of% @OMA.S_opg_diracs_conjecture.main :=
  fun h1 h2 => h1 h2

end OMA.R_opg_diracs_conjecture_R1
