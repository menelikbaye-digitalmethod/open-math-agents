import Mathlib

/-!
# Stationary distribution of the reactive repeated game

Yuma Fujimoto and Kunihiko Kaneko,
*Emergence of Exploitation as Symmetry Breaking in Iterated Prisoner's Dilemma*,
Supporting Information, Section VII, equations (17)–(21).
https://arxiv.org/abs/1905.06602

For two strictly interior reactive strategies, the transition matrix in
the order CC, CD, DC, DD has a unique stationary probability vector.
Its entries factor using the two closed-form equilibrium cooperation rates.
-/

namespace OMA.S_arxiv_1905_06602

def transition (xC xD yC yD : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![xC * yC, xD * yC, xC * yD, xD * yD;
     xC * (1 - yC), xD * (1 - yC), xC * (1 - yD), xD * (1 - yD);
     (1 - xC) * yC, (1 - xD) * yC, (1 - xC) * yD, (1 - xD) * yD;
     (1 - xC) * (1 - yC), (1 - xD) * (1 - yC),
       (1 - xC) * (1 - yD), (1 - xD) * (1 - yD)]

noncomputable def equilibrium (xC xD yC yD : ℝ) : Fin 4 → ℝ :=
  let d := 1 - (xC - xD) * (yC - yD)
  let x := (xD + (xC - xD) * yD) / d
  let y := (yD + (yC - yD) * xD) / d
  ![x * y, x * (1 - y), (1 - x) * y, (1 - x) * (1 - y)]

theorem main :
    ∀ xC xD yC yD : ℝ, xC ∈ Set.Ioo (0 : ℝ) 1 → xD ∈ Set.Ioo (0 : ℝ) 1 →
      yC ∈ Set.Ioo (0 : ℝ) 1 → yD ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ p : Fin 4 → ℝ,
        ((∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (transition xC xD yC yD).mulVec p = p) ↔
          p = equilibrium xC xD yC yD := by
  sorry

end OMA.S_arxiv_1905_06602
