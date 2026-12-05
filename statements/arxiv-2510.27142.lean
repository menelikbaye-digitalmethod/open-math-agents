import Mathlib

/-!
# Exchange symmetry of the orbifolded Nekrasov factor

Hidetoshi Awata, Koji Hasegawa, Hiroaki Kanno, Ryo Ohkawa, Shamil Shakirov,
Jun’ichi Shiraishi, and Yasuhiko Yamada, *Non-Stationary Difference Equation
and Affine Laumon Space III: Generalization to gl̂ₙ*, Proposition 4.1.
https://arxiv.org/abs/2510.27142

Use the finite box product (B.4) with zero-based row and column indices.
The parameters q, κ, and u below are the chosen square roots of the paper’s
q, κ, and Q respectively, where the paper’s spectral parameter is vQ and
v² = qκ in its notation. Its substitution vQ ↦ qκ/(vQ) sends Q to Q⁻¹.
The sign counts the selected boxes in the two diagrams.
-/

namespace OMA.S_arxiv_2510_27142

open scoped BigOperators

def leg (lam : YoungDiagram) (box : ℕ × ℕ) : ℤ :=
  (lam.colLen box.2 : ℤ) - box.1 - 1

def colorBoxes {N : ℕ} (lam : YoungDiagram) (k : ZMod N) : Finset (ℕ × ℕ) :=
  lam.cells.filter (fun box => (leg lam box : ZMod N) = k)

def boxWeight (q κ : ℂˣ) (lam μ : YoungDiagram) (box : ℕ × ℕ) : ℂˣ :=
  q ^ (2 * ((box.2 : ℤ) - μ.rowLen box.1) + 1) * κ ^ (2 * leg lam box + 1)

noncomputable def sinhFactor (z : ℂˣ) : ℂ :=
  (↑z⁻¹ : ℂ) - (↑z : ℂ)

noncomputable def nekrasov {N : ℕ} (lam μ : YoungDiagram) (k : ZMod N) (u q κ : ℂˣ) :
    ℂ :=
  (∏ box ∈ colorBoxes μ (-k - 1), sinhFactor (u * (boxWeight q κ μ lam box)⁻¹)) *
    ∏ box ∈ colorBoxes lam k, sinhFactor (u * boxWeight q κ lam μ box)

theorem main : ∀ {N : ℕ} [NeZero N] (lam μ : YoungDiagram) (k : ZMod N) (u q κ : ℂˣ),
    nekrasov lam μ k u q κ =
      (-1 : ℂ) ^ ((colorBoxes lam k).card + (colorBoxes μ (-k - 1)).card) *
        nekrasov μ lam (-k - 1) u⁻¹ q κ := by
  sorry

end OMA.S_arxiv_2510_27142
