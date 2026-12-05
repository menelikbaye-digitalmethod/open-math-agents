import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic

namespace OMA.S_arxiv_2606_03627

noncomputable section

open scoped BigOperators

abbrev VectorSpace (p : ℕ) := Fin 4 → ZMod p

def sphere {p : ℕ} [NeZero p] (j : ZMod p) : Finset (VectorSpace p) :=
  Finset.univ.filter (fun y => (∑ i, y i ^ 2) = j)

def character {p : ℕ} (t : ZMod p) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t.val : ℂ) / (p : ℂ))

def extension {p : ℕ} [NeZero p] (j : ZMod p) (f : VectorSpace p → ℂ)
    (x : VectorSpace p) : ℂ :=
  (∑ y ∈ sphere j, f y * character (∑ i, x i * y i)) / ((sphere j).card : ℂ)

def localizedExponent {p : ℕ} [NeZero p] (j : ZMod p) (theta : ℝ) : ℝ :=
  sInf {l : ℝ | 0 ≤ l ∧ ∀ E : Finset (VectorSpace p),
    0 < E.card → (E.card : ℝ) ≤ (p : ℝ) ^ theta →
    ∀ f : VectorSpace p → ℂ,
      Real.sqrt (∑ x ∈ E, ‖extension j f x‖ ^ 2) ≤
        (p : ℝ) ^ l * Real.sqrt ((∑ y ∈ sphere j, ‖f y‖ ^ 2) / ((sphere j).card : ℝ))}

def worstExponent (p : ℕ) [NeZero p] (theta : ℝ) : ℝ :=
  sSup {l : ℝ | ∃ j : ZMod p, j ≠ 0 ∧ l = localizedExponent j theta}

def flatExponent (theta : ℝ) : ℝ :=
  min (max ((theta - 2) / 2) 0) (1 / 2)

/-- Conjecture 1.2 in the sharp-endpoint version of the source. -/
theorem main :
    ∀ e : ℝ, 0 < e → ∃ p₀ : ℕ, ∀ (p : ℕ) (hp : p.Prime),
      letI : NeZero p := ⟨hp.ne_zero⟩
      2 < p → p₀ ≤ p → ∀ theta : ℝ, 0 ≤ theta → theta ≤ 4 →
        |worstExponent p theta - flatExponent theta| < e := by
  sorry

end

end OMA.S_arxiv_2606_03627
