import Mathlib

namespace OMA.S_arxiv_2503_09909

open Matrix

def step {F : Type} [CommRing F] (a : F) : Matrix (Fin 2) (Fin 2) F :=
  !![a, 1; 1, 0]

def unstep {F : Type} [CommRing F] (a : F) : Matrix (Fin 2) (Fin 2) F :=
  !![0, 1; 1, -a]

def continuant {F : Type} [CommRing F] (period : List F) : Matrix (Fin 2) (Fin 2) F :=
  (period.map step).prod

/-- The quadratic equation for a fixed point of the continued-fraction matrix. -/
def FixedBy {K : Subfield ℝ} (M : Matrix (Fin 2) (Fin 2) K) (x : ℝ) : Prop :=
  (M 0 0 : ℝ) * x + (M 0 1 : ℝ) = x * ((M 1 0 : ℝ) * x + (M 1 1 : ℝ))

/--
Yoshinori Kanamura and Hyuga Yoshizaki,
*On some periodic continued fractions along the ℤ₂ extension over ℚ*,
arXiv:2503.09909, Propositions 2.2 and 2.3 (https://arxiv.org/abs/2503.09909).

The Pell norm of the indicated convergent is the alternating sign of the period
length. The statement uses the quadratic irrationality of the continued-fraction
value over the coefficient field and the fixed-point equation of its period
matrix. For a single preperiod entry the relevant convergent is the second
column of the full continuant, and for a pure period it is the first column.
-/
theorem main : ∀ (K : Subfield ℝ) (x : ℝ), x ^ 2 ∈ K → x ∉ K →
    ∀ (period : List K), period ≠ [] →
      (FixedBy (continuant period) x →
        ((continuant period) 0 0 : ℝ) ^ 2 -
            x ^ 2 * ((continuant period) 1 0 : ℝ) ^ 2 = (-1 : ℝ) ^ period.length) ∧
      ∀ a₀ : K, let M := step a₀ * continuant period
        FixedBy (M * unstep a₀) x →
          (M 0 1 : ℝ) ^ 2 - x ^ 2 * (M 1 1 : ℝ) ^ 2 = (-1 : ℝ) ^ period.length :=
  by sorry

end OMA.S_arxiv_2503_09909
