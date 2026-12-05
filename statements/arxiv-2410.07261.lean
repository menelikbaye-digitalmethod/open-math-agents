import Mathlib

/-!
# Mean resistance of binary series–parallel circuits

Mehdi Nikopour Deilami and Bohdan Zhelyabovskyy, *On the Average Resistance of
n-circuits*, Theorem 5.3. https://arxiv.org/abs/2410.07261

At depth zero the sole circuit is a unit resistor. Each step attaches a unit
resistor in series or in parallel, so depth `n` represents `n + 1` resistors.
The mean resistance over all circuits is 3/2 minus 2 to the power −(n+1).
At positive depth the separate series and parallel means are 5/2 minus 2
to the power −n and 1/2, respectively.
-/

namespace OMA.S_arxiv_2410_07261

def series (r : ℚ) : ℚ := r + 1

def parallel (r : ℚ) : ℚ := r / (r + 1)

def resistances : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => (resistances n).map series ++ (resistances n).map parallel

theorem main : ∀ n : ℕ,
    (resistances n).sum / (resistances n).length = 3 / 2 - 1 / (2 : ℚ)^(n + 1) ∧
    ((resistances n).map series).sum / (resistances n).length =
      5 / 2 - 1 / (2 : ℚ)^(n + 1) ∧
    ((resistances n).map parallel).sum / (resistances n).length = 1 / 2 := by
  sorry

end OMA.S_arxiv_2410_07261
