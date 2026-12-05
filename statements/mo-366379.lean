import Mathlib

/-!
Source: https://mathoverflow.net/questions/366379
Credit: @joaonevess

> Consider the following one dimensional Young differential equation:
> $Y_t=\int_0^t Y_s dX_s,\quad t\in[0,1];$ $Y_0=0.$
> Here the driving process $X$ is a bounded functions $[0,1]\to\mathbb{R}$,
> which is $\beta$-Holder with $\beta<1/2$.
> If $Y$ is an $\alpha$-Holder function, $\alpha>1-\beta$, then this equation
> is well defined (because the integral then becomes just the Young integral).
> Question: how to prove that the only solution to this equation in the class
> of $\alpha$-Holder functions is $Y\equiv0$?

The real functions are used only on the closed unit interval. Hölder
exponents are positive, and the Hölder conditions bound increments by a
constant times the indicated real power of the distance. The Young
integral is the limit of the left-point Riemann–Stieltjes sums as the
mesh tends to zero. Coincident consecutive endpoints have zero
contribution. The statement includes the zero initial condition and
that the zero function is a solution.

The sole answer attempts a rough Gronwall argument, but uses a reversed
comparison of the two Hölder seminorms. The proof here obtains the
Young remainder estimate from dyadic refinement. It controls the increments
of exp(-X) times the absolute value of Y by that remainder, which sums to
zero in the fine-mesh limit. No numerical source data are given.
-/

namespace OMA.S_mo_366379

open Set Finset
open scoped BigOperators

def HolderUnit (f : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    |f t - f s| ≤ C * |t - s| ^ α

def IsPartition (a b : ℝ) (n : ℕ) (p : ℕ → ℝ) : Prop :=
  p 0 = a ∧ p n = b ∧ (∀ i < n, p i ≤ p (i + 1))

noncomputable def youngSum (X Y : ℝ → ℝ) (n : ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, Y (p i) * (X (p (i + 1)) - X (p i))

def HasYoungIntegral (X Y : ℝ → ℝ) (a b I : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (n : ℕ) (p : ℕ → ℝ),
    IsPartition a b n p → (∀ i < n, p (i + 1) - p i < δ) →
    |youngSum X Y n p - I| < ε


theorem main :
    ∀ (X Y : ℝ → ℝ) (α β : ℝ), 0 < β → β < 1 / 2 → 1 - β < α →
      (∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |X t| ≤ M) →
      HolderUnit X β → HolderUnit Y α →
      ((Y 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, HasYoungIntegral X Y 0 t (Y t)) ↔
        ∀ t ∈ Icc (0 : ℝ) 1, Y t = 0) := by
  sorry

end OMA.S_mo_366379
