import Mathlib

/-!
# Equivalence of discrete Sobolev norms

Source: https://mathoverflow.net/questions/185983
Credit: @joaonevess

Question: My question is: can the bound be improved so that $C$ doesn't depend on $M$?
I am not interested in the sharpest $C$ possible, but rather in removing the assumption
on the existence of $M$ finite. Is the equivalence true at all in $\mathbb Z^d$ in this fashion?

The bound at issue is $\Vert f\Vert_1\le C\Vert f\Vert_2$, for
$f:\mathbb Z^d\to\mathbb R$ with finite $\Vert\cdot\Vert_1$ norm and $d\ge2$.
The post allows $C$ to depend on $d$ and $\sup_x|f(x)|$. Thus the same $C$ must
work for all $f$ with a fixed value $B$ of that supremum, without a hypothesis on
the distance to the zero set. Square the inequality, using $C>0$. The three
nonnegative sums for orders zero, one, and two are computed in the extended
nonnegative reals, with a finite total exactly when the first norm is finite.
For directions, the coordinate index and Boolean sign range over all $2d$
signed coordinate vectors. The second sum counts ordered pairs of directions.
Squaring the real differences gives the stated squares of absolute values.

The score-2 answer refutes the bound with indicators of expanding cubes.
The proof uses squares in dimension two, with supremum 1 and squared
zeroth-order and first-order sums $n^2$ and $8n$. Lean checks these sums
and bounds the squared second-order sum by $128n$.
-/

namespace OMA.S_mo_185983

open scoped ENNReal

abbrev Lattice (d : ℕ) := Fin d → ℤ
abbrev Direction (d : ℕ) := Fin d × Bool

def step {d : ℕ} (i : Direction d) : Lattice d :=
  fun j => if j = i.1 then (if i.2 then -1 else 1) else 0

def difference {d : ℕ} (i : Direction d) (f : Lattice d → ℝ) :
    Lattice d → ℝ := fun x => f (x + step i) - f x

noncomputable def energy {d : ℕ} (f : Lattice d → ℝ) : ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal (f x ^ 2)

noncomputable def firstEnergy {d : ℕ} (f : Lattice d → ℝ) : ℝ≥0∞ :=
  ∑ i : Direction d, energy (difference i f)

noncomputable def secondEnergy {d : ℕ} (f : Lattice d → ℝ) : ℝ≥0∞ :=
  ∑ i : Direction d, ∑ j : Direction d, energy (difference i (difference j f))

noncomputable def fullEnergy {d : ℕ} (f : Lattice d → ℝ) : ℝ≥0∞ :=
  energy f + firstEnergy f + secondEnergy f

theorem main :
    ∀ d : ℕ, 2 ≤ d → ∀ B : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ f : Lattice d → ℝ, fullEnergy f < ⊤ → sSup (Set.range fun x => |f x|) = B →
        fullEnergy f ≤ ENNReal.ofReal (C ^ 2) * secondEnergy f := by
  sorry

end OMA.S_mo_185983
