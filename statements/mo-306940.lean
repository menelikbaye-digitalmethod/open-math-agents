import Mathlib

/-!
Source: https://mathoverflow.net/questions/306940
Credit: @joaonevess

The question asks: Let $W$ be the algebra of linear ordinary differential operators
with analytic coefficients $C^{\omega}(\mathbb{R})[\partial_x]$ (with multiplication
given by composition). Do there exist two elements $L_1$, $L_2\in W$ of degree
(in $\partial_x$) at least 1 such that $L_1L_2L_1=L_2L_1L_2$, i.e. $L_1$ and
$L_2$ satisfy the braid relation?
The closing remark requires $L_2 \ne L_1$.

Coefficients are real-valued functions analytic at every real point. An operator is
the finite coefficient family for the expansion in powers of the ordinary derivative.
Degree is the largest support index for a nonzero operator, with value zero for the
zero operator, which is excluded by the degree bounds. Composition is the iterated
Leibniz rule, with l derivatives falling on the right-hand coefficient.

The thread answer compares leading coefficients and proves the degree-one case.
The disproof extends its comparison to arbitrary degree by examining the highest
nonzero coefficient of the difference of the two operators.
-/

namespace OMA.S_mo_306940

open scoped BigOperators

def analyticRing : Subring (ℝ → ℝ) where
  carrier := {f | ∀ x, AnalyticAt ℝ f x}
  zero_mem' := fun _ => analyticAt_const
  one_mem' := fun _ => analyticAt_const
  add_mem' hf hg x := (hf x).add (hg x)
  neg_mem' hf x := (hf x).neg
  mul_mem' hf hg x := (hf x).mul (hg x)

abbrev Op := ℕ →₀ analyticRing

noncomputable def D : AddMonoid.End analyticRing where
  toFun f := ⟨deriv f.val, fun x => (f.property x).deriv⟩
  map_zero' := by
    apply Subtype.ext
    exact deriv_const' 0
  map_add' f g := by
    apply Subtype.ext
    funext x
    exact deriv_add (f.property x).differentiableAt (g.property x).differentiableAt

noncomputable def term (i j : ℕ) (a b : analyticRing) : Op :=
  ∑ l ∈ Finset.range (i + 1),
    Finsupp.single (i + j - l) ((i.choose l) • (a * (D ^ l) b))

noncomputable def comp (A B : Op) : Op :=
  A.sum fun i a => B.sum fun j b => term i j a b

noncomputable def order (A : Op) : ℕ := A.support.sup id

theorem main :
    ∃ A B : Op, 1 ≤ order A ∧ 1 ≤ order B ∧ A ≠ B ∧
      comp A (comp B A) = comp B (comp A B) := by
  sorry

end OMA.S_mo_306940
