import Mathlib

/-!
# Virtual nilpotent ergodic average

Source: https://mathoverflow.net/questions/82608
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_82608

open Filter MeasureTheory
open scoped BigOperators

/-- A group is virtually nilpotent if it contains a nilpotent subgroup of finite index. -/
def IsVirtuallyNilpotent (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

/-- A function `ℤ → ℤ` is an integer-valued polynomial if it agrees on `ℤ` with a polynomial
over `ℚ`. -/
def IsIntValuedPoly (p : ℤ → ℤ) : Prop :=
  ∃ q : Polynomial ℚ, ∀ n : ℤ, q.eval (n : ℚ) = (p n : ℚ)

/-- The ordered product `T 0 ^ p 0 n * T 1 ^ p 1 n * ... * T (l - 1) ^ p (l - 1) n`. -/
def polyWord {G : Type*} [Group G] {l : ℕ} (T : Fin l → G) (p : Fin l → ℤ → ℤ) (n : ℤ) : G :=
  (List.ofFn fun i : Fin l => T i ^ p i n).prod

/-- The multiple polynomial ergodic average
`N⁻¹ * ∑_{n=1}^N ∏_{j=1}^d (T_1^{p_{1,j}(n)} ⋯ T_l^{p_{l,j}(n)}) f_j`. -/
noncomputable def ergodicAverage {X G : Type*} [MeasurableSpace X] [Group G] [MulAction G X]
    {μ : Measure X} {l d : ℕ} (T : Fin l → G) (p : Fin d → Fin l → ℤ → ℤ)
    (f : Fin d → Lp ℂ ⊤ μ) (N : ℕ) (x : X) : ℂ :=
  ((N : ℂ)⁻¹) *
    ∑ n ∈ Finset.Icc 1 N, ∏ j : Fin d, f j ((polyWord T (p j) (n : ℤ)) • x)

/-- Does Walsh's norm convergence theorem for multiple polynomial ergodic averages extend from
nilpotent groups to virtually nilpotent groups?

Specifically, let `(X, μ)` be a probability space and let `T_1, ..., T_l` be invertible
measure-preserving transformations of `(X, μ)` generating a virtually nilpotent group `G`.
For every `f_1, ..., f_d ∈ L^∞(X, μ)` and every family of integer-valued polynomials `p_{i,j}`,
do the averages
`N⁻¹ ∑_{n=1}^N ∏_{j=1}^d (T_1^{p_{1,j}(n)} ⋯ T_l^{p_{l,j}(n)}) f_j`
converge in `L^2(X, μ)` as `N → ∞`? -/
theorem main :
    ∀ {X G : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      [Group G] [MulAction G X] (_hmp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
      {l d : ℕ} (T : Fin l → G) (_hgen : Subgroup.closure (Set.range T) = ⊤)
      (_hvn : IsVirtuallyNilpotent G)
      (p : Fin d → Fin l → ℤ → ℤ) (_hp : ∀ j i, IsIntValuedPoly (p j i))
      (f : Fin d → Lp ℂ ⊤ μ),
      ∃ L : Lp ℂ 2 μ,
        Tendsto
          (fun N : ℕ => eLpNorm (fun x : X => ergodicAverage T p f N x - L x) 2 μ)
          atTop (nhds 0) := by
  sorry

end OMA.S_mo_82608
