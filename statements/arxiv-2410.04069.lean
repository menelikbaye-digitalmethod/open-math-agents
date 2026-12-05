import Mathlib

/-!
# Pairwise proximal homeomorphisms have a unique fixed point, the unique minimal point

Source: https://arxiv.org/abs/2410.04069, Lemma 2.2 (Zijie Lin and Xiangdong Ye,
"Completely Li-Yorke chaotic homeomorphisms with positive entropy")

Let (X, T) be a topological dynamical system: X a (nonempty) compact metric space and T a
homeomorphism of X. A pair (x, y) is positively proximal if liminf_{n → +∞} d(Tⁿx, Tⁿy) = 0, and
negatively proximal if it is positively proximal for T⁻¹. A point x is minimal if the closure of
its positive orbit contains no proper (nonempty) closed T-invariant subset. Lemma 2.2: if every
pair of points is positively or negatively proximal, then T has a unique fixed point p, and p is
the unique minimal point of (X, T).

Modelling notes. The condition liminf d(Tⁿx, Tⁿy) = 0 is written out as: for every ε > 0 there
are infinitely many n with d(Tⁿx, Tⁿy) < ε. A set A is T-invariant when T(A) ⊆ A. This is the
structural lemma of the paper on completely Li-Yorke chaotic systems; the question of whether
such homeomorphisms can have positive entropy (the main topic of the paper) is not what is
stated here.
-/

namespace OMA.S_arxiv_2410_04069

/-- The pair `(x, y)` is positively proximal for `f`: `liminf_{n → +∞} d(fⁿ x, fⁿ y) = 0`, that is,
for every `ε > 0` the distance `d(fⁿ x, fⁿ y)` is below `ε` for infinitely many `n`. -/
def PosProximal {X : Type*} [MetricSpace X] (f : X → X) (x y : X) : Prop :=
  ∀ ε > 0, ∃ᶠ n : ℕ in Filter.atTop, dist (f^[n] x) (f^[n] y) < ε

/-- `x` is a minimal point of `f`: the closure of the positive orbit of `x` contains no proper
nonempty closed `f`-invariant subset. -/
def IsMinimalPoint {X : Type*} [MetricSpace X] (f : X → X) (x : X) : Prop :=
  ∀ A : Set X, IsClosed A → A.Nonempty → f '' A ⊆ A →
    A ⊆ closure (Set.range fun n : ℕ => f^[n] x) →
    A = closure (Set.range fun n : ℕ => f^[n] x)

theorem main : ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] (T : X ≃ₜ X),
    (∀ x y : X, PosProximal T x y ∨ PosProximal T.symm x y) →
    ∃ p : X, T p = p ∧ (∀ q : X, T q = q → q = p) ∧
      IsMinimalPoint T p ∧ ∀ x : X, IsMinimalPoint T x → x = p := by
  sorry

end OMA.S_arxiv_2410_04069
