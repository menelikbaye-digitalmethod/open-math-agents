import Mathlib

/-!
# The minimal and maximal pairwise distances are multidistances

Source: https://arxiv.org/abs/2409.08707, Lemma 4.2 (J. Breitenbücher, L. Haupt and T. Jäger,
"Multivariate mean equicontinuity for finite-to-one topomorphic extensions")

Let (X, d) be a metric space and m ≥ 2. For a tuple x = (x_1, ..., x_m) of points of X put
D_m(x) = min over i < j of d(x_i, x_j) and D_m^max(x) = max over i < j of d(x_i, x_j).
Section 4.1 of the paper calls a map D from X^m to the non-negative reals an m-multidistance if

* D is symmetric: D(x_σ(1), ..., x_σ(m)) = D(x_1, ..., x_m) for every permutation σ,
* D is positive semi-definite: D(x, ..., x) = 0 for every point x,
* D satisfies the polygon inequality: D(x) ≤ ∑_{i=1}^m D(x|_i z) for every tuple x and every
  point z, where x|_i z is the tuple x with its i-th entry replaced by z.

Lemma 4.2 states that D_m and D_m^max are both m-multidistances. This is what `main` states.

Modelling notes. Tuples are functions `Fin m → X`, the tuple x|_i z is `Function.update x i z`
and the permuted tuple is `x ∘ σ`. The minimum and maximum run over the finite set of index
pairs (i, j) with i < j, which is non-empty exactly because m ≥ 2, so `Finset.inf'` and
`Finset.sup'` are the honest minimum and maximum. That D takes non-negative values (the codomain
in the paper) is included as a clause of `IsMultidistance`. The paper works with compact metric
spaces, but the lemma and its proof use nothing beyond the metric, so X is an arbitrary metric
space here. The statement covers every m ≥ 2, including m = 2, where D_2 = D_2^max is the
metric itself and the polygon inequality is the triangle inequality.

This is a proved auxiliary lemma of the paper; it is not the open question of the paper
(whether mean (m+1)-equicontinuity conversely forces an m-to-one topomorphic extension).
-/

namespace OMA.S_arxiv_2409_08707

/-- The index pairs (i, j) with i < j among m indices. -/
def pairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- D_m: the minimum of d(x_i, x_j) over all index pairs i < j, for m ≥ 2. -/
noncomputable def Dmin {X : Type*} [MetricSpace X] {m : ℕ} (hm : 2 ≤ m) (x : Fin m → X) : ℝ :=
  (pairs m).inf' ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩
    fun p => dist (x p.1) (x p.2)

/-- D_m^max: the maximum of d(x_i, x_j) over all index pairs i < j, for m ≥ 2. -/
noncomputable def Dmax {X : Type*} [MetricSpace X] {m : ℕ} (hm : 2 ≤ m) (x : Fin m → X) : ℝ :=
  (pairs m).sup' ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩
    fun p => dist (x p.1) (x p.2)

/-- An m-multidistance in the sense of Section 4.1 of the paper: a non-negative function of
m-tuples that is symmetric, vanishes on constant tuples and satisfies the polygon inequality. -/
def IsMultidistance {X : Type*} {m : ℕ} (D : (Fin m → X) → ℝ) : Prop :=
  (∀ x, 0 ≤ D x) ∧
  (∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → X), D (x ∘ σ) = D x) ∧
  (∀ a : X, D (fun _ => a) = 0) ∧
  (∀ (x : Fin m → X) (z : X), D x ≤ ∑ i, D (Function.update x i z))

theorem main : ∀ (X : Type*) [MetricSpace X] (m : ℕ) (hm : 2 ≤ m),
    IsMultidistance (Dmin (X := X) hm) ∧ IsMultidistance (Dmax (X := X) hm) := by
  sorry

end OMA.S_arxiv_2409_08707
