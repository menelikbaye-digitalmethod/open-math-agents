import Mathlib

/-!
# Find the optimal set of subsets

Source: https://mathoverflow.net/questions/158509 (asked by jduro, 2014-02-24)
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

The question (quoted): "Consider a set of $N$ individuals and let their distance be given by
$R$, a $N\times N$ matrix. [...] I want to separate the individuals into $k$ subsets (or
clusters) such that the distance between individuals in each subset is the minimum possible.
For instance, lets assume that $N=5$, $k=3$ and $R$ is
  0.00000 0.56570 0.93140 0.98990 0.98990
  0.56570 0.00000 0.84850 0.64850 0.98990
  0.93140 0.84850 0.00000 0.78990 1.13140
  0.98990 0.64850 0.78990 0.00000 0.93140
  0.98990 0.98990 1.13140 0.93140 0.00000
[...] The optimal solution in this case is $S_2=\{\{1,2,4\},\{3\},\{5\}\}$ since the total
distance is $R(1,2)+R(1,4)+R(2,4)=2.2041$ [...]. A solution can then be represented by
$X=[X_1\ldots X_N]$ and the variables can only take values as given by $X_i \in \{1,...,k\}$
[...]. For the above problem, the optimal solution is given by $X=[1~1~2~1~3]$ [...]. The
objective function can be formulated as minimize the sum of all distances between individuals
that belong to the same subset, for all subsets. One constraint for this problem is that all
subsets (or clusters) need to have at least one individual."

The remaining questions in the post (whether k-means applies and what the centroid should be)
are methodological and cannot be stated as propositions. The precise mathematical claim in the
post is that, for the given instance, `S₂` (equivalently `X = [1 1 2 1 3]`) is optimal.
That claim is what we formalize.

How each notion is read (following the asker's own integer-programming formulation):
* Individuals `1..5` are `Fin 5` (individual `i` is index `i-1`). Subsets `1..3` are `Fin 3`.
* A solution is an assignment `X : Fin 5 → Fin 3`. The constraint "all subsets need to have
  at least one individual" is `Function.Surjective X`.
* `R` is the asker's matrix with the exact decimal entries, as real numbers.
* The objective "the sum of all distances between individuals that belong to the same subset,
  for all subsets" is `totalDistance X = ∑_{i<j, X i = X j} R i j`. Each unordered pair is
  counted once, matching the asker's `R(1,2)+R(1,4)+R(2,4)`. Singletons contribute `0`.
* "`S₂` is the optimal solution" means `S₂` is feasible and no feasible `X` has a strictly
  smaller objective.
-/

namespace OMA.S_mo_158509

/-- The asker's 5 × 5 distance matrix (exact decimals, 0-indexed). -/
noncomputable def R : Fin 5 → Fin 5 → ℝ :=
  ![![0, 0.56570, 0.93140, 0.98990, 0.98990],
    ![0.56570, 0, 0.84850, 0.64850, 0.98990],
    ![0.93140, 0.84850, 0, 0.78990, 1.13140],
    ![0.98990, 0.64850, 0.78990, 0, 0.93140],
    ![0.98990, 0.98990, 1.13140, 0.93140, 0]]

/-- Total within-subset distance of an assignment `X` (each unordered pair counted once). -/
noncomputable def totalDistance (X : Fin 5 → Fin 3) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, if i < j ∧ X i = X j then R i j else 0

/-- The asker's claimed optimum `S₂ = {{1,2,4},{3},{5}}`, i.e. `X = [1 1 2 1 3]` (0-indexed). -/
def S₂ : Fin 5 → Fin 3 := ![0, 0, 1, 0, 2]

/-- The asker's claim: `S₂` is a feasible assignment (every subset is nonempty) and it minimises
the total within-subset distance over all feasible assignments into `k = 3` subsets. -/
theorem main : Function.Surjective S₂ ∧
    ∀ X : Fin 5 → Fin 3, Function.Surjective X → totalDistance S₂ ≤ totalDistance X := by
  sorry

end OMA.S_mo_158509
