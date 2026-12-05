import Mathlib

/-!
# Compression preserves bounded quantum p-variation

Deguang Han, Qianfeng Hu, David R. Larson, and Rui Liu,
*Dilations for operator-valued quantum measures*, Proposition 4.6.
https://arxiv.org/abs/2109.09042

Products run from the terminal projection back to the root of the branch.
The maps are presented by their bounded linear extensions to the algebra,
which are the maps evaluated in Definition 4.2. The estimate applies to any
such extension, including the extension for algebras with no type I₂ summand.
-/

namespace OMA.S_arxiv_2109_09042

open scoped ENNReal

structure OrthogonalTree (M : Type*) [CStarAlgebra M] where
  nodes : Finset (List ℕ)
  nonempty_node : [] ∉ nodes
  prefixes : ∀ l ∈ nodes, ∀ r : List ℕ, r ≠ [] → r <+: l → r ∈ nodes
  project : List ℕ → M
  projection : ∀ l ∈ nodes, IsStarProjection (project l)
  orthogonal : ∀ r a b, a ≠ b → r ++ [a] ∈ nodes → r ++ [b] ∈ nodes →
    project (r ++ [a]) * project (r ++ [b]) = 0

noncomputable def terminal {M : Type*} [CStarAlgebra M] (T : OrthogonalTree M) :
    Finset (List ℕ) := by
  classical
  exact T.nodes.filter (fun l => ∀ r ∈ T.nodes, l <+: r → l = r)

def branch {M : Type*} [CStarAlgebra M] (T : OrthogonalTree M)
    (l : List ℕ) (P : M) : M :=
  ((l.inits.reverse.dropLast).map T.project).prod * P

noncomputable def variation {M X : Type*} [CStarAlgebra M]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (p : ℝ)
    (V : M →L[ℂ] (X →L[ℂ] X)) (P : M) : ℝ≥0∞ :=
  ⨆ x : {x : X // ‖x‖ ≤ 1}, ⨆ T : OrthogonalTree M,
    (∑ l ∈ terminal T, (↑‖V (branch T l P) x.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹

theorem main : ∀ {M X Y : Type*} [CStarAlgebra M] [WStarAlgebra M]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (p : ℝ) (hp : 1 ≤ p) (V : M →L[ℂ] (Y →L[ℂ] Y))
    (hV : ∀ P, IsStarProjection P → variation p V P < ⊤)
    (S : Y →L[ℂ] X) (T : X →L[ℂ] Y) (U : M →L[ℂ] (X →L[ℂ] X))
    (hU : ∀ a x, U a x = S (V a (T x)))
    (P : M) (hP : IsStarProjection P),
    variation p U P < ⊤ ∧ variation p U P ≤ ↑‖S‖₊ * variation p V P * ↑‖T‖₊ := by
  sorry

end OMA.S_arxiv_2109_09042
