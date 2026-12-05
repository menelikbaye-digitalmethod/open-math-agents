import Mathlib

/-!
# Decomposition length in the stable homeomorphism conjecture

Source: https://mathoverflow.net/questions/453995 (Dmitrii Korshunov, 5 September 2023)
Credit: @sobrien032

Question: “Let $\nu(f)$ be the minimal possible number $k$ in the decomposition
$g_1g_2\dots g_k$. Once the dimension $n$ is fixed, is $\nu$ unbounded?”

`main` states that in every fixed positive dimension the minimum number of factors
is unbounded over orientation-preserving homeomorphisms of `ℝⁿ`.

* `Rn n` is Mathlib's Euclidean space with `n` real coordinates. A self-homeomorphism
  preserves orientation if its extension to the one-point compactification induces
  the identity on degree-`n` singular homology with integer coefficients. For positive
  `n` the compactification is an `n`-sphere, so this is the usual degree-`+1`
  convention for topological homeomorphisms.
* The factors act by composition, rightmost first. Each factor fixes its own
  nonempty open set pointwise. The length is the least positive number of factors,
  with the identity allowed one factor. Allowing the empty product for the identity
  also gives the same unboundedness question.
* `IsLeast` expresses that `k` is an attained minimum of the admissible lengths.
  The stable homeomorphism theorem cited in the question guarantees that each
  orientation-preserving homeomorphism has an admissible length.
* The historical attribution and the asker's remarks on how to find examples
  motivate the question and do not make additional mathematical claims.
-/

namespace OMA.S_mo_453995

open CategoryTheory

abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Orientation in terms of the action on the top homology of the compactification. -/
def PreservesOrientation {n : ℕ} (f : Rn n ≃ₜ Rn n) : Prop :=
  let homology : TopCat.{0} ⥤ AddCommGrpCat.{0} :=
    (AlgebraicTopology.singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)
  homology.map (TopCat.ofHom ⟨f.onePointCongr, f.onePointCongr.continuous⟩) =
    𝟙 (homology.obj (TopCat.of (OnePoint (Rn n))))

/-- A homeomorphism that fixes some nonempty open set pointwise. -/
def FixesOpen {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ Set.EqOn g id U

/-- The positive lengths of stable decompositions of a given homeomorphism. -/
def HasDecomposition {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (k : ℕ) : Prop :=
  0 < k ∧ ∃ factors : List (X ≃ₜ X),
    factors.length = k ∧ factors.prod = f ∧ ∀ g ∈ factors, FixesOpen g

theorem main : ∀ n : ℕ, 0 < n → ∀ B : ℕ,
    ∃ (f : Rn n ≃ₜ Rn n) (k : ℕ), PreservesOrientation f ∧
      IsLeast {j | HasDecomposition f j} k ∧ B < k := by
  sorry

end OMA.S_mo_453995
