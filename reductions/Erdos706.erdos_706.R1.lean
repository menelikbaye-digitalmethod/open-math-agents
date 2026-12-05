import FormalConjectures.ErdosProblems.«706»

-- Reduction Erdos706.erdos_706.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos706_erdos_706_R1

open Filter
open scoped EuclideanGeometry

def H1 : Prop :=
  (
  ∃ C R₀ : ℕ, ∀ r : ℕ, R₀ ≤ r →
    ∀ (n : ℕ) (x y : Fin n → ℝ) (S : Finset ℝ),
      S.card = r → (∀ s ∈ S, 0 < s) →
      ∃ col : Fin n → Fin (r ^ C),
        ∀ i j : Fin n, (x i - x j) ^ 2 + (y i - y j) ^ 2 ∈ S → col i ≠ col j
  ) →
  ∃ C : ℕ, ∀ᶠ r : ℕ in atTop, ∀ (P : Finset ℝ²) (A : Finset ℝ), A.card = r →
    (∀ a ∈ A, 0 < a) →
    (SimpleGraph.DistancePlaneGraph (A : Set ℝ) (P : Set ℝ²)).chromaticNumber ≤
      (r ^ C : ℕ)

def H2 : Prop :=
  ∃ C R₀ : ℕ, ∀ r : ℕ, R₀ ≤ r →
    ∀ (n : ℕ) (x y : Fin n → ℝ) (S : Finset ℝ),
      S.card = r → (∀ s ∈ S, 0 < s) →
      ∃ col : Fin n → Fin (r ^ C),
        ∀ i j : Fin n, (x i - x j) ^ 2 + (y i - y j) ^ 2 ∈ S → col i ≠ col j

theorem main : H1 → H2 → type_of% @Erdos706.erdos_706 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos706_erdos_706_R1
