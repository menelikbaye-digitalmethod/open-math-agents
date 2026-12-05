import Mathlib

/-!
# A sufficient condition for small minimum t-degree of an intersecting family

Source: https://arxiv.org/abs/1810.00915, Proposition 3.1 (Andrey Kupavskii, "Degree versions of
theorems on intersecting families via stability")

Let F be an intersecting family of k-subsets of an n-element set, let Δ be its maximum degree
(the largest number of members of F through one element) and γ = |F| - Δ its diversity. The
degree of a set S is the number of members of F containing S, and the minimal t-degree δ_t(F) is
the smallest degree of a t-element set. Proposition 3.1 says: if

  Δ + (k / (k - t)) γ ≤ C(n - 1, k - 1)        (inequality (3.1) of the paper)

then δ_t(F) ≤ C(n - t - 1, k - t - 1).

Modelling notes. The ground set is `Fin n`. Inequality (3.1) is stated over the reals exactly as
in the paper, so t < k is assumed (the quotient k / (k - t) needs it); the paper has 1 ≤ t < k and
the case t = 0 is included here as well. The hypothesis t ≤ n only says that t-element subsets of
the ground set exist, so that the minimal t-degree is defined; the conclusion δ_t(F) ≤ B is
written as the existence of a t-element set of degree at most B. This is the proposition used in
Case 1 of the proof of the t-degree Erdős–Ko–Rado theorem (Theorem 1.4) of the paper; Theorem 1.4
itself and the open problems mentioned in the paper are not what is stated here.
-/

namespace OMA.S_arxiv_1810_00915

/-- The degree of a set `S` in the family `F`: the number of members of `F` containing `S`. -/
def degree {n : ℕ} (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℕ :=
  (F.filter (fun A => S ⊆ A)).card

/-- The maximum degree `Δ(F)` of an element of the ground set. -/
def maxDegree {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  Finset.univ.sup (fun i : Fin n => degree F {i})

/-- The diversity `γ(F) = |F| - Δ(F)`. -/
def diversity {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  F.card - maxDegree F

theorem main : ∀ (n k t : ℕ), t < k → t ≤ n →
    ∀ F : Finset (Finset (Fin n)),
      (∀ A ∈ F, A.card = k) →
      (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) →
      (maxDegree F : ℝ) + (k : ℝ) / ((k : ℝ) - (t : ℝ)) * (diversity F : ℝ) ≤
        (((n - 1).choose (k - 1) : ℕ) : ℝ) →
      ∃ S : Finset (Fin n), S.card = t ∧ degree F S ≤ (n - t - 1).choose (k - t - 1) := by
  sorry

end OMA.S_arxiv_1810_00915
