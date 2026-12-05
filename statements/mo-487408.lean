import Mathlib

/-!
# A special convex cone of convex functions

Source: https://mathoverflow.net/questions/487408 (Fawen90, 7 February 2025)
Credit: @sobrien032

"Can we prove (or disprove) $\mathcal F_n\subset \overline{\mathcal G}$ for all $n\ge 1$?"

`main` states the affirmative inclusion for every closed domain in every finite dimension.

* `Fin d → ℝ` is the coordinate space ℝᵈ for `d : ℕ`. A function on Ω has domain the subtype Ω.
  Affine functions on Ω are restrictions of `x ↦ u ⬝ᵥ x + b`.
* `maxAffine Ω n hn` is the set of pointwise maxima of `n ≥ 1` affine functions. The index
  type `Fin n` has exactly `n` elements. For `n = 1` this gives precisely the affine functions.
* `absAffineSums Ω` represents 𝒢. The difference between a member and a sum of `m ≥ 1`
  absolute values of affine functions must be affine, as required by `∼`.
* Both representations extend to continuous convex functions on ℝᵈ, so continuity and
  convexity on the domain are automatic. On nonconvex closed domains we read convexity
  along segments contained in Ω.
* Supremum-norm closure is expressed as arbitrarily small uniform error on Ω. On an unbounded
  domain this uses uniform approximation even when the functions themselves are unbounded.
* The request to take Ω as regular as needed allows the disproof to use the compact convex
  square `[-1, 1]²`, which has nonempty interior. The post's affirmative cases for `n = 1, 2`
  and intervals in dimension one are context for the inclusion. The related-question link
  and the explanatory postscript give background and add no further claims to prove.
-/

namespace OMA.S_mo_487408

/-- The affine functions on Ω. -/
def affine {d : ℕ} (Ω : Set (Fin d → ℝ)) : Set (Ω → ℝ) :=
  {f | ∃ (u : Fin d → ℝ) (b : ℝ), ∀ x : Ω, f x = u ⬝ᵥ (x : Fin d → ℝ) + b}

/-- Pointwise maxima of a nonempty family of affine functions on Ω. -/
def maxAffine {d : ℕ} (Ω : Set (Fin d → ℝ)) (n : ℕ) (hn : 0 < n) : Set (Ω → ℝ) :=
  {f | ∃ L : Fin n → Ω → ℝ, (∀ k, L k ∈ affine Ω) ∧
    ∀ x : Ω, f x = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun k => L k x)}

/-- Nonempty finite sums of absolute values of affine functions, up to affine difference. -/
def absAffineSums {d : ℕ} (Ω : Set (Fin d → ℝ)) : Set (Ω → ℝ) :=
  {g | ∃ m : ℕ, 0 < m ∧ ∃ L : Fin m → Ω → ℝ, (∀ k, L k ∈ affine Ω) ∧
    (fun x => g x - ∑ k, |L k x|) ∈ affine Ω}

/-- Closure under uniform approximation. -/
def uniformClosure {α : Type*} (A : Set (α → ℝ)) : Set (α → ℝ) :=
  {f | ∀ ε : ℝ, 0 < ε → ∃ g ∈ A, ∀ x, |f x - g x| < ε}

theorem main :
    ∀ (d : ℕ) (Ω : Set (Fin d → ℝ)), IsClosed Ω → ∀ (n : ℕ) (hn : 0 < n),
      maxAffine Ω n hn ⊆ uniformClosure (absAffineSums Ω) := by
  sorry

end OMA.S_mo_487408
