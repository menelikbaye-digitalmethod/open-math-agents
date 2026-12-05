import Mathlib

/-!
# Pushforward of tensor product of holomorphic vector bundles
Source: https://mathoverflow.net/questions/266451

Counterexample setting: the projection of the complex projective line to a point.
A list `a` represents the direct sum of the line bundles `𝒪(d)` for its entries
degrees `d`.  The two components of `cohom a` are the dimensions of the
H⁰ and H¹ fibers, computed by the standard monomial description on ℙ¹.
The K-theoretic pushforward is their alternating difference.  Tensoring direct
sums adds the degrees pairwise.
-/
namespace OMA.S_mo_266451

noncomputable def cohom (a : List ℤ) : ℕ × ℕ :=
  ((a.map (fun d => (Finset.Icc (0 : ℤ) d).card)).sum,
   (a.map (fun d => (Finset.Ioo d (0 : ℤ)).card)).sum)

noncomputable def tensorDegrees (a b : List ℤ) : List ℤ :=
  a.flatMap fun d => b.map fun e => d + e

noncomputable def index (a : List ℤ) : ℤ := (cohom a).1 - ((cohom a).2 : ℤ)

/-- The individual derived pushforwards do not determine the pushforward of
 tensor products, even in the special case of ℙ¹ projected to a point. -/
theorem main : ¬ (∃ f : (ℕ × ℕ) → (ℕ × ℕ) → ℤ, ∀ a b : List ℤ,
    f (cohom a) (cohom b) = index (tensorDegrees a b)) := by
  sorry

end OMA.S_mo_266451
