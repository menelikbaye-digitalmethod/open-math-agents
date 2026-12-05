import Mathlib

/-!
# A question about decomposing root system $A_{n}$

Source: https://mathoverflow.net/questions/480950 (Yuanjiu Lyu, 20 October 2024)
Credit: @sobrien032

> Our question is to find the minimal number $s(n):=\inf \left\{s\mid\Phi = \Phi_{1}\sqcup\dotsb\sqcup\Phi_{s} \text{ is a decomposition of }\Phi(n)\right\}$ for all such decomposition of $A_{n}$ except $s=1$.

> Hence, we conjecture that
> $s(n) = \lfloor \frac{n}{2} \rfloor + 2.$

`main` states that for every rank `n ≥ 2`, the least admissible size is `n / 2 + 2`.

Conventions:
* The standard real realization of type `A_n` uses all ordered differences `e_i - e_j`
  for distinct indices in `Fin (n + 1)`, with `e_i = Pi.single i 1`. These vectors
  lie in the sum-zero subspace. Their real spans lie there too, so computing the span
  in the ambient coordinate space gives the same intersection with the root set.
* A decomposition has more than one part, indexed by `Fin s`. Its parts are nonempty,
  pairwise disjoint and cover all roots, including both signs. Reducible subsystems
  are allowed, as in the source's `A_3` example.
* A part is exactly the intersection of the full root set with its own real linear
  span. This already ensures the root subsystem condition: reflection in a root of
  the part preserves the full root set and changes any vector by a multiple of that
  root, so it preserves the intersection. The other root system axioms are inherited
  on the part's span with the induced inner product.
* `IsLeast` expresses both attainability and minimality, and natural division by two
  gives the floor. At rank one there is only a single opposite pair of roots, which
  lies in one part under the span requirement, so there is no admissible size.
* The examples, reported partial results and geometric motivation are background.
  The request for a Lie-theoretic proof specifies a preferred method.
-/

namespace OMA.S_mo_480950

/-- The difference of two coordinate unit vectors. -/
noncomputable def rootVector {ι : Type*} [DecidableEq ι] (i j : ι) : ι → ℝ :=
  Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)

/-- All roots in the standard real coordinate realization of type `A_n`. -/
def roots (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {v | ∃ i j : Fin (n + 1), i ≠ j ∧ v = rootVector i j}

/-- Sizes of nontrivial decompositions into nonempty subsystems closed under real span
intersection with the full root set. -/
def admissibleSizes (n : ℕ) : Set ℕ :=
  {s | 1 < s ∧ ∃ parts : Fin s → Set (Fin (n + 1) → ℝ),
    (∀ k, (parts k).Nonempty) ∧
    (Pairwise fun k l => Disjoint (parts k) (parts l)) ∧
    (⋃ k, parts k) = roots n ∧
    ∀ k, parts k = roots n ∩ (Submodule.span ℝ (parts k) : Set (Fin (n + 1) → ℝ))}

/-- The conjectured minimum in every rank admitting a nontrivial decomposition. -/
theorem main : ∀ n : ℕ, 2 ≤ n → IsLeast (admissibleSizes n) (n / 2 + 2) := by
  sorry

end OMA.S_mo_480950
