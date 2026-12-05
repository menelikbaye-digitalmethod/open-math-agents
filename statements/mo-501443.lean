import Mathlib

/-!
# What does the automorphism group of a norm cone look like in general?

Source: https://mathoverflow.net/questions/501443 (Baylee V, 10 October 2025)
Credit: @sobrien032

> If $V$ is given any norm other than the Euclidean norm, then
> $\mathrm{Aut}(C) = \mathrm{Iso}_0(V) \times \mathbb R^*$.

`main` states this conjectured subgroup equality by testing membership on each side.

The space `V` ranges over all finite-dimensional real normed spaces. A Euclidean
norm means a norm induced by some real inner product on `V`. By the parallelogram
law and the Jordan–von Neumann theorem (`nonempty_innerProductSpace` in Mathlib),
`InnerProductSpaceable V` expresses exactly the existence of a compatible inner product.

The ambient real direct sum is the product `ℝ × V`. The set `cone` includes both
sheets, their boundary and the origin, using the inequality `‖v‖ ≤ |t|`. The ambient
group consists of real linear equivalences. An element is in `Aut(C)` when its image
of `cone` is equal to `cone`. The embedded product subgroup consists of maps
`(t, v) ↦ (c * t, c • U v)` with a real unit `c` (of either sign) and a surjective
real linear isometry `U` of `V`.

The light-cone motivation, illustrative cases and broad description request
provide context for the displayed yes/no conjecture. The request for literature
does not assert a mathematical proposition.
-/

namespace OMA.S_mo_501443

/-- The double norm cone in the ambient real vector space. -/
def cone (V : Type*) [NormedAddCommGroup V] : Set (ℝ × V) :=
  { p | ‖p.2‖ ≤ |p.1| }

/-- The displayed conjecture on norm cone automorphisms. -/
theorem main :
    ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
      ¬ InnerProductSpaceable V →
        ∀ A : (ℝ × V) ≃ₗ[ℝ] (ℝ × V),
          A '' (cone V) = cone V ↔
            ∃ (c : ℝˣ) (U : V ≃ₗᵢ[ℝ] V),
              ∀ p : ℝ × V, A p = ((c : ℝ) * p.1, (c : ℝ) • U p.2) := by
  sorry

end OMA.S_mo_501443
