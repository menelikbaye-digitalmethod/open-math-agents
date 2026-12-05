import Mathlib

/-!
# Equivariant homotopy to a non-surjective map from a torus to a sphere

Source: https://mathoverflow.net/questions/473332 (Arash, 2024-06-16; CC BY-SA).
Credit: @Toolbloxindex

For a $\mathbb{Z}_2$-equivariant map $f: (S^1)^n \rightarrow S^2$, the question is
“Is it true that if $f$ is null-homotopic, then $f$ is $\mathbb{Z}_2$-homotopic to a non-surjective map from $n$-torus to $2$-sphere?”

Conventions: The dimension $n$ ranges over $\mathbb{N}$. The torus is the product of Mathlib's
unit circle in $\mathbb{C}$ indexed by `Fin n` with its product topology. The 2-sphere is the
unit metric sphere in real Euclidean 3-space with its subspace topology. The nonidentity
element of $\mathbb{Z}_2$ acts by simultaneous coordinatewise negation on the torus and by
negation on the sphere. Maps are Mathlib continuous maps, ordinary null-homotopy is
`ContinuousMap.Nullhomotopic`, and an equivariant homotopy is a Mathlib `ContinuousMap.Homotopy`
whose slices at every time in the real unit interval are equivariant. Non-surjectivity is the
negation of `Function.Surjective`.

Not stated here: The withdrawn suggestion in the comments that dimension rules out surjectivity
for $n=1$.
-/

namespace OMA.S_mo_473332

/-- The product of `n` unit circles with the product topology. -/
abbrev Torus (n : ℕ) := Fin n → Circle

/-- The unit sphere in real Euclidean 3-space with its subspace topology. -/
abbrev SphereTwo := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The simultaneous antipodal map on all the circle factors. -/
noncomputable def torusAntipode {n : ℕ} (x : Torus n) : Torus n :=
  fun i => -(x i)

/-- A map commutes with the nonidentity elements of the two antipodal actions. -/
def AntipodalEquivariant {n : ℕ} (f : Torus n → SphereTwo) : Prop :=
  ∀ x, f (torusAntipode x) = -(f x)

theorem main :
    ∀ (n : ℕ) (f : C(Torus n, SphereTwo)),
      (AntipodalEquivariant f →
        (f.Nullhomotopic →
          ∃ g : C(Torus n, SphereTwo), (¬ Function.Surjective g) ∧
            ∃ H : f.Homotopy g,
              ∀ t : unitInterval, AntipodalEquivariant (fun x => H (t, x)))) := by
  sorry

end OMA.S_mo_473332
