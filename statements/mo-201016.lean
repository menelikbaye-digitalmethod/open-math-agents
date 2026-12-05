import Mathlib

/-!
# Connectedness of fibers for flat, proper morphism

Source: https://mathoverflow.net/questions/201016 (user45397, 25 March 2015)
Credit: @sobrien032

Question (MathOverflow 201016). Let $f:X \to Y$ be a flat proper morphism of
noetherian schemes of finite type over a field. Assume that $Y$ is an integral scheme and the
generic fiber of $f$ is irreducible of dimension $1$. Is it then true that every closed fiber of
$f$ is connected?

`main` states the affirmative claim.

Conventions:
* The field `k` is arbitrary. The two schemes have structure maps to `Spec k`. The equation
  `f ≫ y = x` expresses the usual reading of a morphism of schemes over a common field.
  Finite type of each structure map is expressed by `LocallyOfFiniteType` and `QuasiCompact`.
* `IsNoetherian`, `IsIntegral`, `Flat`, and `IsProper` are the Mathlib scheme and morphism
  properties. The integral target has the generic point `genericPoint Y`.
* `f.fiber t` is the scheme-theoretic fiber over the residue field of `t`. Irreducibility,
  dimension, and connectedness are those of its underlying topological space. Dimension means
  Krull dimension, and a closed point is one whose singleton is closed.
* The question uses ordinary fibers and ordinary irreducibility and connectedness. No passage
  to algebraic closures of residue fields is imposed. The entire question body is formalized.
-/

namespace OMA.S_mo_201016

open AlgebraicGeometry CategoryTheory

/-- In the stated situation every fiber over a closed point of the target is connected. -/
theorem main :
    ∀ (k : Type*) [Field k] (X Y : Scheme) [IsIntegral Y]
      (x : X ⟶ Spec (.of k)) (y : Y ⟶ Spec (.of k)) (f : X ⟶ Y),
      f ≫ y = x →
      IsNoetherian X → IsNoetherian Y →
      LocallyOfFiniteType x → QuasiCompact x →
      LocallyOfFiniteType y → QuasiCompact y →
      Flat f → IsProper f →
      IrreducibleSpace (f.fiber (genericPoint Y)) →
      topologicalKrullDim (f.fiber (genericPoint Y)) = 1 →
      ∀ t : Y, IsClosed ({t} : Set Y) → ConnectedSpace (f.fiber t) := by
  sorry

end OMA.S_mo_201016
