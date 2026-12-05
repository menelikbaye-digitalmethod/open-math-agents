import Mathlib

/-!
# Ore condition of morphisms whose cone lies in a triangulated subcategory

Source: https://mathoverflow.net/questions/476039 (Momo1695, 30 July 2024)
Credit: @sobrien032

(Ore condition) Let $t: Z\longrightarrow Y$ be in $\Sigma_\mathcal{D}$. Then for each                                $g: M \longrightarrow Y$ in $\mathcal{T}$ there is an $s\in \Sigma_\mathcal{D}$ and an $h \in \mathcal{T}$ making the diagram

$$\require{AMScd}
\begin{CD}
W @>{h}>> Z\\
@V{s}VV @V{t}VV \\
M @>{g}>> Y
\end{CD}$$

commute. Moreover, the symmetric statement, where $s$ is given and $t$ exists, holds too.

The theorem main states both Ore squares for the class of morphisms with cone in D.

Conventions:
* T is a triangulated category with arbitrary object and morphism universes.
  Mathlib presents its structure by a preadditive category with a zero object,
  additive integer shifts, distinguished triangles, and the octahedral axiom.
* D is the full subcategory cut out by an object property with Mathlib's
  ObjectProperty.IsTriangulated structure. The class Sigma_D is Mathlib's D.trW.
  A morphism f : X ⟶ Y belongs to it if there is a distinguished triangle
  X ⟶ Y ⟶ C ⟶ X⟦1⟧ whose first map is f and whose third object C lies in D.
  For an isomorphism-closed D, this agrees with membership of any chosen cone.
  For a full subcategory given by a predicate, it is equivalently membership
  of any chosen cone in the isomorphism closure of D.
* In the first square t and g have common target Y and W is existential.
  In the symmetric square s and h have common source W and Y is existential.
  Composition h ≫ t = s ≫ g expresses commutativity in both cases.
* The opening multiplicative-system motivation and the request for a hint
  about Neeman's construction provide context for the two asserted Ore squares.
  The witnesses are arbitrary, as in the Ore condition.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated

namespace OMA.S_mo_476039

universe u v

/-- The two Ore conditions for morphisms with cone in a triangulated subcategory. -/
theorem main :
    ∀ (T : Type u) [Category.{v} T] [HasZeroObject T] [HasShift T ℤ]
      [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive]
      [Pretriangulated T] [IsTriangulated T]
      (D : ObjectProperty T) [D.IsTriangulated],
      (∀ (Z M Y : T) (t : Z ⟶ Y) (g : M ⟶ Y), D.trW t →
        ∃ (W : T) (s : W ⟶ M) (h : W ⟶ Z), D.trW s ∧ h ≫ t = s ≫ g) ∧
      (∀ (W Z M : T) (s : W ⟶ M) (h : W ⟶ Z), D.trW s →
        ∃ (Y : T) (t : Z ⟶ Y) (g : M ⟶ Y), D.trW t ∧ h ≫ t = s ≫ g) := by
  sorry

end OMA.S_mo_476039
