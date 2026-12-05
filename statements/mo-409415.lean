import Mathlib

/-!
# A convex version of the bounding number

Source: https://mathoverflow.net/questions/409415 (Taras Banakh, 2021-11-25; CC BY-SA).
Credit: @Toolbloxindex

For a linearly independent subset $B$ of a separable Banach space $X$, with $|B|<\mathfrak b$,
and a countable subset $C$ of $B$, the question is: Can $B\setminus C$ be covered by countably many compact convex subsets of $X\setminus C$?

Conventions: $\omega^\omega$ is `ℕ → ℕ` with the product topology of discrete naturals. The
bounding number is the infimum of `Cardinal.mk` of subtypes of this space that admit no
countable compact cover. `Cardinal.lift` places it in the cardinal universe of $B$.
Banach spaces are modeled by complete normed real vector spaces in any universe, with
`TopologicalSpace.SeparableSpace` for separability. `LinearIndependent ℝ` is applied to
the subtype inclusion of $B$. Countability of $C$ uses `Set.Countable`. Countable covers
are indexed by `ℕ`, with repetition and empty pieces allowed. `IsCompact` and `Convex ℝ`
are taken in the ambient space for each piece, which must be contained in the complement
of $C$. Coverage is containment in the union of the pieces.

Not stated here: The nonconvex Polish-space covering observation, the definition and bounds of
$\mathfrak b'$, the reformulation as $\mathfrak b'=\mathfrak b$, and Problem 2.
-/

namespace OMA.S_mo_409415

universe u

/-- The least cardinality of a subset of Baire space with no countable compact cover. -/
noncomputable def boundingCardinal : Cardinal.{0} :=
  sInf {c : Cardinal.{0} | ∃ A : Set (ℕ → ℕ),
    Cardinal.mk ↥A = c ∧
      (¬ ∃ K : ℕ → Set (ℕ → ℕ), (∀ n, IsCompact (K n)) ∧ A ⊆ Set.iUnion K)}

theorem main :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (B : Set X),
      (LinearIndependent ℝ (fun x : B => (x : X)) →
        Cardinal.mk ↥B < Cardinal.lift.{u, 0} boundingCardinal →
        ∀ C : Set X, (C ⊆ B → C.Countable →
          ∃ K : ℕ → Set X,
            (∀ n, IsCompact (K n) ∧ Convex ℝ (K n) ∧ K n ⊆ Cᶜ) ∧
              B \ C ⊆ Set.iUnion K)) := by sorry

end OMA.S_mo_409415
