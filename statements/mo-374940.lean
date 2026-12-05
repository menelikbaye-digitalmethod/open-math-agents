import Mathlib

/-! # Continuity property for Čech cohomology
https://mathoverflow.net/questions/374940

We state the well-definedness prerequisite of the proposed continuity formula:
for compatible presheaves on the stages, the image of an open of the inverse
limit must be open at each stage in order for the prescribed evaluation to
have an argument in its domain. A disproof here refutes the construction as
stated, not continuity for a differently defined limit presheaf.
-/

open CategoryTheory

namespace OMA.S_mo_374940

theorem main :
    ∀ (I : Type) [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
      (X : I → Type) [t : ∀ i, TopologicalSpace (X i)]
      [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
      (f : ∀ {i j : I}, i ≤ j → X j → X i),
      (∀ i, f (le_refl i) = id) →
      (∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
        f (hij.trans hjk) = f hij ∘ f hjk) →
      (∀ i j (hij : i ≤ j), Continuous (f hij)) →
      ∀ (hop : ∀ i j (hij : i ≤ j), IsOpenMap (f hij))
        (Γ : ∀ i, (TopologicalSpace.Opens (X i))ᵒᵖ ⥤ AddCommGrpCat.{0}),
        (∀ i j (hij : i ≤ j) (U : TopologicalSpace.Opens (X j)),
          (Γ i).obj (Opposite.op ⟨f hij '' (U : Set (X j)), hop i j hij _ U.isOpen⟩) =
          (Γ j).obj (Opposite.op U)) →
        ∀ (U : TopologicalSpace.Opens
          {x : ∀ i, X i // ∀ i j (hij : i ≤ j), f hij (x j) = x i}) (i : I),
          IsOpen ((fun (x : {x : ∀ i, X i // ∀ i j (hij : i ≤ j), f hij (x j) = x i}) => x.val i) '' U.1) := by
  sorry

end OMA.S_mo_374940
