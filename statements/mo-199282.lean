import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

namespace OMA.S_mo_199282

open CategoryTheory MorphismProperty Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet

universe u

-- The family of left horn inclusions Λ[n + 1, i] -> Δ[n + 1] for 0 ≤ i < n + 1.
inductive leftHornInclusions : MorphismProperty SSet.{u} where
  | intro {n : ℕ} (i : Fin (n + 2)) (hn : i < Fin.last (n + 1)) :
    leftHornInclusions Λ[n + 1, i].ι

-- A morphism of simplicial sets is a left fibration if it has the right lifting property
-- with respect to all left horn inclusions.
def IsLeftFibration {X S : SSet.{u}} (q : X ⟶ S) : Prop :=
  leftHornInclusions.rlp q

-- The fiber of q : X ⟶ S over a 0-simplex s of S, as a subcomplex of X.
abbrev fiber {X S : SSet.{u}} (q : X ⟶ S) (s : S _⦋0⦌) : X.Subcomplex :=
  (Subcomplex.ofSimplex s).preimage q

-- Characterization of the covariant transport map f_! : X_s -> X_{s'} induced by an edge
-- f : Δ[1] -> S for a left fibration q : X -> S (Lurie, Higher Topos Theory, Lemma 2.1.1.4).
theorem main :
    ∀ {X S K : SSet.{u}} (q : X ⟶ S),
      IsLeftFibration q →
      ∀ (f : Δ[1] ⟶ S) (s s' : S _⦋0⦌),
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = s →
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = s' →
        ∀ (h : (fiber q s : SSet.{u}) ⊗ Δ[1] ⟶ X)
          (f_bang : (fiber q s : SSet.{u}) ⟶ (fiber q s' : SSet.{u})),
          ι₀ ≫ h = (fiber q s).ι →
          h ≫ q = snd _ Δ[1] ≫ f →
          f_bang ≫ (fiber q s').ι = ι₁ ≫ h →
          ∀ (η : K ⟶ (fiber q s : SSet.{u})) (η' : K ⟶ (fiber q s' : SSet.{u})),
            Nonempty (SSet.Homotopy η' (η ≫ f_bang)) ↔
              ∃ (p : K ⊗ Δ[1] ⟶ X)
                (p₀ : K ⟶ (fiber q s : SSet.{u}))
                (p₁ : K ⟶ (fiber q s' : SSet.{u})),
                p₀ ≫ (fiber q s).ι = ι₀ ≫ p ∧
                p₁ ≫ (fiber q s').ι = ι₁ ≫ p ∧
                p ≫ q = snd K Δ[1] ≫ f ∧
                Nonempty (SSet.Homotopy p₀ η) ∧
                Nonempty (SSet.Homotopy p₁ η') := by
  sorry

end OMA.S_mo_199282
