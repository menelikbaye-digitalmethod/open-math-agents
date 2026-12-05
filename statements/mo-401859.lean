import Mathlib

/-!
# L-theory of additive category

Source: https://mathoverflow.net/questions/401859
Credit: @pankajarm

What is stated:
Refutation of the claim quoted from the proof of Lemma 4.17 in the question:
it is NOT true in general that if `A` is a full additive subcategory of an
additive category `B` such that the inclusion `F : A ⥤ B` induces an
isomorphism on split Grothendieck groups `K₀(A) ≅ K₀(B)`, then every chain
complex in `B` is chain-homotopy equivalent to a chain complex in `A`.
We construct explicit small additive categories `A` and `B` and a fully
faithful additive functor `F : A ⥤ B` inducing a bijection `K₀(A) → K₀(B)`,
together with a `ℤ`-graded chain complex `C` in `B` that is not homotopy
equivalent to `F(D)` for any chain complex `D` in `A`.

Reading choices:
- Additive categories are modeled as small categories equipped with
  `Preadditive`, `HasZeroObject`, `HasBinaryBiproducts`, and
  `HasFiniteBiproducts`.
- A full additive subcategory is modeled as a fully faithful additive functor
  `F : A ⥤ B` between small additive categories.
- The split Grothendieck group `K₀(C)` of a small additive category `C` is
  defined via the standard Grothendieck construction on pairs `(X, Y)`
  representing `[X] - [Y]`, modulo stable isomorphism
  `(X₁ ⊞ Y₂) ⊞ Z ≅ (X₂ ⊞ Y₁) ⊞ Z`, and `K0Map F : K₀(A) → K₀(B)` is the
  induced map `(X, Y) ↦ (F X, F Y)`.
- Chain complexes are `ℤ`-graded (`ChainComplex B ℤ`) with standard chain
  homotopy equivalence (`HomotopyEquiv`).

Asks left out:
- The `L`-theory isomorphism statement itself (which the answer explicitly
  distinguishes from the chain-complex claim) and additional hypotheses
  such as Thomason's theorem on triangulated subcategories.

How it is settled:
Disproved directly by an Eilenberg-swindle counterexample in the spirit of the
posted answer: let `B` be the small skeletal additive category of
at-most-countably-dimensional `ℚ`-vector spaces (`Option ℕ`, where `some n`
represents `Fin n →₀ ℚ` and `none` represents `ℕ →₀ ℚ`), and let `A` be the
zero category embedded at `some 0`. Since `X ⊞ none ≅ none` for every
`X : B`, every two pairs are stably isomorphic via `Z = none`, so `K₀(B)` is
trivial and `K₀(A) → K₀(B)` is bijective. However, the chain complex `C`
concentrated in degree `0` with `C.X 0 = some 1` (`ℚ`) has nonzero identity
morphism in degree `0` and all differentials zero, so it cannot be homotopy
equivalent to any complex of zero objects from `A`.
-/

namespace OMA.S_mo_401859

open CategoryTheory CategoryTheory.Limits

def k0Setoid (C : Type) [SmallCategory C] [Preadditive C] [HasBinaryBiproducts C] :
    Setoid (C × C) where
  r p q := ∃ Z : C, Nonempty (((p.1 ⊞ q.2) ⊞ Z) ≅ ((q.1 ⊞ p.2) ⊞ Z))
  iseqv :=
    ⟨fun p => ⟨p.1, ⟨Iso.refl _⟩⟩,
     fun ⟨Z, ⟨e⟩⟩ => ⟨Z, ⟨e.symm⟩⟩,
     fun {p q r} ⟨Z₁, ⟨e₁⟩⟩ ⟨Z₂, ⟨e₂⟩⟩ =>
       ⟨(q.1 ⊞ q.2) ⊞ (Z₁ ⊞ Z₂), ⟨by
         have h1 : ((p.1 ⊞ r.2) ⊞ ((q.1 ⊞ q.2) ⊞ (Z₁ ⊞ Z₂))) ≅
             (((p.1 ⊞ q.2) ⊞ Z₁) ⊞ ((q.1 ⊞ r.2) ⊞ Z₂)) :=
           { hom := biprod.lift
               (biprod.lift
                 (biprod.lift (biprod.fst ≫ biprod.fst)
                   (biprod.snd ≫ biprod.fst ≫ biprod.snd))
                 (biprod.snd ≫ biprod.snd ≫ biprod.fst))
               (biprod.lift
                 (biprod.lift (biprod.snd ≫ biprod.fst ≫ biprod.fst)
                   (biprod.fst ≫ biprod.snd))
                 (biprod.snd ≫ biprod.snd ≫ biprod.snd))
             inv := biprod.lift
               (biprod.lift (biprod.fst ≫ biprod.fst ≫ biprod.fst)
                 (biprod.snd ≫ biprod.fst ≫ biprod.snd))
               (biprod.lift
                 (biprod.lift (biprod.snd ≫ biprod.fst ≫ biprod.fst)
                   (biprod.fst ≫ biprod.fst ≫ biprod.snd))
                 (biprod.lift (biprod.fst ≫ biprod.snd)
                   (biprod.snd ≫ biprod.snd)))
             hom_inv_id := by
               apply biprod.hom_ext <;> apply biprod.hom_ext <;>
                 (try apply biprod.hom_ext) <;> simp
             inv_hom_id := by
               apply biprod.hom_ext <;> apply biprod.hom_ext <;>
                 (try apply biprod.hom_ext) <;> simp }
         have h2 : (((q.1 ⊞ p.2) ⊞ Z₁) ⊞ ((r.1 ⊞ q.2) ⊞ Z₂)) ≅
             ((r.1 ⊞ p.2) ⊞ ((q.1 ⊞ q.2) ⊞ (Z₁ ⊞ Z₂))) :=
           { hom := biprod.lift
               (biprod.lift (biprod.snd ≫ biprod.fst ≫ biprod.fst)
                 (biprod.fst ≫ biprod.fst ≫ biprod.snd))
               (biprod.lift
                 (biprod.lift (biprod.fst ≫ biprod.fst ≫ biprod.fst)
                   (biprod.snd ≫ biprod.fst ≫ biprod.snd))
                 (biprod.lift (biprod.fst ≫ biprod.snd)
                   (biprod.snd ≫ biprod.snd)))
             inv := biprod.lift
               (biprod.lift
                 (biprod.lift (biprod.snd ≫ biprod.fst ≫ biprod.fst)
                   (biprod.fst ≫ biprod.snd))
                 (biprod.snd ≫ biprod.snd ≫ biprod.fst))
               (biprod.lift
                 (biprod.lift (biprod.fst ≫ biprod.fst)
                   (biprod.snd ≫ biprod.fst ≫ biprod.snd))
                 (biprod.snd ≫ biprod.snd ≫ biprod.snd))
             hom_inv_id := by
               apply biprod.hom_ext <;> apply biprod.hom_ext <;>
                 (try apply biprod.hom_ext) <;> simp
             inv_hom_id := by
               apply biprod.hom_ext <;> apply biprod.hom_ext <;>
                 (try apply biprod.hom_ext) <;> simp }
         exact h1.trans ((biprod.mapIso e₁ e₂).trans h2)⟩⟩⟩

def K0 (C : Type) [SmallCategory C] [Preadditive C] [HasBinaryBiproducts C] : Type :=
  Quotient (k0Setoid C)

noncomputable def K0Map {A B : Type} [SmallCategory A] [SmallCategory B]
    [Preadditive A] [Preadditive B]
    [HasBinaryBiproducts A] [HasBinaryBiproducts B]
    (F : A ⥤ B) [F.Additive] : K0 A → K0 B :=
  Quotient.lift (fun p : A × A => Quotient.mk (k0Setoid B) (F.obj p.1, F.obj p.2))
    (fun p q ⟨Z, ⟨e⟩⟩ => Quotient.sound ⟨F.obj Z, ⟨by
      have mapBiprodIso : ∀ X Y : A, F.obj (X ⊞ Y) ≅ (F.obj X ⊞ F.obj Y) := fun X Y =>
        { hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
          inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
          hom_inv_id := by
            rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add,
              biprod.total, F.map_id]
          inv_hom_id := by
            apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
              simp [← F.map_comp] }
      have hL : ((F.obj p.1 ⊞ F.obj q.2) ⊞ F.obj Z) ≅ F.obj ((p.1 ⊞ q.2) ⊞ Z) :=
        (biprod.mapIso (mapBiprodIso p.1 q.2).symm (Iso.refl (F.obj Z))).trans
          (mapBiprodIso (p.1 ⊞ q.2) Z).symm
      have hR : F.obj ((q.1 ⊞ p.2) ⊞ Z) ≅ ((F.obj q.1 ⊞ F.obj p.2) ⊞ F.obj Z) :=
        (mapBiprodIso (q.1 ⊞ p.2) Z).trans
          (biprod.mapIso (mapBiprodIso q.1 p.2) (Iso.refl (F.obj Z)))
      exact hL.trans ((F.mapIso e).trans hR)⟩⟩)

theorem main :
    ∃ (A B : Type) (_ : SmallCategory A) (_ : SmallCategory B)
      (_ : Preadditive A) (_ : Preadditive B)
      (_ : HasZeroObject A) (_ : HasZeroObject B)
      (_ : HasBinaryBiproducts A) (_ : HasBinaryBiproducts B)
      (_ : HasFiniteBiproducts A) (_ : HasFiniteBiproducts B)
      (F : A ⥤ B) (_ : F.Full) (_ : F.Faithful) (_ : F.Additive),
      Function.Bijective (K0Map F) ∧
      ∃ C : ChainComplex B ℤ,
        ∀ D : ChainComplex A ℤ,
          IsEmpty (HomotopyEquiv C ((F.mapHomologicalComplex _).obj D)) := by
  sorry

end OMA.S_mo_401859
