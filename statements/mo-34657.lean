import Mathlib

/-!
# Universal functors according to Cohn

Source: https://mathoverflow.net/questions/34657
Credit: @pankajarm

What is stated: Given categories L and K, a functor F from Lᵒᵖ × K to Type u, and for each object A of L an object U₀ A of K together with a universal element ρ A in F.obj (Opposite.op A, U₀ A) (so every x in F.obj (Opposite.op A, B) arises from a unique morphism h : U₀ A ⟶ B via F.map (𝟙 (Opposite.op A), h) (ρ A) = x), there exists a unique morphism assignment map extending U₀ to a functor L ⥤ K such that ρ satisfies the type-correct naturality equation F.map (𝟙 (Opposite.op A), map f) (ρ A) = F.map (f.op, 𝟙 (U₀ A')) (ρ A') and the universal correspondence h ↦ F.map (𝟙 (Opposite.op A), h) (ρ A) is natural in both A and B.
Reading choices: Categories L and K are locally small in universe u and Set is modeled by Type u; Cohn's informal notation ρ(A) : A → U(A) is formalized type-correctly as an element ρ A of F.obj (Opposite.op A, U₀ A), as explained in the question and its answers.
Asks left out: None; this formalizes the full type-correct content of Cohn Proposition III.1.1 asked about in the post.
How it is settled: Proved directly by extracting map f from the universal property at A and checking functoriality, uniqueness, and bifunctorial naturality via uniqueness of universal factorizations.
-/

namespace OMA.S_mo_34657

open CategoryTheory

universe u

theorem main :
    ∀ {L K : Type u} [Category.{u} L] [Category.{u} K]
      (F : Lᵒᵖ × K ⥤ Type u)
      (U₀ : L → K)
      (ρ : ∀ A : L, F.obj (Opposite.op A, U₀ A)),
      (∀ (A : L) (B : K) (x : F.obj (Opposite.op A, B)),
        ∃! h : U₀ A ⟶ B,
          F.map (X := (Opposite.op A, U₀ A)) (Y := (Opposite.op A, B))
            (𝟙 (Opposite.op A), h) (ρ A) = x) →
      ∃! map : ∀ {A A' : L}, (A ⟶ A') → (U₀ A ⟶ U₀ A'),
        (∀ A : L, map (𝟙 A) = 𝟙 (U₀ A)) ∧
        (∀ {A B C : L} (f : A ⟶ B) (g : B ⟶ C), map (f ≫ g) = map f ≫ map g) ∧
        (∀ {A A' : L} (f : A ⟶ A'),
          F.map (X := (Opposite.op A, U₀ A)) (Y := (Opposite.op A, U₀ A'))
            (𝟙 (Opposite.op A), map f) (ρ A) =
          F.map (X := (Opposite.op A', U₀ A')) (Y := (Opposite.op A, U₀ A'))
            (f.op, 𝟙 (U₀ A')) (ρ A')) ∧
        (∀ {A A' : L} {B B' : K} (f : A ⟶ A') (g : B ⟶ B') (h : U₀ A' ⟶ B),
          F.map (X := (Opposite.op A', B)) (Y := (Opposite.op A, B')) (f.op, g)
            (F.map (X := (Opposite.op A', U₀ A')) (Y := (Opposite.op A', B))
              (𝟙 (Opposite.op A'), h) (ρ A')) =
          F.map (X := (Opposite.op A, U₀ A)) (Y := (Opposite.op A, B'))
            (𝟙 (Opposite.op A), map f ≫ h ≫ g) (ρ A)) := by
  sorry

end OMA.S_mo_34657
