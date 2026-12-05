import Mathlib

/-!
# Concrete Fourier matrices for finite groupoids and edge switching

Source: https://mathoverflow.net/questions/373080

In a connected finite groupoid choose a base object and one connector to each
object. Functions of arrows then become matrices of functions of loops at
that base. The Fourier matrix at any matrix representation of the loop group
sends convolution to block matrix multiplication. The switching graph of
fixed-size sets is connected, so remembering only the endpoints of switches
gives the pair groupoid, whose blocks are ordinary scalars.
-/

open CategoryTheory Matrix
open scoped BigOperators

namespace OMA.S_mo_373080

noncomputable section

abbrev ArrowFunction (J : Type*) [Groupoid J] := ∀ x y : J, (x ⟶ y) → ℂ

def chart {J : Type*} [Groupoid J] {o : J} (η : ∀ x, o ⟶ x) (x y : J) :
    (x ⟶ y) ≃ (o ⟶ o) where
  toFun f := η x ≫ f ≫ inv (η y)
  invFun g := inv (η x) ≫ g ≫ η y
  left_inv f := by simp [Category.assoc]
  right_inv g := by simp [Category.assoc]

def groupoidConvolution {J : Type*} [Groupoid J] [Fintype J] [∀ x y : J, Fintype (x ⟶ y)]
    (F G : ArrowFunction J) : ArrowFunction J :=
  fun x y h => ∑ z : J, ∑ a : x ⟶ z, F x z a * G z y (inv a ≫ h)

def loopConvolution {J : Type*} [Groupoid J] {o : J} [Fintype (o ⟶ o)]
    (f g : (o ⟶ o) → ℂ) (h : o ⟶ o) : ℂ :=
  ∑ a : o ⟶ o, f a * g (inv a ≫ h)

def chartEntries {J : Type*} [Groupoid J] {o : J} (η : ∀ x, o ⟶ x)
    (F : ArrowFunction J) (x y : J) (g : o ⟶ o) : ℂ := F x y ((chart η x y).symm g)

def groupoidFourier {J : Type*} [Groupoid J] {o : J} [Fintype (o ⟶ o)] (η : ∀ x, o ⟶ x)
    {k : ℕ} (ρ : (o ⟶ o) → Matrix (Fin k) (Fin k) ℂ) (F : ArrowFunction J) (x y : J) :
    Matrix (Fin k) (Fin k) ℂ :=
  ∑ g : o ⟶ o, chartEntries η F x y g • ρ g

def switchStep {E : Type*} [DecidableEq E] (S T : Finset E) : Prop :=
  ∃ a ∈ S, ∃ b ∉ S, T = insert b (S.erase a)

theorem main :
    (∀ (J : Type*) [Groupoid J] [Fintype J] [∀ x y : J, Fintype (x ⟶ y)]
      (o : J) (η : ∀ x, o ⟶ x),
      Function.Bijective (chartEntries η) ∧
      (∀ (F G : ArrowFunction J) (x y : J) (h : o ⟶ o),
        chartEntries η (groupoidConvolution F G) x y h =
          ∑ z : J, loopConvolution (chartEntries η F x z) (chartEntries η G z y) h) ∧
      (∀ (k : ℕ) (ρ : (o ⟶ o) → Matrix (Fin k) (Fin k) ℂ),
        (∀ g h, ρ (g ≫ h) = ρ g * ρ h) →
        ∀ (F G : ArrowFunction J) (x y : J),
          groupoidFourier η ρ (groupoidConvolution F G) x y =
            ∑ z : J, groupoidFourier η ρ F x z * groupoidFourier η ρ G z y) ∧
      (Subsingleton (o ⟶ o) → ∀ (F G : ArrowFunction J) (x y : J),
        chartEntries η (groupoidConvolution F G) x y (𝟙 o) =
          ∑ z : J, chartEntries η F x z (𝟙 o) * chartEntries η G z y (𝟙 o))) ∧
    (∀ (E : Type*) [DecidableEq E] (S T : Finset E),
      S.card = T.card → Relation.ReflTransGen switchStep S T) := by
  sorry

end
end OMA.S_mo_373080
