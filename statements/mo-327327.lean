import Mathlib

namespace OMA.S_mo_327327

/-- Length of a shortest word in the given generators and their inverses. -/
noncomputable def wordLength {G : Type} [Group G] (S : Finset G) (x : G) : ℕ :=
  sInf {n : ℕ | ∃ w : List G, w.length = n ∧ w.prod = x ∧
    ∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S}

def Undistorted {G : Type} [Group G] (S : Finset G) (g : G) : Prop :=
  ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
    ∀ n : ℤ, (n : ℝ) / A - B ≤ (wordLength S (g ^ n) : ℝ)

/-- MathOverflow 327327. Does there exist a finitely presented group with
an infinite-order element in which all infinite-order elements are distorted? -/
theorem main :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
      (∃ g : G, ¬ IsOfFinOrder g) ∧
      ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
        ∀ g : G, ¬ IsOfFinOrder g → ¬ Undistorted S g := by
  sorry

end OMA.S_mo_327327
