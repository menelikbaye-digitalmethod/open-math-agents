import Mathlib

/-! # Comparing long exact sequences for local cohomology
https://mathoverflow.net/questions/374500

Use degree zero of the constant integer sheaf on the real line. `H0 Z` is its group of global sections with support in the closed set `Z`. Take the two closed half-lines. The unknown higher group and the locally closed support group need not be computed: the result holds for *every* choice of the remaining groups and arrows satisfying exactness at the two indicated terms, hence in particular for the local cohomology arrows.
-/
namespace OMA.S_mo_374500

def H0 (Z : Set ℝ) : AddSubgroup (LocallyConstant ℝ ℤ) where
  carrier := {s | ∀ x ∉ Z, s x = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb x hx; change a x + b x = 0; rw [ha x hx, hb x hx, add_zero]
  neg_mem' := by intro a ha x hx; change -(a x) = 0; rw [ha x hx, neg_zero]

abbrev L := Set.Iic (0 : ℝ)
abbrev R := Set.Ici (0 : ℝ)

def mvSum : (H0 L × H0 R) →+ H0 (L ∪ R) where
  toFun p := ⟨p.1.val + p.2.val, by intro x hx; change p.1.val x + p.2.val x = 0; rw [p.1.property x (fun h => hx (Or.inl h)), p.2.property x (fun h => hx (Or.inr h)), add_zero]⟩
  map_zero' := by ext; simp
  map_add' := by intro a b; ext; simp; abel

theorem main : IsClosed L ∧ IsClosed R ∧
    ∀ (B D : Type) [AddCommGroup B] [AddCommGroup D]
      (δ : H0 (L ∪ R) →+ D) (f : H0 (L ∪ R) →+ B) (g : B →+ D),
      Function.Exact mvSum δ → Function.Exact f g →
      g.comp f = 0 ∧ δ ≠ g.comp f := by sorry

end OMA.S_mo_374500
