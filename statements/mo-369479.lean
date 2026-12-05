import Mathlib
/-! # Eilenberg–Zilber-type theorem for strict simplex indices
https://mathoverflow.net/questions/369479
-/
namespace OMA.S_mo_369479
open CategoryTheory SimplexCategory
abbrev Idx (n k : ℕ) := Fin (k+1) ↪o Fin (n+1)
abbrev V (A : CosimplicialObject AddCommGrpCat) (k : ℕ) := A.obj (SimplexCategory.mk k)
def face {n k : ℕ} (j : Idx n (k+1)) (r : Fin (k+2)) : Idx n k := (Fin.succAboveOrderEmb r).trans j
noncomputable def d (A : CosimplicialObject AddCommGrpCat) (k : ℕ) (x : V A k) : V A (k+1) := ∑ r : Fin (k+2), (-1 : ℤ)^r.val • A.map (SimplexCategory.δ r) x
noncomputable def ds (A : CosimplicialObject AddCommGrpCat) (n k : ℕ) (x : Idx n k → V A k) (j : Idx n (k+1)) : V A (k+1) := ∑ r : Fin (k+2), (-1 : ℤ)^r.val • A.map (SimplexCategory.δ r) (x (face j r))
def B (A : CosimplicialObject AddCommGrpCat) : (k : ℕ) → V A k → Prop
| 0, x => x = 0
| k+1, x => ∃ y, d A k y = x
def Bs (A : CosimplicialObject AddCommGrpCat) (n : ℕ) : (k : ℕ) → (Idx n k → V A k) → Prop
| 0, x => x = 0
| k+1, x => ∃ y, ds A n k y = x
/-- The proposed quasi-isomorphism in abelian groups: injectivity and surjectivity on cocycles modulo boundaries in each retained degree. -/
theorem main : ∀ (A : CosimplicialObject AddCommGrpCat.{0}) (n : ℕ), 0 < n → ∀ k ≤ n,
 (∀ x : V A k, (k = n ∨ d A k x = 0) → Bs A n k (fun _ => x) → B A k x) ∧
 (∀ y : Idx n k → V A k, (k = n ∨ ds A n k y = 0) → ∃ x : V A k, (k = n ∨ d A k x = 0) ∧ Bs A n k (fun i => y i - x)) := by sorry
end OMA.S_mo_369479
