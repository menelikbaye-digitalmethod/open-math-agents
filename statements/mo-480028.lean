import Mathlib

/-!
A sharp bound on the size of a hyperplane section of the set of pairwise products
of binary coordinates. A hyperplane is represented by a nonzero linear form.
Source: https://mathoverflow.net/questions/480028
-/

namespace OMA.S_mo_480028

abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

def products {n : ℕ} (x : Fin n → ZMod 2) (e : Edge n) : ZMod 2 := x e.val.1 * x e.val.2

def productSet (n : ℕ) : Finset (Edge n → ZMod 2) :=
  Finset.univ.image products

theorem main :
    (∀ (n : ℕ) (L : (Edge n → ZMod 2) →ₗ[ZMod 2] ZMod 2), L ≠ 0 →
      ((productSet n).filter (fun y => L y = 0)).card + 2 ^ (n - 2) ≤ (productSet n).card) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ L : (Edge n → ZMod 2) →ₗ[ZMod 2] ZMod 2, L ≠ 0 ∧
      ((productSet n).filter (fun y => L y = 0)).card + 2 ^ (n - 2) = (productSet n).card) := by sorry

end OMA.S_mo_480028
