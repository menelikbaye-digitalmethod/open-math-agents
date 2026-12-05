import Mathlib

namespace OMA.S_arxiv_2109_13501

inductive Move (n : ℕ) where
  | swap (i j : Fin n)
  | conj (i j : Fin n) (forward : Bool)

def onBasis {n : ℕ} (g : Move n) (x : Fin n → FreeGroup (Fin n)) : Fin n → FreeGroup (Fin n) :=
  match g with
  | .swap i j => x ∘ Equiv.swap i j
  | .conj i j forward => fun k => if k = i then
      if forward then x j * x i * (x j)⁻¹ else (x j)⁻¹ * x i * x j
    else x k

abbrev R := LaurentPolynomial ℤ

noncomputable def onCoordinates {n : ℕ} (g : Move n) (x : Fin n → R) : Fin n → R :=
  match g with
  | .swap i j => x ∘ Equiv.swap i j
  | .conj i j forward => fun k => if k = i then
      let t : R := LaurentPolynomial.T (if forward then 1 else -1)
      t * x i + (1 - t) * x j
    else x k

def faithful (n : ℕ) : Prop :=
  ∀ u v : List (Move n),
    (∀ (x : Fin n → R) (i j : Fin n),
      let a := u.foldr onCoordinates x
      let b := v.foldr onCoordinates x
      (a i - a j)^2 = (b i - b j)^2) →
    u.foldr onBasis FreeGroup.of = v.foldr onBasis FreeGroup.of

theorem main : ¬ faithful 3 ∧ ¬ faithful 4 := by sorry

end OMA.S_arxiv_2109_13501
