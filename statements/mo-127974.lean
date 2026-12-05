import Mathlib

/-! Source: https://mathoverflow.net/questions/127974 -/

namespace OMA.S_mo_127974

def step {R : Type} [CommRing R] (n : ℕ) (x : R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if j.val < i.val then x else 1

def product {R : Type} [CommRing R] (n : ℕ) (xs : List R) : Matrix (Fin n) (Fin n) R :=
  (xs.map (step n)).prod

def entry {R : Type} [Zero R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (j : Fin n) (r : ℕ) :=
  if h : r < n then M ⟨r,h⟩ j else 0

def diff {R : Type} [Sub R] : ℕ → (ℕ → R) → ℕ → R
  | 0, f, r => f r
  | k+1, f, r => diff k (fun u => f (u+1)-f u) r

theorem main : ∀ (R : Type) [CommRing R] (n : ℕ),
    (∀ (x : R) (xs : List R) (i j : Fin n),
      product n (x::xs) i j = (∑ t, product n xs t j) +
        (x-1) * ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < i.val), product n xs t j) ∧
    ∀ (xs : List R) (j : Fin n) (r : ℕ), r+xs.length < n →
      diff xs.length (entry (product n xs) j) r =
        (xs.map (fun x => x-1)).prod * (if r=j.val then 1 else 0) := by sorry

end OMA.S_mo_127974
