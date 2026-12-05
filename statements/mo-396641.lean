import Mathlib

/-!
# Nontrivial purely even A∞-algebras

Source: https://mathoverflow.net/questions/396641
Credit: @harryxo

The question asks for an example of a nontrivial ℤ/2-graded A∞-algebra
whose odd component is zero.

Formalization notes:
* The vector space `V` is the entire even component. The requirement
  `m n = 0` for odd `n` enforces that each operation has degree `2 - n`
  modulo two, since all its inputs are even and the odd component is zero.
* Multilinear maps on `Fin n`-indexed tuples express the maps out of
  the tensor powers. We use the uncurved convention (`m 0 = 0`) and
  the Stasheff identities with sign `(-1) ^ (r + s * t)`. All inputs
  are even, so there is no further sign from moving the inner operation
  past the first `r` inputs.
* Nontriviality means that some operation of arity greater than two is
  nonzero. The question supplies no strict unit requirement.
-/

open scoped BigOperators

namespace OMA.S_mo_396641

/-- Replace the consecutive block of length `s` by its image under `m s`. -/
def insertOperation {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (m : (n : ℕ) → MultilinearMap K (fun _ : Fin n => V) V)
    (r s t : ℕ) (x : Fin (r + s + t) → V) (i : Fin (r + 1 + t)) : V :=
  if h : i.val < r then
    x ⟨i.val, by omega⟩
  else if h' : i.val = r then
    m s (fun j => x ⟨r + j.val, by omega⟩)
  else
    x ⟨i.val + s - 1, by omega⟩

/-- The Stasheff identities, summing over `r + s + t = n` with `s ≥ 1`. -/
def stasheff {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (m : (n : ℕ) → MultilinearMap K (fun _ : Fin n => V) V) : Prop :=
  ∀ n (x : Fin n → V),
    (∑ r : Fin (n + 1), ∑ j : Fin (n - r.val),
      let s := j.val + 1
      let t := n - r.val - s
      (-1 : K) ^ (r.val + s * t) •
        m (r.val + 1 + t) (insertOperation m r.val s t (fun i =>
          x (Fin.cast (by dsimp [s, t]; omega) i)))) = 0

theorem main :
    ∃ (K : Type) (_ : Field K) (V : Type) (_ : AddCommGroup V) (_ : Module K V)
      (m : (n : ℕ) → MultilinearMap K (fun _ : Fin n => V) V),
      m 0 = 0 ∧ (∀ n, Odd n → m n = 0) ∧ stasheff m ∧
        ∃ n, 2 < n ∧ m n ≠ 0 := by
  sorry

end OMA.S_mo_396641
