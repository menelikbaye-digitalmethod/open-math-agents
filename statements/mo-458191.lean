import Mathlib

/-! # What is `dim D^λ` for the symmetric group?
https://mathoverflow.net/questions/458191

We test determination by size and core already on the p-regular shapes `(n)` and
`(n-1,1)` in characteristic two, for `n ≥ 4`. The former has one tabloid. For
the latter a tabloid is indexed by its bottom entry; the column antisymmetrizers
give differences of point vectors, whose span is the augmentation subspace.
-/
namespace OMA.S_mo_458191
abbrev K := ZMod 2

def aug (n : ℕ) : (Fin n → K) →ₗ[K] K where
  toFun x := ∑ i, x i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' a x := by simp [Finset.mul_sum]

def rad {d : ℕ} (S : Submodule K (Fin d → K)) : Submodule K S where
  carrier := {x | ∀ y : S, (∑ i, x.val i * y.val i) = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy z; simp [add_mul, Finset.sum_add_distrib, hx z, hy z]
  smul_mem' := by intro c x hx z; simp [mul_assoc, ← Finset.mul_sum, hx z]

noncomputable def simpleDim {d : ℕ} (S : Submodule K (Fin d → K)) :=
  Module.finrank K (S ⧸ rad S)

/-- Two-bead abacus for a shape `(a,b)`, padded with a zero part if necessary.
The beta numbers are `a+1,b`. Sliding beads up on their parity runners leaves
`{0,1}`, `{0,2}`, or `{1,3}`; converting back gives these three cores. -/
def core₂ (a b : ℕ) : List ℕ :=
  if (a+1)%2 ≠ b%2 then [] else if b%2 = 0 then [1] else [2,1]

/-- A size-and-2-core formula for the dimensions would have to satisfy these
simultaneous identities, even on the first two hook shapes alone. -/
theorem main : ∃ F : ℕ → List ℕ → ℕ, ∀ n ≥ 4,
    F n (core₂ n 0) = simpleDim (⊤ : Submodule K (Fin 1 → K)) ∧
    F n (core₂ (n-1) 1) = simpleDim (aug n).ker := by sorry
end OMA.S_mo_458191
