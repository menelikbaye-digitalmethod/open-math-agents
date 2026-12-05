import Mathlib

/-! # What are the analogs of a Levi/Parabolic/Borel/Bruhat over the field with 1 element?
https://mathoverflow.net/questions/289246

Use the coordinate-set model for GL over F₁: flags are chains of subsets and the Weyl group acts by permutations. Number the coordinates in successive blocks of positive sizes d i; their disjoint union is a set of size ∑ i, d i.
-/
namespace OMA.S_mo_289246

/-- Stabilizer of the coordinate flag made of the successive initial unions of blocks. -/
def flagGroup {X : Type*} {k : ℕ} (label : X → Fin k) : Subgroup (Equiv.Perm X) where
  carrier := {w | ∀ j x, label (w x) ≤ j ↔ label x ≤ j}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb j x; exact (ha j (b x)).trans (hb j x)
  inv_mem' := by intro a ha j x; simpa using (ha j (a.symm x)).symm

/-- Borel, as the stabilizer of the complete coordinate flag. -/
def borel (n : ℕ) := flagGroup (id : Fin n → Fin n)

/-- The double coset B w B. -/
def cell (n : ℕ) (w : Equiv.Perm (Fin n)) : Set (Equiv.Perm (Fin n)) :=
  {g | ∃ a ∈ borel n, ∃ b ∈ borel n, g = a * w * b}

theorem main : (∀ (k : ℕ) (_ : 0 < k) (d : Fin k → ℕ) (_ : ∀ i, 0 < d i),
    let ι := Equiv.Perm.sigmaCongrRightHom (fun i => Fin (d i))
    Function.Injective ι ∧ ι.range = flagGroup (fun x : (Σ i, Fin (d i)) => x.1)) ∧
    ∀ n : ℕ, 0 < n → borel n = ⊥ ∧
      (∀ w, cell n w = {w}) ∧ (⋃ w, cell n w) = Set.univ := by sorry
end OMA.S_mo_289246
