import Mathlib

namespace OMA.S_arxiv_2104_11006

abbrev Word (k s : ℕ) := Fin k → Fin s

def fiber {k s : ℕ} (J : Finset (Fin k)) (w : Word k s) : Finset (Word k s) :=
  Finset.univ.filter (fun y => ∀ i ∈ J, y i = w i)

/-- The LP relaxation in the full frequency coordinates of the designs:
each strength-t marginal is the replication index l, with N = l*s^t. -/
def feasible {k s : ℕ} (t l : ℕ) (x : Word k s → ℚ) : Prop :=
  (∀ w, 0 ≤ x w) ∧ ∀ J : Finset (Fin k), J.card = t →
    ∀ w : Word k s, ∑ y ∈ fiber J w, x y = l

def lpGroup (k s t l : ℕ) : Subgroup (Equiv.Perm (Word k s)) where
  carrier := {e | ∀ x, feasible t l x ↔ feasible t l (x ∘ e)}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {a b} ha hb x => (ha x).trans (hb (x ∘ a))
  inv_mem' := by
    intro e he x
    simpa [Function.comp_def] using (he (x ∘ e.symm)).symm

/-- The action of factor permutations on the independent level permutations. -/
def permuteFactors (k s : ℕ) : Equiv.Perm (Fin k) →* MulAut (Fin k → Equiv.Perm (Fin s)) where
  toFun e :=
    { toFun := fun f => f ∘ e.symm
      invFun := fun f => f ∘ e
      left_inv := by intro f; ext i j; simp [Function.comp_def]
      right_inv := by intro f; ext i j; simp [Function.comp_def]
      map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' := fun _ _ => rfl

abbrev Wreath (k s : ℕ) := SemidirectProduct (Fin k → Equiv.Perm (Fin s)) (Equiv.Perm (Fin k)) (permuteFactors k s)

/-- The binary OD group in its action on words. Ordinary independent level
flips and column permutations are augmented by exchanges of the reference
column with column i, which add bit i to every other bit. -/
def odGroup (k : ℕ) : Subgroup (Equiv.Perm (Word k 2)) :=
  Subgroup.closure {e |
    (∃ (p : Equiv.Perm (Fin k)) (a : Fin k → Equiv.Perm (Fin 2)),
      ∀ w i, e w i = a i (w (p i))) ∨
    (∃ i : Fin k, ∀ w j, e w j = if j=i then w j else w j + w i)}

/-- Full symmetry-group conjecture in Section 5 of Arquette and Bulutoglu,
arXiv:2104.11006. Group isomorphism is meant abstractly. -/
theorem main :
    (∀ k s t l : ℕ, 2 ≤ s → 0 < t → t ≤ k → 0 < l → (2 < s ∨ Odd t) →
      Nonempty (lpGroup k s t l ≃* Wreath k s)) ∧
    (∀ k t l : ℕ, 0 < t → t ≤ k → 0 < l → Even t →
      Nonempty (lpGroup k 2 t l ≃* odGroup k)) := by sorry

end OMA.S_arxiv_2104_11006
