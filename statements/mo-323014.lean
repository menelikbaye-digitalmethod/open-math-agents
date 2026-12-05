import Mathlib

/-! # Constructive proof of Swan theorem
The proposed control excluding alternating stabilizers.
Source: https://mathoverflow.net/questions/323014
-/
namespace OMA.S_mo_323014

abbrev Sn (n : ℕ) := Equiv.Perm (Fin n)

/-- On a finite set, all integer-valued functions are finite linear combinations of point masses. -/
def permRep (G X : Type) [Group G] [MulAction G X] : G →* ((X → ℤ) ≃ₗ[ℤ] (X → ℤ)) where
  toFun g := {
    toFun := fun v x => v (g⁻¹ • x)
    invFun := fun v x => v (g • x)
    left_inv := by intro v; ext x; simp
    right_inv := by intro v; ext x; simp
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_one' := by ext v x; simp
  map_mul' := by intro g h; ext v x; simp [mul_smul]

/-- A split equivariant inclusion into a finite sum of regular lattices. -/
def SplitRegular (G M : Type) [Group G] [AddCommGroup M] [Module ℤ M]
    (ρ : G →* (M ≃ₗ[ℤ] M)) : Prop :=
  ∃ (m : ℕ) (i : M →ₗ[ℤ] (Fin m → G → ℤ)) (r : (Fin m → G → ℤ) →ₗ[ℤ] M),
    (∀ v, r (i v) = v) ∧ (∀ g v j, i (ρ g v) j = permRep G G g (i v j)) ∧
    (∀ g v, r (fun j => permRep G G g (v j)) = ρ g (r v))

theorem main : ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (ρ : Sn n →* (M ≃ₗ[ℤ] M)), SplitRegular (Sn n) M ρ →
    ∃ (E F : Type) (_ : Fintype E) (_ : Fintype F) (_ : MulAction (Sn n) E) (_ : MulAction (Sn n) F),
      (∀ e : E, MulAction.stabilizer (Sn n) e ≠ alternatingGroup (Fin n)) ∧
      (∀ f : F, MulAction.stabilizer (Sn n) f ≠ alternatingGroup (Fin n)) ∧
      ∃ L : (M × (E → ℤ)) ≃ₗ[ℤ] (F → ℤ), ∀ g v w,
        L (ρ g v, permRep (Sn n) E g w) = permRep (Sn n) F g (L (v,w)) := by sorry

end OMA.S_mo_323014
