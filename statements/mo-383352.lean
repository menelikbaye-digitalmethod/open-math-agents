import Mathlib

namespace OMA.S_mo_383352

def MapsIntToInt {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) : Prop :=
  ∀ v : Fin m → ℤ, ∃ w : Fin m → ℤ, M.mulVec (fun i => (v i : ℚ)) = (fun i => (w i : ℚ))

def IsMinScale {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (t : ℚ) : Prop :=
  t ≠ 0 ∧ MapsIntToInt (t • M) ∧ ∀ s : ℚ, s ≠ 0 → MapsIntToInt (s • M) → |t| ≤ |s|

def IsAlgebraicSubgroup {m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℚ)) : Prop :=
  ∃ S : Set (MvPolynomial ((Fin m × Fin m) ⊕ (Fin m × Fin m)) ℚ),
    ∀ g : Matrix.GeneralLinearGroup (Fin m) ℚ,
      g ∈ G ↔ ∀ p ∈ S,
        MvPolynomial.eval
          (Sum.elim (fun ij => g.val ij.1 ij.2) (fun ij => (g⁻¹).val ij.1 ij.2)) p = 0

def TargetSet {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) ℚ)) : Set ℤ :=
  {k : ℤ | ∃ g ∈ G, ∃ t : ℚ,
    IsMinScale ((g⁻¹).val * A * g.val) t ∧
    ∃ v : Fin (n + 1) → ℤ,
      (t • ((g⁻¹).val * A * g.val)).mulVec (fun i => (v i : ℚ)) = Pi.single 0 (k : ℚ)}

def IsAddSubgroupSet (S : Set ℤ) : Prop :=
  (0 : ℤ) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ (∀ a ∈ S, -a ∈ S)

theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
       (G : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) ℚ)),
       IsNilpotent A → A ≠ 0 → A.mulVec (Pi.single 0 1) = 0 →
       IsAlgebraicSubgroup G →
       (∀ g ∈ G, g.val.mulVec (Pi.single 0 1) = Pi.single 0 1) →
       Nonempty (G ≃* Multiplicative ℚ) →
       IsAddSubgroupSet (TargetSet A G)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
       (G : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) ℚ)),
       IsNilpotent A → A ≠ 0 → A.mulVec (Pi.single 0 1) = 0 →
       IsAlgebraicSubgroup G →
       (∀ g ∈ G, g.val.mulVec (Pi.single 0 1) = Pi.single 0 1) →
       Nonempty (G ≃* ℚˣ) →
       IsAddSubgroupSet (TargetSet A G)) := by
  sorry

end OMA.S_mo_383352
