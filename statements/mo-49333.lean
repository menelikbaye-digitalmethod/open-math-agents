import Mathlib

/-!
# A Triangular (Non trivial) quasi-Hopf algebra

Source: https://mathoverflow.net/questions/49333
Credit: @pankajarm

What is stated:
We define the full Drinfeld axioms for a triangular quasi-Hopf algebra over a field k
(associative unital algebra H, algebra homomorphisms Delta : H -> H tensor H and
epsilon : H -> k, invertible associator Phi in H^(tensor 3), algebra anti-homomorphism
S : H -> H^op with elements alpha, beta in H, and invertible R-matrix R in H^(tensor 2)
satisfying quasi-coassociativity, counit axioms, associator normalization, the pentagon
identity, the four antipode axioms, quasi-cocommutativity, both hexagon identities, and
triangularity R_21 * R = 1). We then prove that there exists a 3-dimensional triangular
quasi-Hopf algebra over Q whose associator is non-trivial (Phi != 1) and whose triangular
structure is trivial (R = 1).

Reading choices:
- We formalize the textbook Drinfeld definition of a triangular quasi-Hopf algebra using
  Mathlib's Algebra.TensorProduct over a field k, with the standard index-placement
  convention for Phi_312, Phi_132, Phi_231, Phi_213 and R_12, R_13, R_23, R_21.
- The asker explicitly notes that non-trivial means the quasi-Hopf structure (associator)
  is non-trivial while a trivial triangular structure R = 1 is acceptable and even
  preferred; we state both Phi != 1 and R = 1, together with finrank Q H = 3.

Asks left out:
- None; the question asks for a concrete, simple example of a non-trivial triangular
  quasi-Hopf algebra.

How it is settled:
Following the posted answer (Drinfeld twist of a group algebra), we take the 3-dimensional
commutative cocommutative Hopf algebra H = (ZMod 3 -> Q) (the dual group algebra of Z/3Z)
and apply the symmetric normalized Drinfeld twist F given by f(1, 1) = 2 and f(a, b) = 1
otherwise. This leaves Delta, epsilon, S, alpha = 1, beta = 1, and R = 1 unchanged while
producing the non-trivial associator Phi(a, b, c) = f(b, c) * f(a, b + c) / (f(a + b, c) * f(a, b)),
which satisfies Phi(1, 1, 2) = 1/2 != 1.
-/

namespace OMA.S_mo_49333

open TensorProduct

/-- Embed `H ⊗[k] H` into `(H ⊗[k] H) ⊗[k] H` in slots (1, 2): `a ⊗ b ↦ (a ⊗ b) ⊗ 1`. -/
noncomputable def embed12 (k H : Type*) [Field k] [Ring H] [Algebra k H] :
    H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H :=
  Algebra.TensorProduct.includeLeft

/-- Embed `H ⊗[k] H` into `(H ⊗[k] H) ⊗[k] H` in slots (2, 3): `a ⊗ b ↦ (1 ⊗ a) ⊗ b`. -/
noncomputable def embed23 (k H : Type*) [Field k] [Ring H] [Algebra k H] :
    H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H :=
  (Algebra.TensorProduct.assoc k k k H H H).symm.toAlgHom.comp Algebra.TensorProduct.includeRight

/-- Embed `H ⊗[k] H` into `(H ⊗[k] H) ⊗[k] H` in slots (1, 3): `a ⊗ b ↦ (a ⊗ 1) ⊗ b`. -/
noncomputable def embed13 (k H : Type*) [Field k] [Ring H] [Algebra k H] :
    H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeLeft (AlgHom.id k H)

/-- Swap slots (1, 2) in `(H ⊗[k] H) ⊗[k] H`: `(a ⊗ b) ⊗ c ↦ (b ⊗ a) ⊗ c` (gives `Φ₂₁₃`). -/
noncomputable def perm213 (k H : Type*) [Field k] [Ring H] [Algebra k H] :
    (H ⊗[k] H) ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H :=
  Algebra.TensorProduct.map (Algebra.TensorProduct.comm k H H).toAlgHom (AlgHom.id k H)

/-- Swap slots (2, 3) in `(H ⊗[k] H) ⊗[k] H`: `(a ⊗ b) ⊗ c ↦ (a ⊗ c) ⊗ b` (gives `Φ₁₃₂`). -/
noncomputable def perm132 (k H : Type*) [Field k] [Ring H] [Algebra k H] :
    (H ⊗[k] H) ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H :=
  ((Algebra.TensorProduct.assoc k k k H H H).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k H) (Algebra.TensorProduct.comm k H H).toAlgHom)).comp
    (Algebra.TensorProduct.assoc k k k H H H).toAlgHom

/-- Place components (1, 2, 3) in slots (3, 1, 2): `(a ⊗ b) ⊗ c ↦ (b ⊗ c) ⊗ a` (gives `Φ₃₁₂`). -/
noncomputable def perm312 (k H : Type*) [Field k] [Ring H] [Algebra k H] :
    (H ⊗[k] H) ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H :=
  (Algebra.TensorProduct.comm k H (H ⊗[k] H)).toAlgHom.comp
    (Algebra.TensorProduct.assoc k k k H H H).toAlgHom

/-- Place components (1, 2, 3) in slots (2, 3, 1): `(a ⊗ b) ⊗ c ↦ (c ⊗ a) ⊗ b` (gives `Φ₂₃₁`). -/
noncomputable def perm231 (k H : Type*) [Field k] [Ring H] [Algebra k H] :
    (H ⊗[k] H) ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H :=
  (Algebra.TensorProduct.assoc k k k H H H).symm.toAlgHom.comp
    (Algebra.TensorProduct.comm k (H ⊗[k] H) H).toAlgHom

/-- `id ⊗ ε ⊗ id : (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] H`. -/
noncomputable def idEpsId (k H : Type*) [Field k] [Ring H] [Algebra k H]
    (ε : H →ₐ[k] k) : (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] H :=
  Algebra.TensorProduct.map
    ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) ε))
    (AlgHom.id k H)

/-- `1 ⊗ Φ` in `((H ⊗[k] H) ⊗[k] H) ⊗[k] H`. -/
noncomputable def oneTensor3 (k H : Type*) [Field k] [Ring H] [Algebra k H] :
    (H ⊗[k] H) ⊗[k] H →ₐ[k] ((H ⊗[k] H) ⊗[k] H) ⊗[k] H :=
  (Algebra.TensorProduct.map (Algebra.TensorProduct.assoc k k k H H H).symm.toAlgHom
    (AlgHom.id k H)).comp
    ((Algebra.TensorProduct.assoc k k k H (H ⊗[k] H) H).symm.toAlgHom.comp
      Algebra.TensorProduct.includeRight)

/-- `Φ ⊗ 1` in `((H ⊗[k] H) ⊗[k] H) ⊗[k] H`. -/
noncomputable def tensorOne3 (k H : Type*) [Field k] [Ring H] [Algebra k H] :
    (H ⊗[k] H) ⊗[k] H →ₐ[k] ((H ⊗[k] H) ⊗[k] H) ⊗[k] H :=
  Algebra.TensorProduct.includeLeft

/-- `id ⊗ Δ ⊗ id` on `(H ⊗[k] H) ⊗[k] H →ₐ[k] ((H ⊗[k] H) ⊗[k] H) ⊗[k] H`. -/
noncomputable def idDeltaId (k H : Type*) [Field k] [Ring H] [Algebra k H]
    (Δ : H →ₐ[k] H ⊗[k] H) :
    (H ⊗[k] H) ⊗[k] H →ₐ[k] ((H ⊗[k] H) ⊗[k] H) ⊗[k] H :=
  Algebra.TensorProduct.map
    ((Algebra.TensorProduct.assoc k k k H H H).symm.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) Δ))
    (AlgHom.id k H)

/-- `id ⊗ id ⊗ Δ` on `(H ⊗[k] H) ⊗[k] H →ₐ[k] ((H ⊗[k] H) ⊗[k] H) ⊗[k] H`. -/
noncomputable def idIdDelta (k H : Type*) [Field k] [Ring H] [Algebra k H]
    (Δ : H →ₐ[k] H ⊗[k] H) :
    (H ⊗[k] H) ⊗[k] H →ₐ[k] ((H ⊗[k] H) ⊗[k] H) ⊗[k] H :=
  (Algebra.TensorProduct.assoc k k k (H ⊗[k] H) H H).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) Δ)

/-- `Δ ⊗ id ⊗ id` on `(H ⊗[k] H) ⊗[k] H →ₐ[k] ((H ⊗[k] H) ⊗[k] H) ⊗[k] H`. -/
noncomputable def deltaIdId (k H : Type*) [Field k] [Ring H] [Algebra k H]
    (Δ : H →ₐ[k] H ⊗[k] H) :
    (H ⊗[k] H) ⊗[k] H →ₐ[k] ((H ⊗[k] H) ⊗[k] H) ⊗[k] H :=
  Algebra.TensorProduct.map
    (Algebra.TensorProduct.map Δ (AlgHom.id k H))
    (AlgHom.id k H)

/-- Linear map `a ⊗ b ↦ S(a) * α * b` on `H ⊗[k] H →ₗ[k] H`. -/
noncomputable def antipodeLeftMap (k H : Type*) [Field k] [Ring H] [Algebra k H]
    (S : H →ₐ[k] Hᵐᵒᵖ) (α : H) : H ⊗[k] H →ₗ[k] H :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => MulOpposite.unop (S a) * α * b
          map_add' := fun b₁ b₂ => by rw [mul_add]
          map_smul' := fun r b => by simp [Algebra.mul_smul_comm] }
      map_add' := fun a₁ a₂ => by ext b; simp [add_mul]
      map_smul' := fun r a => by ext b; simp [Algebra.smul_mul_assoc] }

/-- Linear map `a ⊗ b ↦ a * β * S(b)` on `H ⊗[k] H →ₗ[k] H`. -/
noncomputable def antipodeRightMap (k H : Type*) [Field k] [Ring H] [Algebra k H]
    (S : H →ₐ[k] Hᵐᵒᵖ) (β : H) : H ⊗[k] H →ₗ[k] H :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => a * β * MulOpposite.unop (S b)
          map_add' := fun b₁ b₂ => by simp [mul_add]
          map_smul' := fun r b => by simp [Algebra.mul_smul_comm] }
      map_add' := fun a₁ a₂ => by ext b; simp [add_mul]
      map_smul' := fun r a => by ext b; simp [Algebra.smul_mul_assoc] }

/-- Linear map `(a ⊗ b) ⊗ c ↦ a * β * S(b) * α * c` on `(H ⊗[k] H) ⊗[k] H →ₗ[k] H`. -/
noncomputable def antipodePhiMap (k H : Type*) [Field k] [Ring H] [Algebra k H]
    (S : H →ₐ[k] Hᵐᵒᵖ) (α β : H) : (H ⊗[k] H) ⊗[k] H →ₗ[k] H :=
  TensorProduct.lift
    { toFun := fun ab =>
        { toFun := fun c => antipodeRightMap k H S β ab * α * c
          map_add' := fun c₁ c₂ => by rw [mul_add]
          map_smul' := fun r c => by simp [Algebra.mul_smul_comm] }
      map_add' := fun ab₁ ab₂ => by ext c; simp [add_mul]
      map_smul' := fun r ab => by ext c; simp [Algebra.smul_mul_assoc] }

/-- Linear map `(a ⊗ b) ⊗ c ↦ S(a) * α * b * β * S(c)` on `(H ⊗[k] H) ⊗[k] H →ₗ[k] H`. -/
noncomputable def antipodePhiInvMap (k H : Type*) [Field k] [Ring H] [Algebra k H]
    (S : H →ₐ[k] Hᵐᵒᵖ) (α β : H) : (H ⊗[k] H) ⊗[k] H →ₗ[k] H :=
  TensorProduct.lift
    { toFun := fun ab =>
        { toFun := fun c => antipodeLeftMap k H S α ab * β * MulOpposite.unop (S c)
          map_add' := fun c₁ c₂ => by simp [mul_add]
          map_smul' := fun r c => by simp [Algebra.mul_smul_comm] }
      map_add' := fun ab₁ ab₂ => by ext c; simp [add_mul]
      map_smul' := fun r ab => by ext c; simp [Algebra.smul_mul_assoc] }

/-- A triangular quasi-Hopf algebra over a field `k` in the sense of Drinfeld. -/
structure TriangularQuasiHopfAlgebra (k H : Type*) [Field k] [Ring H] [Algebra k H] where
  Δ : H →ₐ[k] H ⊗[k] H
  ε : H →ₐ[k] k
  Φ : ((H ⊗[k] H) ⊗[k] H)ˣ
  S : H →ₐ[k] Hᵐᵒᵖ
  α : H
  β : H
  R : (H ⊗[k] H)ˣ
  counit_left :
    ∀ h, (Algebra.TensorProduct.lid k H) (Algebra.TensorProduct.map ε (AlgHom.id k H) (Δ h)) = h
  counit_right :
    ∀ h, (Algebra.TensorProduct.rid k k H) (Algebra.TensorProduct.map (AlgHom.id k H) ε (Δ h)) = h
  quasi_coassoc :
    ∀ h,
      (Algebra.TensorProduct.assoc k k k H H H).symm
        (Algebra.TensorProduct.map (AlgHom.id k H) Δ (Δ h)) * Φ.val =
      Φ.val * Algebra.TensorProduct.map Δ (AlgHom.id k H) (Δ h)
  phi_counit : idEpsId k H ε Φ.val = 1
  pentagon :
    oneTensor3 k H Φ.val * idDeltaId k H Δ Φ.val * tensorOne3 k H Φ.val =
      idIdDelta k H Δ Φ.val * deltaIdId k H Δ Φ.val
  antipode_left : ∀ h, antipodeLeftMap k H S α (Δ h) = ε h • α
  antipode_right : ∀ h, antipodeRightMap k H S β (Δ h) = ε h • β
  antipode_phi : antipodePhiMap k H S α β Φ.val = 1
  antipode_phi_inv : antipodePhiInvMap k H S α β Φ.inv = 1
  quasi_cocomm : ∀ h, Algebra.TensorProduct.comm k H H (Δ h) * R.val = R.val * Δ h
  hexagon_left :
    Algebra.TensorProduct.map Δ (AlgHom.id k H) R.val =
      perm312 k H Φ.val * embed13 k H R.val * perm132 k H Φ.inv * embed23 k H R.val * Φ.val
  hexagon_right :
    (Algebra.TensorProduct.assoc k k k H H H).symm
      (Algebra.TensorProduct.map (AlgHom.id k H) Δ R.val) =
      perm231 k H Φ.inv * embed13 k H R.val * perm213 k H Φ.val * embed12 k H R.val * Φ.inv
  triangular : Algebra.TensorProduct.comm k H H R.val * R.val = 1

theorem main :
    ∃ (H : Type) (_ : Ring H) (_ : Algebra ℚ H) (Q : TriangularQuasiHopfAlgebra ℚ H),
      Module.finrank ℚ H = 3 ∧
      Q.Φ.val ≠ 1 ∧
      Q.R.val = 1 := by
  sorry

end OMA.S_mo_49333
