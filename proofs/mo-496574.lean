import OMAStatements.S_mo_496574

/-!
# Counterexample to isomorphism of S- and S⁻¹-induced left comodules

We prove `OMA.S_mo_496574.main` by constructing the Hopf algebra
`H = ℚ[g, g⁻¹]⟨x, y⟩ / (g x = 2 x g, g y = 3 y g)` on the explicit basis `ℤ × List Bool`:
1. `mul` twists `(k₁, w₁) * (k₂, w₂)` by `chi w₁ k₂ = 2^(-k₂ * #false(w₁)) * 3^(-k₂ * #true(w₁))`.
2. `comul` sends `g^k ↦ g^k ⊗ g^k`, `x ↦ x ⊗ 1 + g ⊗ x`, `y ↦ y ⊗ 1 + g ⊗ y`;
   `counit` sends `g^k ↦ 1` and words of positive length to `0`.
3. `antipode S` sends `g^k ↦ g^{-k}`, `x ↦ -g⁻¹ x`, `y ↦ -g⁻¹ y`, and its inverse `S_inv` sends
   `g^k ↦ g^{-k}`, `x ↦ -x g⁻¹ = -2 g⁻¹ x`, `y ↦ -y g⁻¹ = -3 g⁻¹ y`.
4. On `V = Fin 2 → ℚ`, the right comodule `Δ_R(e₀) = e₀ ⊗ g`, `Δ_R(e₁) = e₀ ⊗ (x + y) + e₁ ⊗ 1`
   induces left comodules `L₁` (via `S`, coefficients `-1, -1`) and `L₂` (via `S_inv`,
   coefficients `-2, -3`). Any left comodule isomorphism `f : L₁ ≃ L₂` satisfies `f e₀ 1 = 0`,
   `f e₀ 0 = 2 * f e₁ 1`, and `f e₀ 0 = 3 * f e₁ 1`, forcing `f e₀ = 0`, contradiction.
-/

namespace OMA.Mo496574

open scoped TensorProduct
open OMA.S_mo_496574

/-! ### Section 1: The twisted algebra `H = ℚ[g, g⁻¹]⟨x, y⟩ / (gx = 2xg, gy = 3yg)` -/

private abbrev BasisIdx : Type := ℤ × List Bool
private abbrev H0 : Type := BasisIdx →₀ ℚ

private def qBit (b : Bool) : ℚ := if b then 3 else 2

private lemma qBit_ne_zero (b : Bool) : qBit b ≠ 0 := by
  cases b <;> norm_num [qBit]

private def chi : List Bool → ℤ → ℚ
  | [], _ => 1
  | b :: w, k => (qBit b) ^ (-k) * chi w k

private lemma chi_nil (k : ℤ) : chi [] k = 1 := rfl

private lemma chi_zero : ∀ w : List Bool, chi w 0 = 1
  | [] => rfl
  | b :: w => by simp [chi, chi_zero w]

private lemma chi_append : ∀ (w₁ w₂ : List Bool) (k : ℤ),
    chi (w₁ ++ w₂) k = chi w₁ k * chi w₂ k
  | [], _, _ => by simp [chi]
  | b :: w₁, w₂, k => by simp [chi, chi_append w₁ w₂ k, mul_assoc]

private lemma chi_add : ∀ (w : List Bool) (k₁ k₂ : ℤ),
    chi w (k₁ + k₂) = chi w k₁ * chi w k₂
  | [], _, _ => by simp [chi]
  | b :: w, k₁, k₂ => by
    simp only [chi, neg_add, zpow_add₀ (qBit_ne_zero b), chi_add w k₁ k₂]
    ring

private noncomputable def mulBasis0 (p₁ p₂ : BasisIdx) : H0 :=
  Finsupp.single (p₁.1 + p₂.1, p₁.2 ++ p₂.2) (chi p₁.2 p₂.1)

private noncomputable def mulLin0 : H0 →ₗ[ℚ] H0 →ₗ[ℚ] H0 :=
  Finsupp.linearCombination ℚ (fun p₁ =>
    Finsupp.linearCombination ℚ (fun p₂ => mulBasis0 p₁ p₂))

private lemma mulLin0_single (p₁ p₂ : BasisIdx) (c₁ c₂ : ℚ) :
    mulLin0 (Finsupp.single p₁ c₁) (Finsupp.single p₂ c₂) =
      (c₁ * c₂) • mulBasis0 p₁ p₂ := by
  simp [mulLin0, mul_smul]

private lemma mulLin0_one_left (a : H0) :
    mulLin0 (Finsupp.single ((0 : ℤ), ([] : List Bool)) 1) a = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p c => simp [mulLin0_single, mulBasis0, chi_nil, Finsupp.smul_single]

private lemma mulLin0_one_right (a : H0) :
    mulLin0 a (Finsupp.single ((0 : ℤ), ([] : List Bool)) 1) = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p c => simp [mulLin0_single, mulBasis0, chi_zero, Finsupp.smul_single]

private lemma mulLin0_assoc (a b c : H0) :
    mulLin0 (mulLin0 a b) c = mulLin0 a (mulLin0 b c) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p₁ c₁ =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single p₂ c₂ =>
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | single p₃ c₃ =>
        have hL : mulLin0 (Finsupp.single p₁ c₁) (Finsupp.single p₂ c₂) =
            Finsupp.single (p₁.1 + p₂.1, p₁.2 ++ p₂.2) (c₁ * c₂ * chi p₁.2 p₂.1) := by
          simp [mulLin0_single, mulBasis0, Finsupp.smul_single]
        have hR : mulLin0 (Finsupp.single p₂ c₂) (Finsupp.single p₃ c₃) =
            Finsupp.single (p₂.1 + p₃.1, p₂.2 ++ p₃.2) (c₂ * c₃ * chi p₂.2 p₃.1) := by
          simp [mulLin0_single, mulBasis0, Finsupp.smul_single]
        rw [hL, hR, mulLin0_single, mulLin0_single]
        simp only [mulBasis0, Finsupp.smul_single]
        rw [add_assoc, List.append_assoc, chi_append, chi_add]
        congr 1
        ring

/-- Wrapper around `BasisIdx →₀ ℚ` carrying the twisted Hopf algebra structure of
`ℚ[g, g⁻¹]⟨x, y⟩ / (gx = 2xg, gy = 3yg)`, avoiding any collision with `Finsupp`'s pointwise
multiplication and coalgebra instances. -/
private structure H : Type where
  toFinsupp : H0

private lemma H.ext {a b : H} (h : a.toFinsupp = b.toFinsupp) : a = b := by
  cases a; cases b; cases h; rfl

private noncomputable instance instRingH : Ring H where
  add a b := ⟨a.toFinsupp + b.toFinsupp⟩
  zero := ⟨0⟩
  neg a := ⟨-a.toFinsupp⟩
  sub a b := ⟨a.toFinsupp - b.toFinsupp⟩
  nsmul n a := ⟨n • a.toFinsupp⟩
  zsmul n a := ⟨n • a.toFinsupp⟩
  mul a b := ⟨mulLin0 a.toFinsupp b.toFinsupp⟩
  one := ⟨Finsupp.single (0, []) 1⟩
  add_assoc a b c := by apply H.ext; exact add_assoc _ _ _
  zero_add a := by apply H.ext; exact zero_add _
  add_zero a := by apply H.ext; exact add_zero _
  add_comm a b := by apply H.ext; exact add_comm _ _
  neg_add_cancel a := by apply H.ext; exact neg_add_cancel _
  sub_eq_add_neg a b := by apply H.ext; exact sub_eq_add_neg _ _
  nsmul_zero a := by apply H.ext; exact zero_smul ℕ _
  nsmul_succ n a := by apply H.ext; exact succ_nsmul _ _
  zsmul_zero' a := by apply H.ext; exact zero_smul ℤ _
  zsmul_succ' n a := by apply H.ext; exact SubNegMonoid.zsmul_succ' n a.toFinsupp
  zsmul_neg' n a := by apply H.ext; exact SubNegMonoid.zsmul_neg' n a.toFinsupp
  left_distrib a b c := by apply H.ext; exact map_add (mulLin0 a.toFinsupp) _ _
  right_distrib a b c := by
    apply H.ext
    change mulLin0 (a.toFinsupp + b.toFinsupp) c.toFinsupp =
      mulLin0 a.toFinsupp c.toFinsupp + mulLin0 b.toFinsupp c.toFinsupp
    rw [map_add, LinearMap.add_apply]
  zero_mul a := by apply H.ext; change mulLin0 0 a.toFinsupp = 0; simp
  mul_zero a := by apply H.ext; exact map_zero (mulLin0 a.toFinsupp)
  mul_assoc a b c := by apply H.ext; exact mulLin0_assoc _ _ _
  one_mul a := by apply H.ext; exact mulLin0_one_left _
  mul_one a := by apply H.ext; exact mulLin0_one_right _

private noncomputable instance instAlgebraH : Algebra ℚ H where
  smul q a := ⟨q • a.toFinsupp⟩
  algebraMap :=
    { toFun := fun q => ⟨Finsupp.single (0, []) q⟩
      map_one' := rfl
      map_mul' := fun q₁ q₂ => by
        apply H.ext
        change Finsupp.single ((0 : ℤ), ([] : List Bool)) (q₁ * q₂) =
          mulLin0 (Finsupp.single (0, []) q₁) (Finsupp.single (0, []) q₂)
        simp [mulLin0_single, mulBasis0, chi_nil, Finsupp.smul_single]
      map_zero' := by
        apply H.ext
        change Finsupp.single ((0 : ℤ), ([] : List Bool)) (0 : ℚ) = 0
        simp
      map_add' := fun q₁ q₂ => by
        apply H.ext
        change Finsupp.single ((0 : ℤ), ([] : List Bool)) (q₁ + q₂) =
          Finsupp.single (0, []) q₁ + Finsupp.single (0, []) q₂
        exact Finsupp.single_add _ _ _ }
  commutes' := fun q a => by
    apply H.ext
    change mulLin0 (Finsupp.single (0, []) q) a.toFinsupp =
      mulLin0 a.toFinsupp (Finsupp.single (0, []) q)
    have hq : Finsupp.single ((0 : ℤ), ([] : List Bool)) q =
        q • Finsupp.single ((0 : ℤ), ([] : List Bool)) 1 := by
      simp [Finsupp.smul_single]
    rw [hq, map_smul, LinearMap.smul_apply, map_smul, mulLin0_one_left, mulLin0_one_right]
  smul_def' := fun q a => by
    apply H.ext
    change q • a.toFinsupp = mulLin0 (Finsupp.single (0, []) q) a.toFinsupp
    have hq : Finsupp.single ((0 : ℤ), ([] : List Bool)) q =
        q • Finsupp.single ((0 : ℤ), ([] : List Bool)) 1 := by
      simp [Finsupp.smul_single]
    rw [hq, map_smul, LinearMap.smul_apply, mulLin0_one_left]

private noncomputable def bElem (k : ℤ) (w : List Bool) : H :=
  ⟨Finsupp.single (k, w) 1⟩

private noncomputable def toFinsuppLin : H →ₗ[ℚ] H0 where
  toFun := H.toFinsupp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def liftH {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (v : BasisIdx → M) : H →ₗ[ℚ] M :=
  (Finsupp.linearCombination ℚ v).comp toFinsuppLin

private lemma liftH_bElem {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (v : BasisIdx → M) (k : ℤ) (w : List Bool) :
    liftH v (bElem k w) = v (k, w) := by
  change Finsupp.linearCombination ℚ v (Finsupp.single (k, w) 1) = v (k, w)
  simp

private lemma H.induction {P : H → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : ℚ) x, P x → P (c • x))
    (hbasis : ∀ (k : ℤ) (w : List Bool), P (bElem k w)) :
    ∀ a : H, P a := by
  rintro ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero => exact h0
  | add x y hx hy => exact hadd ⟨x⟩ ⟨y⟩ hx hy
  | single p c =>
    have heq : (⟨Finsupp.single p c⟩ : H) = c • bElem p.1 p.2 := by
      apply H.ext
      change Finsupp.single p c = c • Finsupp.single (p.1, p.2) 1
      simp [Finsupp.smul_single]
    rw [heq]
    exact hsmul c _ (hbasis p.1 p.2)

private def coeffH (u : BasisIdx) (h : H) : ℚ := h.toFinsupp u

private lemma coeffH_add (u : BasisIdx) (h₁ h₂ : H) :
    coeffH u (h₁ + h₂) = coeffH u h₁ + coeffH u h₂ :=
  Finsupp.add_apply h₁.toFinsupp h₂.toFinsupp u

private lemma coeffH_smul (u : BasisIdx) (q : ℚ) (h : H) :
    coeffH u (q • h) = q * coeffH u h :=
  Finsupp.smul_apply q h.toFinsupp u

private lemma coeffH_bElem (u : BasisIdx) (k : ℤ) (w : List Bool) :
    coeffH u (bElem k w) = if (k, w) = u then 1 else 0 :=
  Finsupp.single_apply

private lemma coeffH_one (u : BasisIdx) :
    coeffH u 1 = if ((0 : ℤ), ([] : List Bool)) = u then 1 else 0 :=
  coeffH_bElem u 0 []

private noncomputable def gPow (k : ℤ) : H := bElem k []
private noncomputable def gElem : H := gPow 1
private noncomputable def gInvElem : H := gPow (-1)
private noncomputable def xBit (b : Bool) : H := bElem 0 [b]
private noncomputable def xElem : H := xBit false
private noncomputable def yElem : H := xBit true

private lemma bElem_mul (k₁ k₂ : ℤ) (w₁ w₂ : List Bool) :
    bElem k₁ w₁ * bElem k₂ w₂ = chi w₁ k₂ • bElem (k₁ + k₂) (w₁ ++ w₂) := by
  apply H.ext
  change mulLin0 (Finsupp.single (k₁, w₁) 1) (Finsupp.single (k₂, w₂) 1) =
    chi w₁ k₂ • Finsupp.single (k₁ + k₂, w₁ ++ w₂) 1
  simp [mulLin0_single, mulBasis0, Finsupp.smul_single]

private lemma gPow_zero : gPow 0 = 1 := rfl

private lemma gPow_mul (k₁ k₂ : ℤ) : gPow k₁ * gPow k₂ = gPow (k₁ + k₂) := by
  simp [gPow, bElem_mul, chi_nil]

private lemma gPow_mul_bElem (k₁ k₂ : ℤ) (w : List Bool) :
    gPow k₁ * bElem k₂ w = bElem (k₁ + k₂) w := by
  simp [gPow, bElem_mul, chi_nil]

private lemma xBit_mul_bElem (b : Bool) (w : List Bool) :
    xBit b * bElem 0 w = bElem 0 (b :: w) := by
  simp [xBit, bElem_mul, chi_zero]

private lemma xBit_mul_gPow (b : Bool) (k : ℤ) :
    xBit b * gPow k = (qBit b) ^ (-k) • (gPow k * xBit b) := by
  simp [xBit, gPow, bElem_mul, chi]

private lemma gElem_mul_gInvElem : gElem * gInvElem = 1 := by
  rw [gElem, gInvElem, gPow_mul]; simp [gPow_zero]

private lemma gInvElem_mul_gElem : gInvElem * gElem = 1 := by
  rw [gElem, gInvElem, gPow_mul]; simp [gPow_zero]

private lemma forall_of_subalgebra (P : H → Prop)
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (q : ℚ) a, P a → P (q • a))
    (h1 : P 1) (hmul : ∀ a b, P a → P b → P (a * b))
    (hg : P gElem) (hgi : P gInvElem) (hx : P xElem) (hy : P yElem) :
    ∀ a : H, P a := by
  have hgPow : ∀ k : ℤ, P (gPow k) := by
    intro k
    induction k using Int.induction_on with
    | zero => exact h1
    | succ n ih =>
      have : gPow (↑n + 1) = gPow ↑n * gElem := (gPow_mul ↑n 1).symm
      rw [this]; exact hmul _ _ ih hg
    | pred n ih =>
      have : gPow (-↑n - 1) = gPow (-↑n) * gInvElem := by
        rw [gInvElem, gPow_mul]; rfl
      rw [this]; exact hmul _ _ ih hgi
  have hb0 : ∀ w : List Bool, P (bElem 0 w) := by
    intro w
    induction w with
    | nil => exact h1
    | cons b w ih =>
      rw [← xBit_mul_bElem b w]
      refine hmul _ _ ?_ ih
      cases b
      · exact hx
      · exact hy
  exact H.induction h0 hadd hsmul (fun k w => by
    have : bElem k w = gPow k * bElem 0 w := by rw [gPow_mul_bElem, add_zero]
    rw [this]
    exact hmul _ _ (hgPow k) (hb0 w))

private lemma algHom_ext_gens {A : Type*} [Semiring A] [Algebra ℚ A]
    {f₁ f₂ : H →ₐ[ℚ] A}
    (hg : f₁ gElem = f₂ gElem) (hgi : f₁ gInvElem = f₂ gInvElem)
    (hx : f₁ xElem = f₂ xElem) (hy : f₁ yElem = f₂ yElem) :
    f₁ = f₂ := by
  apply AlgHom.ext
  exact forall_of_subalgebra (fun a => f₁ a = f₂ a)
    (by simp) (fun _ _ ha hb => by simp [ha, hb])
    (fun q _ ha => by simp [ha]) (by simp)
    (fun _ _ ha hb => by simp [ha, hb]) hg hgi hx hy

/-! ### Section 2: Bialgebra structure on `H` -/

private noncomputable def comulWord : List Bool → H ⊗[ℚ] H
  | [] => 1
  | b :: w => (xBit b ⊗ₜ[ℚ] (1 : H) + gElem ⊗ₜ[ℚ] xBit b) * comulWord w

private lemma comulWord_append : ∀ w₁ w₂ : List Bool,
    comulWord (w₁ ++ w₂) = comulWord w₁ * comulWord w₂
  | [], w₂ => by simp [comulWord]
  | b :: w₁, w₂ => by simp [comulWord, comulWord_append w₁ w₂, mul_assoc]

private lemma comulWord_mul_gPow (w : List Bool) (k : ℤ) :
    comulWord w * (gPow k ⊗ₜ[ℚ] gPow k) =
      chi w k • ((gPow k ⊗ₜ[ℚ] gPow k) * comulWord w) := by
  induction w with
  | nil => simp [comulWord, chi_nil]
  | cons b w ih =>
    have hstep : (xBit b ⊗ₜ[ℚ] (1 : H) + gElem ⊗ₜ[ℚ] xBit b) * (gPow k ⊗ₜ[ℚ] gPow k) =
        (qBit b) ^ (-k) • ((gPow k ⊗ₜ[ℚ] gPow k) *
          (xBit b ⊗ₜ[ℚ] (1 : H) + gElem ⊗ₜ[ℚ] xBit b)) := by
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        xBit_mul_gPow, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
      have hgcomm : gElem * gPow k = gPow k * gElem := by
        rw [gElem, gPow_mul, gPow_mul, add_comm]
      rw [hgcomm]
    calc comulWord (b :: w) * (gPow k ⊗ₜ[ℚ] gPow k)
        = (xBit b ⊗ₜ[ℚ] (1 : H) + gElem ⊗ₜ[ℚ] xBit b) *
            (comulWord w * (gPow k ⊗ₜ[ℚ] gPow k)) := by simp [comulWord, mul_assoc]
      _ = chi w k • (((xBit b ⊗ₜ[ℚ] (1 : H) + gElem ⊗ₜ[ℚ] xBit b) *
            (gPow k ⊗ₜ[ℚ] gPow k)) * comulWord w) := by
          rw [ih, mul_smul_comm, mul_assoc]
      _ = chi (b :: w) k • ((gPow k ⊗ₜ[ℚ] gPow k) * comulWord (b :: w)) := by
          rw [hstep, smul_mul_assoc, smul_smul, mul_comm (chi w k)]
          simp only [comulWord, chi, mul_assoc]

private noncomputable def comulLin : H →ₗ[ℚ] H ⊗[ℚ] H :=
  liftH (fun p => (gPow p.1 ⊗ₜ[ℚ] gPow p.1) * comulWord p.2)

private lemma comulLin_bElem (k : ℤ) (w : List Bool) :
    comulLin (bElem k w) = (gPow k ⊗ₜ[ℚ] gPow k) * comulWord w :=
  liftH_bElem _ k w

private lemma comulLin_one : comulLin 1 = 1 := by
  change comulLin (bElem 0 []) = 1
  rw [comulLin_bElem, gPow_zero, comulWord, mul_one]
  rfl

private lemma comulLin_mul (a b : H) : comulLin (a * b) = comulLin a * comulLin b := by
  induction a using H.induction with
  | h0 => simp
  | hadd x y hx hy => simp [add_mul, hx, hy]
  | hsmul q x hx => simp [hx]
  | hbasis k₁ w₁ =>
    induction b using H.induction with
    | h0 => simp
    | hadd x y hx hy => simp [mul_add, hx, hy]
    | hsmul q x hx => simp [hx]
    | hbasis k₂ w₂ =>
      rw [bElem_mul, map_smul, comulLin_bElem, comulLin_bElem, comulLin_bElem,
        comulWord_append, ← gPow_mul, ← Algebra.TensorProduct.tmul_mul_tmul]
      calc chi w₁ k₂ •
            ((gPow k₁ ⊗ₜ[ℚ] gPow k₁) * (gPow k₂ ⊗ₜ[ℚ] gPow k₂) *
              (comulWord w₁ * comulWord w₂))
          = (gPow k₁ ⊗ₜ[ℚ] gPow k₁) *
              (chi w₁ k₂ • ((gPow k₂ ⊗ₜ[ℚ] gPow k₂) * comulWord w₁)) *
              comulWord w₂ := by
            simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = (gPow k₁ ⊗ₜ[ℚ] gPow k₁) * comulWord w₁ *
              ((gPow k₂ ⊗ₜ[ℚ] gPow k₂) * comulWord w₂) := by
            rw [← comulWord_mul_gPow]; simp only [mul_assoc]

private noncomputable def comulAlg : H →ₐ[ℚ] H ⊗[ℚ] H :=
  AlgHom.ofLinearMap comulLin comulLin_one comulLin_mul

private noncomputable def counitLin : H →ₗ[ℚ] ℚ :=
  liftH (fun p : BasisIdx => if p.2 = [] then (1 : ℚ) else 0)

private lemma counitLin_bElem (k : ℤ) (w : List Bool) :
    counitLin (bElem k w) = if w = [] then 1 else 0 :=
  liftH_bElem _ k w

private lemma counitLin_one : counitLin 1 = 1 := by
  change counitLin (bElem 0 []) = 1
  simp [counitLin_bElem]

private lemma counitLin_mul (a b : H) : counitLin (a * b) = counitLin a * counitLin b := by
  induction a using H.induction with
  | h0 => simp
  | hadd x y hx hy => simp [add_mul, hx, hy]
  | hsmul q x hx => simp [hx]; ring
  | hbasis k₁ w₁ =>
    induction b using H.induction with
    | h0 => simp
    | hadd x y hx hy => simp [mul_add, hx, hy]
    | hsmul q x hx => simp [hx]; ring
    | hbasis k₂ w₂ =>
      rw [bElem_mul, map_smul, counitLin_bElem, counitLin_bElem, counitLin_bElem]
      cases w₁ with
      | nil => cases w₂ <;> simp [chi_nil]
      | cons _ _ => simp

private noncomputable def counitAlg : H →ₐ[ℚ] ℚ :=
  AlgHom.ofLinearMap counitLin counitLin_one counitLin_mul

private lemma comulAlg_gPow (k : ℤ) : comulAlg (gPow k) = gPow k ⊗ₜ[ℚ] gPow k := by
  change comulLin (bElem k []) = _
  rw [comulLin_bElem, comulWord, mul_one]

private lemma comulAlg_xBit (b : Bool) :
    comulAlg (xBit b) = xBit b ⊗ₜ[ℚ] (1 : H) + gElem ⊗ₜ[ℚ] xBit b := by
  change comulLin (bElem 0 [b]) = _
  rw [comulLin_bElem, gPow_zero, comulWord, comulWord, mul_one]
  change (1 : H ⊗[ℚ] H) * _ = _
  rw [one_mul]

private lemma counitAlg_gPow (k : ℤ) : counitAlg (gPow k) = 1 := by
  change counitLin (bElem k []) = 1
  simp [counitLin_bElem]

private lemma counitAlg_xBit (b : Bool) : counitAlg (xBit b) = 0 := by
  change counitLin (bElem 0 [b]) = 0
  simp [counitLin_bElem]

private noncomputable instance instBialgebraH : Bialgebra ℚ H :=
  Bialgebra.ofAlgHom comulAlg counitAlg
    (by
      apply algHom_ext_gens
      · simp [gElem, comulAlg_gPow]
      · simp [gInvElem, comulAlg_gPow]
      · simp [xElem, gElem, comulAlg_xBit, comulAlg_gPow, Algebra.TensorProduct.one_def,
          TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]
      · simp [yElem, gElem, comulAlg_xBit, comulAlg_gPow, Algebra.TensorProduct.one_def,
          TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc])
    (by
      apply algHom_ext_gens
      · simp [gElem, comulAlg_gPow, counitAlg_gPow]
      · simp [gInvElem, comulAlg_gPow, counitAlg_gPow]
      · simp [xElem, gElem, comulAlg_xBit, counitAlg_xBit, counitAlg_gPow]
      · simp [yElem, gElem, comulAlg_xBit, counitAlg_xBit, counitAlg_gPow])
    (by
      apply algHom_ext_gens
      · simp [gElem, comulAlg_gPow, counitAlg_gPow]
      · simp [gInvElem, comulAlg_gPow, counitAlg_gPow]
      · simp [xElem, gElem, comulAlg_xBit, counitAlg_xBit]
      · simp [yElem, gElem, comulAlg_xBit, counitAlg_xBit])

/-! ### Section 3: Antipode `S`, Hopf algebra structure, and inverse `S_inv` -/

private noncomputable def antipodeWord : List Bool → H
  | [] => 1
  | b :: w => antipodeWord w * (-(gInvElem * xBit b))

private lemma antipodeWord_append : ∀ w₁ w₂ : List Bool,
    antipodeWord (w₁ ++ w₂) = antipodeWord w₂ * antipodeWord w₁
  | [], w₂ => by simp [antipodeWord]
  | b :: w₁, w₂ => by simp [antipodeWord, antipodeWord_append w₁ w₂, mul_assoc]

private lemma gPow_neg_mul_antipodeWord (w : List Bool) (k : ℤ) :
    gPow (-k) * antipodeWord w = chi w k • (antipodeWord w * gPow (-k)) := by
  induction w with
  | nil => simp [antipodeWord, chi_nil]
  | cons b w ih =>
    have hstep : gPow (-k) * (-(gInvElem * xBit b)) =
        (qBit b) ^ (-k) • ((-(gInvElem * xBit b)) * gPow (-k)) := by
      have hcomm : gPow (-k) * gInvElem = gInvElem * gPow (-k) := by
        rw [gInvElem, gPow_mul, gPow_mul, add_comm]
      have hxk : xBit b * gPow (-k) = (qBit b) ^ k • (gPow (-k) * xBit b) := by
        simpa using xBit_mul_gPow b (-k)
      calc gPow (-k) * (-(gInvElem * xBit b))
          = -(gInvElem * (gPow (-k) * xBit b)) := by
            rw [mul_neg, ← mul_assoc, hcomm, mul_assoc]
        _ = (qBit b) ^ (-k) • (-((qBit b) ^ k • (gInvElem * (gPow (-k) * xBit b)))) := by
            rw [smul_neg, smul_smul, ← zpow_add₀ (qBit_ne_zero b), neg_add_cancel, zpow_zero,
              one_smul]
        _ = (qBit b) ^ (-k) • ((-(gInvElem * xBit b)) * gPow (-k)) := by
            rw [neg_mul, mul_assoc, hxk, mul_smul_comm]
    calc gPow (-k) * antipodeWord (b :: w)
        = (gPow (-k) * antipodeWord w) * (-(gInvElem * xBit b)) := by
          simp [antipodeWord, mul_assoc]
      _ = chi w k • (antipodeWord w * (gPow (-k) * (-(gInvElem * xBit b)))) := by
          rw [ih, smul_mul_assoc, mul_assoc]
      _ = chi (b :: w) k • (antipodeWord (b :: w) * gPow (-k)) := by
          rw [hstep, mul_smul_comm, smul_smul, mul_comm (chi w k)]
          simp only [antipodeWord, chi, mul_assoc]

private noncomputable def antipodeLin : H →ₗ[ℚ] H :=
  liftH (fun p => antipodeWord p.2 * gPow (-p.1))

private lemma antipodeLin_bElem (k : ℤ) (w : List Bool) :
    antipodeLin (bElem k w) = antipodeWord w * gPow (-k) :=
  liftH_bElem _ k w

private lemma antipodeLin_one : antipodeLin 1 = 1 := by
  change antipodeLin (bElem 0 []) = 1
  simp [antipodeLin_bElem, antipodeWord, gPow_zero]

private lemma antipodeLin_mul (a b : H) :
    antipodeLin (a * b) = antipodeLin b * antipodeLin a := by
  induction a using H.induction with
  | h0 => simp
  | hadd x y hx hy => simp [add_mul, mul_add, hx, hy]
  | hsmul q x hx => simp [hx]
  | hbasis k₁ w₁ =>
    induction b using H.induction with
    | h0 => simp
    | hadd x y hx hy => simp [mul_add, add_mul, hx, hy]
    | hsmul q x hx => simp [hx]
    | hbasis k₂ w₂ =>
      rw [bElem_mul, map_smul, antipodeLin_bElem, antipodeLin_bElem, antipodeLin_bElem,
        antipodeWord_append, neg_add, add_comm (-k₁), ← gPow_mul]
      calc chi w₁ k₂ • (antipodeWord w₂ * antipodeWord w₁ * (gPow (-k₂) * gPow (-k₁)))
          = antipodeWord w₂ * (chi w₁ k₂ • (antipodeWord w₁ * gPow (-k₂))) * gPow (-k₁) := by
            simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = antipodeWord w₂ * gPow (-k₂) * (antipodeWord w₁ * gPow (-k₁)) := by
            rw [← gPow_neg_mul_antipodeWord]; simp only [mul_assoc]

private lemma antipodeLin_gElem : antipodeLin gElem = gInvElem := by
  change antipodeLin (bElem 1 []) = gPow (-1)
  simp [antipodeLin_bElem, antipodeWord]

private lemma antipodeLin_gInvElem : antipodeLin gInvElem = gElem := by
  change antipodeLin (bElem (-1) []) = gPow 1
  simp [antipodeLin_bElem, antipodeWord]

private lemma antipodeLin_xBit (b : Bool) : antipodeLin (xBit b) = -(gInvElem * xBit b) := by
  change antipodeLin (bElem 0 [b]) = _
  simp [antipodeLin_bElem, antipodeWord, gPow_zero]

private lemma mul_antipode_rTensor_comul_H :
    LinearMap.mul' ℚ H ∘ₗ antipodeLin.rTensor H ∘ₗ Coalgebra.comul =
      Algebra.linearMap ℚ H ∘ₗ Coalgebra.counit := by
  let ϕ : H ⊗[ℚ] H →ₗ[ℚ] H := LinearMap.mul' ℚ H ∘ₗ antipodeLin.rTensor H
  have hϕ_step : ∀ (t₁ : H ⊗[ℚ] H) (u₂ v₂ : H),
      ϕ (t₁ * (u₂ ⊗ₜ[ℚ] v₂)) = antipodeLin u₂ * ϕ t₁ * v₂ := by
    intro t₁ u₂ v₂
    induction t₁ using TensorProduct.induction_on with
    | zero => simp
    | tmul u₁ v₁ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      change antipodeLin (u₁ * u₂) * (v₁ * v₂) = antipodeLin u₂ * (antipodeLin u₁ * v₁) * v₂
      rw [antipodeLin_mul]; simp only [mul_assoc]
    | add x y hx hy => simp only [add_mul, map_add, hx, hy, mul_add]
  have hϕ_mul : ∀ (t₁ t₂ : H ⊗[ℚ] H) (c : ℚ),
      ϕ t₁ = algebraMap ℚ H c → ϕ (t₁ * t₂) = c • ϕ t₂ := by
    intro t₁ t₂ c hc
    induction t₂ using TensorProduct.induction_on with
    | zero => simp
    | tmul u₂ v₂ =>
      rw [hϕ_step, hc, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
      rfl
    | add x y hx hy => simp only [mul_add, map_add, hx, hy, smul_add]
  apply LinearMap.ext
  exact forall_of_subalgebra
    (fun a => ϕ (Coalgebra.comul a) = algebraMap ℚ H (Coalgebra.counit a))
    (by simp)
    (fun _ _ ha hb => by simp [ha, hb])
    (fun q _ ha => by
      rw [map_smul, map_smul, ha, map_smul, smul_eq_mul, map_mul, Algebra.smul_def])
    (by
      rw [Bialgebra.comul_one, Bialgebra.counit_one]
      change antipodeLin 1 * 1 = 1
      rw [antipodeLin_one, mul_one])
    (fun x y hx hy => by
      rw [Bialgebra.comul_mul, hϕ_mul _ _ _ hx, hy, Bialgebra.counit_mul,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul])
    (by
      change ϕ (comulAlg gElem) = algebraMap ℚ H (counitAlg gElem)
      rw [gElem, comulAlg_gPow, counitAlg_gPow]
      change antipodeLin gElem * gElem = 1
      rw [antipodeLin_gElem, gInvElem_mul_gElem])
    (by
      change ϕ (comulAlg gInvElem) = algebraMap ℚ H (counitAlg gInvElem)
      rw [gInvElem, comulAlg_gPow, counitAlg_gPow]
      change antipodeLin gInvElem * gInvElem = 1
      rw [antipodeLin_gInvElem, gElem_mul_gInvElem])
    (by
      change ϕ (comulAlg xElem) = algebraMap ℚ H (counitAlg xElem)
      rw [xElem, comulAlg_xBit, counitAlg_xBit, map_add, map_zero]
      change antipodeLin (xBit false) * 1 + antipodeLin gElem * xBit false = 0
      rw [antipodeLin_xBit, antipodeLin_gElem, mul_one, neg_add_cancel])
    (by
      change ϕ (comulAlg yElem) = algebraMap ℚ H (counitAlg yElem)
      rw [yElem, comulAlg_xBit, counitAlg_xBit, map_add, map_zero]
      change antipodeLin (xBit true) * 1 + antipodeLin gElem * xBit true = 0
      rw [antipodeLin_xBit, antipodeLin_gElem, mul_one, neg_add_cancel])

private lemma mul_antipode_lTensor_comul_H :
    LinearMap.mul' ℚ H ∘ₗ antipodeLin.lTensor H ∘ₗ Coalgebra.comul =
      Algebra.linearMap ℚ H ∘ₗ Coalgebra.counit := by
  let ψ : H ⊗[ℚ] H →ₗ[ℚ] H := LinearMap.mul' ℚ H ∘ₗ antipodeLin.lTensor H
  have hψ_step : ∀ (u₁ v₁ : H) (t₂ : H ⊗[ℚ] H),
      ψ ((u₁ ⊗ₜ[ℚ] v₁) * t₂) = u₁ * ψ t₂ * antipodeLin v₁ := by
    intro u₁ v₁ t₂
    induction t₂ using TensorProduct.induction_on with
    | zero => simp
    | tmul u₂ v₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      change (u₁ * u₂) * antipodeLin (v₁ * v₂) = u₁ * (u₂ * antipodeLin v₂) * antipodeLin v₁
      rw [antipodeLin_mul]; simp only [mul_assoc]
    | add x y hx hy => simp only [mul_add, map_add, hx, hy, add_mul]
  have hψ_mul : ∀ (t₁ t₂ : H ⊗[ℚ] H) (c : ℚ),
      ψ t₂ = algebraMap ℚ H c → ψ (t₁ * t₂) = c • ψ t₁ := by
    intro t₁ t₂ c hc
    induction t₁ using TensorProduct.induction_on with
    | zero => simp
    | tmul u₁ v₁ =>
      rw [hψ_step, hc, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
      rfl
    | add x y hx hy => simp only [add_mul, map_add, hx, hy, smul_add]
  apply LinearMap.ext
  exact forall_of_subalgebra
    (fun a => ψ (Coalgebra.comul a) = algebraMap ℚ H (Coalgebra.counit a))
    (by simp)
    (fun _ _ ha hb => by simp [ha, hb])
    (fun q _ ha => by
      rw [map_smul, map_smul, ha, map_smul, smul_eq_mul, map_mul, Algebra.smul_def])
    (by
      rw [Bialgebra.comul_one, Bialgebra.counit_one]
      change 1 * antipodeLin 1 = 1
      rw [antipodeLin_one, mul_one])
    (fun x y hx hy => by
      rw [Bialgebra.comul_mul, hψ_mul _ _ _ hy, hx, Bialgebra.counit_mul,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm])
    (by
      change ψ (comulAlg gElem) = algebraMap ℚ H (counitAlg gElem)
      rw [gElem, comulAlg_gPow, counitAlg_gPow]
      change gElem * antipodeLin gElem = 1
      rw [antipodeLin_gElem, gElem_mul_gInvElem])
    (by
      change ψ (comulAlg gInvElem) = algebraMap ℚ H (counitAlg gInvElem)
      rw [gInvElem, comulAlg_gPow, counitAlg_gPow]
      change gInvElem * antipodeLin gInvElem = 1
      rw [antipodeLin_gInvElem, gInvElem_mul_gElem])
    (by
      change ψ (comulAlg xElem) = algebraMap ℚ H (counitAlg xElem)
      rw [xElem, comulAlg_xBit, counitAlg_xBit, map_add, map_zero]
      change xBit false * antipodeLin 1 + gElem * antipodeLin (xBit false) = 0
      rw [antipodeLin_one, antipodeLin_xBit, mul_one, mul_neg, ← mul_assoc, gElem_mul_gInvElem,
        one_mul, add_neg_cancel])
    (by
      change ψ (comulAlg yElem) = algebraMap ℚ H (counitAlg yElem)
      rw [yElem, comulAlg_xBit, counitAlg_xBit, map_add, map_zero]
      change xBit true * antipodeLin 1 + gElem * antipodeLin (xBit true) = 0
      rw [antipodeLin_one, antipodeLin_xBit, mul_one, mul_neg, ← mul_assoc, gElem_mul_gInvElem,
        one_mul, add_neg_cancel])

private noncomputable instance instHopfAlgebraH : HopfAlgebra ℚ H where
  antipode := antipodeLin
  mul_antipode_rTensor_comul := mul_antipode_rTensor_comul_H
  mul_antipode_lTensor_comul := mul_antipode_lTensor_comul_H

private noncomputable def antipodeInvWord : List Bool → H
  | [] => 1
  | b :: w => antipodeInvWord w * (-(xBit b * gInvElem))

private lemma antipodeInvWord_append : ∀ w₁ w₂ : List Bool,
    antipodeInvWord (w₁ ++ w₂) = antipodeInvWord w₂ * antipodeInvWord w₁
  | [], w₂ => by simp [antipodeInvWord]
  | b :: w₁, w₂ => by simp [antipodeInvWord, antipodeInvWord_append w₁ w₂, mul_assoc]

private lemma gPow_neg_mul_antipodeInvWord (w : List Bool) (k : ℤ) :
    gPow (-k) * antipodeInvWord w = chi w k • (antipodeInvWord w * gPow (-k)) := by
  induction w with
  | nil => simp [antipodeInvWord, chi_nil]
  | cons b w ih =>
    have hstep : gPow (-k) * (-(xBit b * gInvElem)) =
        (qBit b) ^ (-k) • ((-(xBit b * gInvElem)) * gPow (-k)) := by
      have hxb : xBit b * gInvElem = qBit b • (gInvElem * xBit b) := by
        simpa [gInvElem] using xBit_mul_gPow b (-1)
      have hcomm : gPow (-k) * gInvElem = gInvElem * gPow (-k) := by
        rw [gInvElem, gPow_mul, gPow_mul, add_comm]
      have hxk : xBit b * gPow (-k) = (qBit b) ^ k • (gPow (-k) * xBit b) := by
        simpa using xBit_mul_gPow b (-k)
      rw [hxb]
      calc gPow (-k) * (-(qBit b • (gInvElem * xBit b)))
          = -(qBit b • (gInvElem * (gPow (-k) * xBit b))) := by
            rw [mul_neg, mul_smul_comm, ← mul_assoc, hcomm, mul_assoc]
        _ = (qBit b) ^ (-k) • (-(qBit b • ((qBit b) ^ k • (gInvElem * (gPow (-k) * xBit b))))) := by
            rw [smul_neg, smul_comm ((qBit b) ^ (-k)) (qBit b)]
            congr 2
            rw [smul_smul, ← zpow_add₀ (qBit_ne_zero b), neg_add_cancel, zpow_zero, one_smul]
        _ = (qBit b) ^ (-k) • ((-(qBit b • (gInvElem * xBit b))) * gPow (-k)) := by
            rw [neg_mul, smul_mul_assoc, mul_assoc, hxk, mul_smul_comm]
    calc gPow (-k) * antipodeInvWord (b :: w)
        = (gPow (-k) * antipodeInvWord w) * (-(xBit b * gInvElem)) := by
          simp [antipodeInvWord, mul_assoc]
      _ = chi w k • (antipodeInvWord w * (gPow (-k) * (-(xBit b * gInvElem)))) := by
          rw [ih, smul_mul_assoc, mul_assoc]
      _ = chi (b :: w) k • (antipodeInvWord (b :: w) * gPow (-k)) := by
          rw [hstep, mul_smul_comm, smul_smul, mul_comm (chi w k)]
          simp only [antipodeInvWord, chi, mul_assoc]

private noncomputable def antipodeInvLin : H →ₗ[ℚ] H :=
  liftH (fun p => antipodeInvWord p.2 * gPow (-p.1))

private lemma antipodeInvLin_bElem (k : ℤ) (w : List Bool) :
    antipodeInvLin (bElem k w) = antipodeInvWord w * gPow (-k) :=
  liftH_bElem _ k w

private lemma antipodeInvLin_one : antipodeInvLin 1 = 1 := by
  change antipodeInvLin (bElem 0 []) = 1
  simp [antipodeInvLin_bElem, antipodeInvWord, gPow_zero]

private lemma antipodeInvLin_mul (a b : H) :
    antipodeInvLin (a * b) = antipodeInvLin b * antipodeInvLin a := by
  induction a using H.induction with
  | h0 => simp
  | hadd x y hx hy => simp [add_mul, mul_add, hx, hy]
  | hsmul q x hx => simp [hx]
  | hbasis k₁ w₁ =>
    induction b using H.induction with
    | h0 => simp
    | hadd x y hx hy => simp [mul_add, add_mul, hx, hy]
    | hsmul q x hx => simp [hx]
    | hbasis k₂ w₂ =>
      rw [bElem_mul, map_smul, antipodeInvLin_bElem, antipodeInvLin_bElem, antipodeInvLin_bElem,
        antipodeInvWord_append, neg_add, add_comm (-k₁), ← gPow_mul]
      calc chi w₁ k₂ •
            (antipodeInvWord w₂ * antipodeInvWord w₁ * (gPow (-k₂) * gPow (-k₁)))
          = antipodeInvWord w₂ * (chi w₁ k₂ • (antipodeInvWord w₁ * gPow (-k₂))) *
              gPow (-k₁) := by
            simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = antipodeInvWord w₂ * gPow (-k₂) * (antipodeInvWord w₁ * gPow (-k₁)) := by
            rw [← gPow_neg_mul_antipodeInvWord]; simp only [mul_assoc]

private lemma antipodeInvLin_gElem : antipodeInvLin gElem = gInvElem := by
  change antipodeInvLin (bElem 1 []) = gPow (-1)
  simp [antipodeInvLin_bElem, antipodeInvWord]

private lemma antipodeInvLin_gInvElem : antipodeInvLin gInvElem = gElem := by
  change antipodeInvLin (bElem (-1) []) = gPow 1
  simp [antipodeInvLin_bElem, antipodeInvWord]

private lemma antipodeInvLin_xBit (b : Bool) :
    antipodeInvLin (xBit b) = -(xBit b * gInvElem) := by
  change antipodeInvLin (bElem 0 [b]) = _
  simp [antipodeInvLin_bElem, antipodeInvWord, gPow_zero]

private lemma antipode_comp_inv :
    HopfAlgebra.antipode ℚ (A := H) ∘ₗ antipodeInvLin = LinearMap.id := by
  apply LinearMap.ext
  exact forall_of_subalgebra (fun a => antipodeLin (antipodeInvLin a) = a)
    (by simp)
    (fun _ _ ha hb => by simp [ha, hb])
    (fun q _ ha => by simp [ha])
    (by rw [antipodeInvLin_one, antipodeLin_one])
    (fun _ _ ha hb => by rw [antipodeInvLin_mul, antipodeLin_mul, ha, hb])
    (by rw [antipodeInvLin_gElem, antipodeLin_gInvElem])
    (by rw [antipodeInvLin_gInvElem, antipodeLin_gElem])
    (by
      rw [xElem, antipodeInvLin_xBit, map_neg, antipodeLin_mul, antipodeLin_gInvElem,
        antipodeLin_xBit, mul_neg, neg_neg, ← mul_assoc, gElem_mul_gInvElem, one_mul])
    (by
      rw [yElem, antipodeInvLin_xBit, map_neg, antipodeLin_mul, antipodeLin_gInvElem,
        antipodeLin_xBit, mul_neg, neg_neg, ← mul_assoc, gElem_mul_gInvElem, one_mul])

private lemma inv_comp_antipode :
    antipodeInvLin ∘ₗ HopfAlgebra.antipode ℚ (A := H) = LinearMap.id := by
  apply LinearMap.ext
  exact forall_of_subalgebra (fun a => antipodeInvLin (antipodeLin a) = a)
    (by simp)
    (fun _ _ ha hb => by simp [ha, hb])
    (fun q _ ha => by simp [ha])
    (by rw [antipodeLin_one, antipodeInvLin_one])
    (fun _ _ ha hb => by rw [antipodeLin_mul, antipodeInvLin_mul, ha, hb])
    (by rw [antipodeLin_gElem, antipodeInvLin_gInvElem])
    (by rw [antipodeLin_gInvElem, antipodeInvLin_gElem])
    (by
      rw [xElem, antipodeLin_xBit, map_neg, antipodeInvLin_mul, antipodeInvLin_xBit,
        antipodeInvLin_gInvElem, neg_mul, neg_neg, mul_assoc, gInvElem_mul_gElem, mul_one])
    (by
      rw [yElem, antipodeLin_xBit, map_neg, antipodeInvLin_mul, antipodeInvLin_xBit,
        antipodeInvLin_gInvElem, neg_mul, neg_neg, mul_assoc, gInvElem_mul_gElem, mul_one])

/-! ### Section 4: The 2-dimensional right comodule and non-isomorphism of `L₁`, `L₂` -/

private abbrev V : Type := Fin 2 → ℚ

private def e0 : V := Pi.single 0 1
private def e1 : V := Pi.single 1 1

private lemma v_decomp (v : V) : v = v 0 • e0 + v 1 • e1 := by
  ext i
  fin_cases i <;> simp [e0, e1]

private lemma linMap_V_ext {W : Type*} [AddCommMonoid W] [Module ℚ W]
    {f₁ f₂ : V →ₗ[ℚ] W} (h0 : f₁ e0 = f₂ e0) (h1 : f₁ e1 = f₂ e1) : f₁ = f₂ := by
  apply LinearMap.ext
  intro v
  conv_lhs => rw [v_decomp v]
  conv_rhs => rw [v_decomp v]
  simp [h0, h1]

private noncomputable def coactR : V →ₗ[ℚ] V ⊗[ℚ] H where
  toFun v := v 0 • (e0 ⊗ₜ[ℚ] gElem) + v 1 • (e0 ⊗ₜ[ℚ] (xElem + yElem) + e1 ⊗ₜ[ℚ] (1 : H))
  map_add' u v := by simp [add_smul]; abel
  map_smul' q v := by simp [mul_smul, smul_add]

private lemma coactR_e0 : coactR e0 = e0 ⊗ₜ[ℚ] gElem := by
  simp [coactR, e0]

private lemma coactR_e1 : coactR e1 = e0 ⊗ₜ[ℚ] (xElem + yElem) + e1 ⊗ₜ[ℚ] (1 : H) := by
  simp [coactR, e1]

private noncomputable def rightComodM : RightComodule ℚ H V where
  coact := coactR
  coassoc := by
    apply linMap_V_ext
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coactR_e0, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, TensorProduct.assoc_tmul]
      change e0 ⊗ₜ[ℚ] (gElem ⊗ₜ[ℚ] gElem) = e0 ⊗ₜ[ℚ] (comulAlg gElem)
      rw [gElem, comulAlg_gPow]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coactR_e1, map_add,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, coactR_e0, TensorProduct.add_tmul,
        TensorProduct.assoc_tmul]
      have hcomul_x : Coalgebra.comul (R := ℚ) xElem =
          xElem ⊗ₜ[ℚ] (1 : H) + gElem ⊗ₜ[ℚ] xElem := by
        change comulAlg xElem = _; rw [xElem, comulAlg_xBit]
      have hcomul_y : Coalgebra.comul (R := ℚ) yElem =
          yElem ⊗ₜ[ℚ] (1 : H) + gElem ⊗ₜ[ℚ] yElem := by
        change comulAlg yElem = _; rw [yElem, comulAlg_xBit]
      have hcomul_one : Coalgebra.comul (R := ℚ) (1 : H) = (1 : H) ⊗ₜ[ℚ] (1 : H) := by
        rw [Bialgebra.comul_one]; rfl
      rw [hcomul_x, hcomul_y, hcomul_one]
      simp only [TensorProduct.tmul_add]
      abel
  counit := by
    apply linMap_V_ext
    · simp only [LinearMap.comp_apply, coactR_e0, LinearMap.lTensor_tmul,
        LinearMap.flip_apply, TensorProduct.mk_apply]
      change e0 ⊗ₜ[ℚ] counitAlg gElem = e0 ⊗ₜ[ℚ] (1 : ℚ)
      rw [gElem, counitAlg_gPow]
    · simp only [LinearMap.comp_apply, coactR_e1, map_add, LinearMap.lTensor_tmul,
        LinearMap.flip_apply, TensorProduct.mk_apply]
      have hcx : Coalgebra.counit (R := ℚ) xElem = 0 := by
        change counitAlg xElem = 0; rw [xElem, counitAlg_xBit]
      have hcy : Coalgebra.counit (R := ℚ) yElem = 0 := by
        change counitAlg yElem = 0; rw [yElem, counitAlg_xBit]
      rw [hcx, hcy, add_zero, Bialgebra.counit_one, TensorProduct.tmul_zero, zero_add]

private lemma comul_gInv_xBit (b : Bool) :
    Coalgebra.comul (R := ℚ) (gInvElem * xBit b) =
      (gInvElem * xBit b) ⊗ₜ[ℚ] gInvElem + (1 : H) ⊗ₜ[ℚ] (gInvElem * xBit b) := by
  change comulAlg (gInvElem * xBit b) = _
  rw [map_mul, gInvElem, comulAlg_gPow, comulAlg_xBit, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    show gPow (-1) * gElem = 1 from gInvElem_mul_gElem]

private lemma counit_gInv_xBit (b : Bool) :
    Coalgebra.counit (R := ℚ) (gInvElem * xBit b) = 0 := by
  change counitAlg (gInvElem * xBit b) = 0
  rw [map_mul, counitAlg_xBit, mul_zero]

private noncomputable def coactL (c₀ c₁ : ℚ) : V →ₗ[ℚ] H ⊗[ℚ] V where
  toFun v := v 0 • (gInvElem ⊗ₜ[ℚ] e0) +
    v 1 • ((c₀ • (gInvElem * xElem) + c₁ • (gInvElem * yElem)) ⊗ₜ[ℚ] e0 + (1 : H) ⊗ₜ[ℚ] e1)
  map_add' u v := by simp [add_smul]; abel
  map_smul' q v := by simp [mul_smul, smul_add]

private lemma coactL_e0 (c₀ c₁ : ℚ) : coactL c₀ c₁ e0 = gInvElem ⊗ₜ[ℚ] e0 := by
  simp [coactL, e0]

private lemma coactL_e1 (c₀ c₁ : ℚ) :
    coactL c₀ c₁ e1 =
      (c₀ • (gInvElem * xElem) + c₁ • (gInvElem * yElem)) ⊗ₜ[ℚ] e0 + (1 : H) ⊗ₜ[ℚ] e1 := by
  simp [coactL, e1]

private noncomputable def mkLeftComod (c₀ c₁ : ℚ) : LeftComodule ℚ H V where
  coact := coactL c₀ c₁
  coassoc := by
    apply linMap_V_ext
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coactL_e0, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul]
      change (TensorProduct.assoc ℚ H H V) (comulAlg gInvElem ⊗ₜ[ℚ] e0) =
        gInvElem ⊗ₜ[ℚ] (gInvElem ⊗ₜ[ℚ] e0)
      rw [gInvElem, comulAlg_gPow, TensorProduct.assoc_tmul]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coactL_e1, map_add, map_smul,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, coactL_e0]
      have h1 : Coalgebra.comul (R := ℚ) (1 : H) = (1 : H) ⊗ₜ[ℚ] (1 : H) := by
        rw [Bialgebra.comul_one]; rfl
      rw [xElem, yElem, comul_gInv_xBit false, comul_gInv_xBit true, h1]
      simp only [smul_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_add, map_smul,
        TensorProduct.assoc_tmul]
      abel
  counit := by
    apply linMap_V_ext
    · simp only [LinearMap.comp_apply, coactL_e0, LinearMap.rTensor_tmul, TensorProduct.mk_apply]
      change counitAlg gInvElem ⊗ₜ[ℚ] e0 = (1 : ℚ) ⊗ₜ[ℚ] e0
      rw [gInvElem, counitAlg_gPow]
    · simp only [LinearMap.comp_apply, coactL_e1, map_add, map_smul, LinearMap.rTensor_tmul,
        TensorProduct.mk_apply]
      rw [xElem, yElem, counit_gInv_xBit false, counit_gInv_xBit true, Bialgebra.counit_one]
      simp

private lemma leftS_coact_eq :
    (mkLeftComod (-1) (-1)).coact =
      coactLeftVia ℚ H V rightComodM (HopfAlgebra.antipode ℚ) := by
  apply linMap_V_ext
  · simp only [mkLeftComod, coactL_e0, coactLeftVia, rightComodM, LinearMap.comp_apply,
      LinearEquiv.coe_coe, coactR_e0, LinearMap.lTensor_tmul, TensorProduct.comm_tmul]
    change gInvElem ⊗ₜ[ℚ] e0 = antipodeLin gElem ⊗ₜ[ℚ] e0
    rw [antipodeLin_gElem]
  · simp only [mkLeftComod, coactL_e1, coactLeftVia, rightComodM, LinearMap.comp_apply,
      LinearEquiv.coe_coe, coactR_e1, map_add, LinearMap.lTensor_tmul, TensorProduct.comm_tmul]
    change ((-1 : ℚ) • (gInvElem * xElem) + (-1 : ℚ) • (gInvElem * yElem)) ⊗ₜ[ℚ] e0 +
        (1 : H) ⊗ₜ[ℚ] e1 =
      (antipodeLin xElem + antipodeLin yElem) ⊗ₜ[ℚ] e0 + antipodeLin 1 ⊗ₜ[ℚ] e1
    rw [xElem, yElem, antipodeLin_xBit, antipodeLin_xBit, antipodeLin_one]
    simp

private lemma leftSInv_coact_eq :
    (mkLeftComod (-2) (-3)).coact = coactLeftVia ℚ H V rightComodM antipodeInvLin := by
  apply linMap_V_ext
  · simp only [mkLeftComod, coactL_e0, coactLeftVia, rightComodM, LinearMap.comp_apply,
      LinearEquiv.coe_coe, coactR_e0, LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
      antipodeInvLin_gElem]
  · simp only [mkLeftComod, coactL_e1, coactLeftVia, rightComodM, LinearMap.comp_apply,
      LinearEquiv.coe_coe, coactR_e1, map_add, LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
      antipodeInvLin_one]
    have hx : antipodeInvLin xElem = (-2 : ℚ) • (gInvElem * xElem) := by
      rw [xElem, antipodeInvLin_xBit, gInvElem, xBit_mul_gPow]
      simp [qBit]
    have hy : antipodeInvLin yElem = (-3 : ℚ) • (gInvElem * yElem) := by
      rw [yElem, antipodeInvLin_xBit, gInvElem, xBit_mul_gPow]
      simp [qBit]
    rw [hx, hy]

private noncomputable def extract (u : BasisIdx) (j : Fin 2) : H ⊗[ℚ] V →ₗ[ℚ] ℚ :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun h v => coeffH u h * v j)
    (fun h₁ h₂ v => by simp [coeffH_add, add_mul])
    (fun q h v => by simp [coeffH_smul, mul_assoc])
    (fun h v₁ v₂ => by simp [mul_add])
    (fun q h v => by simp [mul_left_comm]))

private lemma extract_tmul (u : BasisIdx) (j : Fin 2) (h : H) (v : V) :
    extract u j (h ⊗ₜ[ℚ] v) = coeffH u h * v j := rfl

private lemma gInv_mul_xBit_eq (b : Bool) : gInvElem * xBit b = bElem (-1) [b] := by
  rw [gInvElem, xBit, gPow_mul_bElem, add_zero]

private lemma no_iso_left_comod :
    ¬ Nonempty (LeftComoduleIso ℚ H (mkLeftComod (-1) (-1)) (mkLeftComod (-2) (-3))) := by
  rintro ⟨iso⟩
  let f : V ≃ₗ[ℚ] V := iso.toLinearEquiv
  have hinter : ∀ v : V,
      f.toLinearMap.lTensor H (coactL (-1) (-1) v) = coactL (-2) (-3) (f v) := fun v =>
    LinearMap.congr_fun iso.map_coact v
  let a : ℚ := f e0 0
  let c : ℚ := f e0 1
  let b : ℚ := f e1 0
  let d : ℚ := f e1 1
  have hfe0 : f e0 = a • e0 + c • e1 := v_decomp (f e0)
  have hfe1 : f e1 = b • e0 + d • e1 := v_decomp (f e1)
  have hc0 : c = 0 := by
    have heq := congrArg (extract (0, []) 1) (hinter e0)
    rw [coactL_e0, hfe0] at heq
    simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, hfe0, map_add, map_smul,
      coactL_e0, coactL_e1, extract_tmul, smul_eq_mul] at heq
    simp only [xElem, yElem, gInvElem, gPow, coeffH_add, coeffH_smul,
      coeffH_bElem, coeffH_one, e0, e1, Pi.single_apply] at heq
    norm_num at heq
    exact heq.symm
  have h1_eq := hinter e1
  rw [coactL_e1, hfe1] at h1_eq
  have ha2d : -a = -2 * d := by
    have heq := congrArg (extract (-1, [false]) 0) h1_eq
    simp only [map_add, map_smul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, hfe0, hfe1, hc0,
      zero_smul, add_zero, coactL_e0, coactL_e1, extract_tmul, smul_eq_mul] at heq
    simp only [xElem, yElem, gInv_mul_xBit_eq] at heq
    simp only [gInvElem, gPow, coeffH_add, coeffH_smul,
      coeffH_bElem, coeffH_one, e0, e1, Pi.single_apply] at heq
    norm_num at heq
    linarith
  have ha3d : -a = -3 * d := by
    have heq := congrArg (extract (-1, [true]) 0) h1_eq
    simp only [map_add, map_smul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, hfe0, hfe1, hc0,
      zero_smul, add_zero, coactL_e0, coactL_e1, extract_tmul, smul_eq_mul] at heq
    simp only [xElem, yElem, gInv_mul_xBit_eq] at heq
    simp only [gInvElem, gPow, coeffH_add, coeffH_smul,
      coeffH_bElem, coeffH_one, e0, e1, Pi.single_apply] at heq
    norm_num at heq
    linarith
  have ha0 : a = 0 := by linarith
  have hfe0_zero : f e0 = 0 := by rw [hfe0, ha0, hc0, zero_smul, zero_smul, add_zero]
  have he0_zero : e0 = 0 := f.injective (hfe0_zero.trans (map_zero f).symm)
  have h01 : (1 : ℚ) = 0 := by
    have := congrFun he0_zero 0
    simp [e0] at this
  norm_num at h01

end OMA.Mo496574

theorem OMA.solution : type_of% @OMA.S_mo_496574.main :=
  ⟨OMA.Mo496574.H, inferInstance, inferInstance, OMA.Mo496574.antipodeInvLin,
    OMA.Mo496574.antipode_comp_inv, OMA.Mo496574.inv_comp_antipode,
    OMA.Mo496574.V, inferInstance, inferInstance, OMA.Mo496574.rightComodM,
    OMA.Mo496574.mkLeftComod (-1) (-1), OMA.Mo496574.mkLeftComod (-2) (-3),
    OMA.Mo496574.leftS_coact_eq, OMA.Mo496574.leftSInv_coact_eq,
    OMA.Mo496574.no_iso_left_comod⟩
