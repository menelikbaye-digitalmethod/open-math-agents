import OMAStatements.S_mo_296233
import Mathlib

namespace OMA.S_mo_296233

open TensorProduct KaehlerDifferential

universe u

section Proof296233

/-- Clean square-zero extension with no pre-existing Algebra instances to avoid diamonds. -/
private structure Dual (S M : Type u) where
  fst : S
  snd : M

private lemma Dual.ext {S M : Type u} {x y : Dual S M}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

private instance instAddCommGroupDual (S M : Type u) [CommRing S] [AddCommGroup M] :
    AddCommGroup (Dual S M) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc x y z := Dual.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := Dual.ext (zero_add _) (zero_add _)
  add_zero x := Dual.ext (add_zero _) (add_zero _)
  add_comm x y := Dual.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel x := Dual.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := Dual.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero x := Dual.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := Dual.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' x := Dual.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := Dual.ext (by change ((n : ℤ) + 1) • x.fst = (n : ℤ) • x.fst + x.fst; rw [add_zsmul, one_zsmul])
    (by change ((n : ℤ) + 1) • x.snd = (n : ℤ) • x.snd + x.snd; rw [add_zsmul, one_zsmul])
  zsmul_neg' n x := Dual.ext (by change (Int.negSucc n) • x.fst = -(((n : ℤ) + 1) • x.fst); rw [negSucc_zsmul, ← natCast_zsmul]; push_cast; rfl)
    (by change (Int.negSucc n) • x.snd = -(((n : ℤ) + 1) • x.snd); rw [negSucc_zsmul, ← natCast_zsmul]; push_cast; rfl)

private instance instCommRingDual (S M : Type u) [CommRing S] [AddCommGroup M] [Module S M] :
    CommRing (Dual S M) where
  one := ⟨1, 0⟩
  mul x y := ⟨x.fst * y.fst, x.fst • y.snd + y.fst • x.snd⟩
  mul_assoc x y z := Dual.ext (mul_assoc _ _ _) (by
    change (x.fst * y.fst) • z.snd + z.fst • (x.fst • y.snd + y.fst • x.snd) =
      x.fst • (y.fst • z.snd + z.fst • y.snd) + (y.fst * z.fst) • x.snd
    simp only [smul_add, mul_smul]
    rw [smul_comm z.fst x.fst, smul_comm z.fst y.fst]
    abel)
  one_mul x := Dual.ext (one_mul _) (by
    change (1 : S) • x.snd + x.fst • (0 : M) = x.snd
    rw [one_smul, smul_zero, add_zero])
  mul_one x := Dual.ext (mul_one _) (by
    change x.fst • (0 : M) + (1 : S) • x.snd = x.snd
    rw [smul_zero, one_smul, zero_add])
  mul_comm x y := Dual.ext (mul_comm _ _) (add_comm _ _)
  left_distrib x y z := Dual.ext (left_distrib _ _ _) (by
    change x.fst • (y.snd + z.snd) + (y.fst + z.fst) • x.snd =
      (x.fst • y.snd + y.fst • x.snd) + (x.fst • z.snd + z.fst • x.snd)
    simp only [smul_add, add_smul]; abel)
  right_distrib x y z := Dual.ext (right_distrib _ _ _) (by
    change (x.fst + y.fst) • z.snd + z.fst • (x.snd + y.snd) =
      (x.fst • z.snd + z.fst • x.snd) + (y.fst • z.snd + z.fst • y.snd)
    simp only [smul_add, add_smul]; abel)
  zero_mul x := Dual.ext (zero_mul _) (by
    change (0 : S) • x.snd + x.fst • (0 : M) = 0
    rw [zero_smul, smul_zero, add_zero])
  mul_zero x := Dual.ext (mul_zero _) (by
    change x.fst • (0 : M) + (0 : S) • x.snd = 0
    rw [smul_zero, zero_smul, add_zero])

variable (k A B C : Type u) [CommRing k] [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [Algebra A C]
  [IsScalarTower k A B] [IsScalarTower k A C]

private lemma tmul_algebraMap_eq (a : A) :
    (algebraMap A B a) ⊗ₜ[A] (1 : C) = (1 : B) ⊗ₜ[A] (algebraMap A C a) := by
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]

private lemma part1 :
    ∃ ξ : B ⊗[k] C →ₐ[k] B ⊗[A] C,
      Function.Surjective ξ ∧ ∀ (b : B) (c : C), ξ (b ⊗ₜ[k] c) = b ⊗ₜ[A] c := by
  let fB : B →ₐ[k] B ⊗[A] C :=
    (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] C).restrictScalars k
  let fC : C →ₐ[k] B ⊗[A] C :=
    (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C).restrictScalars k
  have htmul : ∀ (b : B) (c : C),
      Algebra.TensorProduct.lift fB fC (fun _ _ => Commute.all _ _) (b ⊗ₜ[k] c) = b ⊗ₜ[A] c := by
    intro b c
    rw [Algebra.TensorProduct.lift_tmul]
    change (b ⊗ₜ[A] (1 : C)) * ((1 : B) ⊗ₜ[A] c) = b ⊗ₜ[A] c
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  refine ⟨Algebra.TensorProduct.lift fB fC (fun _ _ => Commute.all _ _), ?_, htmul⟩
  intro s
  induction s using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul b c => exact ⟨b ⊗ₜ[k] c, htmul b c⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩

private noncomputable def mkDeriv {M : Type u} [AddCommGroup M] [Module k M]
    [Module (B ⊗[A] C) M] [IsScalarTower k (B ⊗[A] C) M]
    (dB : B → M) (dC : C → M)
    (hdB0 : dB 0 = 0) (hdB1 : dB 1 = 0) (hdBk : ∀ r : k, dB (algebraMap k B r) = 0)
    (hdBadd : ∀ b₁ b₂, dB (b₁ + b₂) = dB b₁ + dB b₂)
    (hdBmul : ∀ b₁ b₂, dB (b₁ * b₂) = (b₁ ⊗ₜ[A] (1 : C)) • dB b₂ + (b₂ ⊗ₜ[A] (1 : C)) • dB b₁)
    (hdC0 : dC 0 = 0) (hdC1 : dC 1 = 0)
    (hdCadd : ∀ c₁ c₂, dC (c₁ + c₂) = dC c₁ + dC c₂)
    (hdCmul : ∀ c₁ c₂, dC (c₁ * c₂) = ((1 : B) ⊗ₜ[A] c₁) • dC c₂ + ((1 : B) ⊗ₜ[A] c₂) • dC c₁)
    (hagree : ∀ a : A, dB (algebraMap A B a) = dC (algebraMap A C a)) :
    { D' : Derivation k (B ⊗[A] C) M //
      ∀ (b : B) (c : C), D' (b ⊗ₜ[A] c) =
        (b ⊗ₜ[A] (1 : C)) • dC c + ((1 : B) ⊗ₜ[A] c) • dB b } := by
  let jB : B →+* Dual (B ⊗[A] C) M :=
    { toFun := fun b => ⟨b ⊗ₜ[A] (1 : C), dB b⟩
      map_one' := Dual.ext rfl hdB1
      map_mul' := fun b₁ b₂ => Dual.ext (by
        change (b₁ * b₂) ⊗ₜ[A] (1 : C) = (b₁ ⊗ₜ[A] (1 : C)) * (b₂ ⊗ₜ[A] (1 : C))
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]) (hdBmul b₁ b₂)
      map_zero' := Dual.ext (TensorProduct.zero_tmul _ _) hdB0
      map_add' := fun b₁ b₂ => Dual.ext (TensorProduct.add_tmul _ _ _) (hdBadd b₁ b₂) }
  let jC : C →+* Dual (B ⊗[A] C) M :=
    { toFun := fun c => ⟨(1 : B) ⊗ₜ[A] c, dC c⟩
      map_one' := Dual.ext rfl hdC1
      map_mul' := fun c₁ c₂ => Dual.ext (by
        change (1 : B) ⊗ₜ[A] (c₁ * c₂) = ((1 : B) ⊗ₜ[A] c₁) * ((1 : B) ⊗ₜ[A] c₂)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]) (hdCmul c₁ c₂)
      map_zero' := Dual.ext (TensorProduct.tmul_zero _ _) hdC0
      map_add' := fun c₁ c₂ => Dual.ext (TensorProduct.tmul_add _ _ _) (hdCadd c₁ c₂) }
  letI : Algebra A (Dual (B ⊗[A] C) M) := (jB.comp (algebraMap A B)).toAlgebra
  let jB_alg : B →ₐ[A] Dual (B ⊗[A] C) M := { jB with commutes' := fun _ => rfl }
  let jC_alg : C →ₐ[A] Dual (B ⊗[A] C) M :=
    { jC with
      commutes' := fun a => Dual.ext (tmul_algebraMap_eq A B C a).symm (hagree a).symm }
  let ψ : B ⊗[A] C →ₐ[A] Dual (B ⊗[A] C) M :=
    Algebra.TensorProduct.lift jB_alg jC_alg (fun _ _ => Commute.all _ _)
  have hψ_tmul : ∀ b c, ψ (b ⊗ₜ[A] c) = jB b * jC c := fun b c =>
    Algebra.TensorProduct.lift_tmul _ _ _ b c
  have hψ_fst : ∀ s : B ⊗[A] C, (ψ s).fst = s := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => rw [map_zero]; rfl
    | tmul b c =>
      rw [hψ_tmul]
      change (b ⊗ₜ[A] (1 : C)) * ((1 : B) ⊗ₜ[A] c) = b ⊗ₜ[A] c
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy =>
      rw [map_add]; exact congrArg₂ (· + ·) hx hy
  let D' : Derivation k (B ⊗[A] C) M :=
    { toFun := fun s => (ψ s).snd
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun r x => by
        simp only [RingHom.id_apply]
        have hr : ψ (algebraMap k (B ⊗[A] C) r) = ⟨algebraMap k (B ⊗[A] C) r, 0⟩ := by
          rw [IsScalarTower.algebraMap_apply k A (B ⊗[A] C), AlgHom.commutes]
          apply Dual.ext
          · rfl
          · change dB (algebraMap A B (algebraMap k A r)) = 0
            rw [← IsScalarTower.algebraMap_apply k A B]
            exact hdBk r
        rw [Algebra.smul_def, map_mul, hr]
        change algebraMap k (B ⊗[A] C) r • (ψ x).snd + (ψ x).fst • (0 : M) = r • (ψ x).snd
        rw [smul_zero, add_zero, algebraMap_smul]
      map_one_eq_zero' := by
        change (ψ 1).snd = 0
        rw [map_one]; rfl
      leibniz' := fun x y => by
        change (ψ (x * y)).snd = x • (ψ y).snd + y • (ψ x).snd
        rw [map_mul]
        change (ψ x).fst • (ψ y).snd + (ψ y).fst • (ψ x).snd = x • (ψ y).snd + y • (ψ x).snd
        rw [hψ_fst, hψ_fst] }
  refine ⟨D', fun b c => ?_⟩
  change (ψ (b ⊗ₜ[A] c)).snd = _
  rw [hψ_tmul]
  rfl

omit [Algebra k C] [IsScalarTower k A C] in
private lemma scalarTower_kBS : IsScalarTower k B (B ⊗[A] C) :=
  IsScalarTower.of_algebraMap_eq' (by
    ext r
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [IsScalarTower.algebraMap_apply k A (B ⊗[A] C),
      IsScalarTower.algebraMap_apply k A B]
    rfl)

private lemma scalarTower_kCS :
    letI : Algebra C (B ⊗[A] C) := Algebra.TensorProduct.rightAlgebra
    IsScalarTower k C (B ⊗[A] C) := by
  let : Algebra C (B ⊗[A] C) := Algebra.TensorProduct.rightAlgebra
  exact IsScalarTower.of_algebraMap_eq' (by
    ext r
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [IsScalarTower.algebraMap_apply k A (B ⊗[A] C),
      IsScalarTower.algebraMap_apply k A C]
    exact tmul_algebraMap_eq A B C (algebraMap k A r))

private noncomputable def phiB :
    (B ⊗[A] C) ⊗[B] Ω[B⁄k] →ₗ[B ⊗[A] C] Ω[(B ⊗[A] C)⁄k] :=
  haveI := scalarTower_kBS k A B C
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s =>
        { toFun := fun ω => s • KaehlerDifferential.map k k B (B ⊗[A] C) ω
          map_add' := fun x y => by simp [smul_add]
          map_smul' := fun b ω => by
            simp only [RingHom.id_apply, map_smul]
            rw [smul_comm] }
      map_add' := fun s₁ s₂ => by ext ω; simp [add_smul]
      map_smul' := fun s₁ s₂ => by ext ω; simp [mul_smul] }

private noncomputable def phiC :
    letI : Algebra C (B ⊗[A] C) := Algebra.TensorProduct.rightAlgebra
    (B ⊗[A] C) ⊗[C] Ω[C⁄k] →ₗ[B ⊗[A] C] Ω[(B ⊗[A] C)⁄k] :=
  letI : Algebra C (B ⊗[A] C) := Algebra.TensorProduct.rightAlgebra
  haveI := scalarTower_kCS k A B C
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s =>
        { toFun := fun ω => s • KaehlerDifferential.map k k C (B ⊗[A] C) ω
          map_add' := fun x y => by simp [smul_add]
          map_smul' := fun c ω => by
            simp only [RingHom.id_apply, map_smul]
            rw [smul_comm] }
      map_add' := fun s₁ s₂ => by ext ω; simp [add_smul]
      map_smul' := fun s₁ s₂ => by ext ω; simp [mul_smul] }

private lemma phiB_tmul (s : B ⊗[A] C) (b : B) :
    phiB k A B C (s ⊗ₜ[B] D k B b) = s • D k (B ⊗[A] C) (b ⊗ₜ[A] 1) := by
  have := scalarTower_kBS k A B C
  simp [phiB]

private lemma phiC_tmul (s : B ⊗[A] C) (c : C) :
    letI : Algebra C (B ⊗[A] C) := Algebra.TensorProduct.rightAlgebra
    phiC k A B C (s ⊗ₜ[C] D k C c) = s • D k (B ⊗[A] C) (1 ⊗ₜ[A] c) := by
  let : Algebra C (B ⊗[A] C) := Algebra.TensorProduct.rightAlgebra
  have := scalarTower_kCS k A B C
  simp [phiC]
  rfl

private lemma part2 :
    letI : Algebra C (B ⊗[A] C) := Algebra.TensorProduct.rightAlgebra
    ∃ e : ((((B ⊗[A] C) ⊗[B] Ω[B⁄k]) × ((B ⊗[A] C) ⊗[C] Ω[C⁄k])) ⧸ relations k A B C)
        ≃ₗ[B ⊗[A] C] Ω[(B ⊗[A] C)⁄k],
      (∀ (s : B ⊗[A] C) (b : B),
        e (Submodule.Quotient.mk (s ⊗ₜ[B] D k B b, 0)) = s • D k (B ⊗[A] C) (b ⊗ₜ[A] 1)) ∧
      (∀ (s : B ⊗[A] C) (c : C),
        e (Submodule.Quotient.mk (0, s ⊗ₜ[C] D k C c)) = s • D k (B ⊗[A] C) (1 ⊗ₜ[A] c)) := by
  let : Algebra C (B ⊗[A] C) := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower k B (B ⊗[A] C) := scalarTower_kBS k A B C
  have : IsScalarTower k C (B ⊗[A] C) := scalarTower_kCS k A B C
  let P := ((((B ⊗[A] C) ⊗[B] Ω[B⁄k]) × ((B ⊗[A] C) ⊗[C] Ω[C⁄k])) ⧸ relations k A B C)
  let toFun : P →ₗ[B ⊗[A] C] Ω[(B ⊗[A] C)⁄k] :=
    Submodule.liftQ (relations k A B C) ((phiB k A B C).coprod (phiC k A B C)) (by
      rw [relations, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coprod_apply, map_neg]
      rw [phiB_tmul, phiC_tmul, tmul_algebraMap_eq A B C a, add_neg_cancel])
  have htoB : ∀ s b, toFun (Submodule.Quotient.mk (s ⊗ₜ[B] D k B b, 0)) =
      s • D k (B ⊗[A] C) (b ⊗ₜ[A] 1) := fun s b => by
    change ((phiB k A B C).coprod (phiC k A B C)) (s ⊗ₜ[B] D k B b, 0) = _
    simp only [LinearMap.coprod_apply, map_zero, add_zero, phiB_tmul]
  have htoC : ∀ s c, toFun (Submodule.Quotient.mk (0, s ⊗ₜ[C] D k C c)) =
      s • D k (B ⊗[A] C) (1 ⊗ₜ[A] c) := fun s c => by
    change ((phiB k A B C).coprod (phiC k A B C)) (0, s ⊗ₜ[C] D k C c) = _
    simp only [LinearMap.coprod_apply, map_zero, zero_add, phiC_tmul]
  let mkB : B → P := fun b => Submodule.Quotient.mk ((1 : B ⊗[A] C) ⊗ₜ[B] D k B b, 0)
  let mkC : C → P := fun c => Submodule.Quotient.mk (0, (1 : B ⊗[A] C) ⊗ₜ[C] D k C c)
  have hdB0 : mkB 0 = 0 := by
    simp only [mkB, map_zero, TensorProduct.tmul_zero]; rfl
  have hdB1 : mkB 1 = 0 := by
    simp only [mkB, Derivation.map_one_eq_zero, TensorProduct.tmul_zero]; rfl
  have hdBk : ∀ r : k, mkB (algebraMap k B r) = 0 := fun r => by
    simp only [mkB, Derivation.map_algebraMap, TensorProduct.tmul_zero]; rfl
  have hdBadd : ∀ b₁ b₂, mkB (b₁ + b₂) = mkB b₁ + mkB b₂ := fun b₁ b₂ => by
    simp only [mkB, map_add, TensorProduct.tmul_add]
    rw [← Submodule.Quotient.mk_add]
    congr 1
  have hdBmul : ∀ b₁ b₂, mkB (b₁ * b₂) =
      (b₁ ⊗ₜ[A] (1 : C)) • mkB b₂ + (b₂ ⊗ₜ[A] (1 : C)) • mkB b₁ := fun b₁ b₂ => by
    simp only [mkB, Derivation.leibniz, TensorProduct.tmul_add]
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
    congr 1; ext
    · simp only [Prod.fst_add, Prod.smul_fst, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have h : ∀ (x : B) (ω : Ω[B⁄k]),
          (1 : B ⊗[A] C) ⊗ₜ[B] (x • ω) = (x ⊗ₜ[A] (1 : C)) ⊗ₜ[B] ω := fun x ω => by
        rw [← TensorProduct.smul_tmul]; congr 1; rw [Algebra.smul_def, mul_one]; rfl
      rw [h b₁, h b₂]
    · simp
  have hdC0 : mkC 0 = 0 := by
    simp only [mkC, map_zero, TensorProduct.tmul_zero]; rfl
  have hdC1 : mkC 1 = 0 := by
    simp only [mkC, Derivation.map_one_eq_zero, TensorProduct.tmul_zero]; rfl
  have hdCadd : ∀ c₁ c₂, mkC (c₁ + c₂) = mkC c₁ + mkC c₂ := fun c₁ c₂ => by
    simp only [mkC, map_add, TensorProduct.tmul_add]
    rw [← Submodule.Quotient.mk_add]
    congr 1
  have hdCmul : ∀ c₁ c₂, mkC (c₁ * c₂) =
      ((1 : B) ⊗ₜ[A] c₁) • mkC c₂ + ((1 : B) ⊗ₜ[A] c₂) • mkC c₁ := fun c₁ c₂ => by
    simp only [mkC, Derivation.leibniz, TensorProduct.tmul_add]
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
    congr 1; ext
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have h : ∀ (x : C) (ω : Ω[C⁄k]),
          (1 : B ⊗[A] C) ⊗ₜ[C] (x • ω) = ((1 : B) ⊗ₜ[A] x) ⊗ₜ[C] ω := fun x ω => by
        rw [← TensorProduct.smul_tmul]; congr 1; rw [Algebra.smul_def, mul_one]; rfl
      rw [h c₁, h c₂]
  have hagree : ∀ a : A, mkB (algebraMap A B a) = mkC (algebraMap A C a) := fun a => by
    rw [← sub_eq_zero]
    change Submodule.Quotient.mk ((1 : B ⊗[A] C) ⊗ₜ[B] D k B (algebraMap A B a), 0) -
      Submodule.Quotient.mk (0, (1 : B ⊗[A] C) ⊗ₜ[C] D k C (algebraMap A C a)) = 0
    rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    have hmem : ((1 : B ⊗[A] C) ⊗ₜ[B] D k B (algebraMap A B a),
        -((1 : B ⊗[A] C) ⊗ₜ[C] D k C (algebraMap A C a))) ∈ relations k A B C :=
      Submodule.subset_span ⟨a, rfl⟩
    convert hmem using 1
    ext <;> simp
  obtain ⟨dS, hdS⟩ := mkDeriv k A B C mkB mkC hdB0 hdB1 hdBk hdBadd hdBmul hdC0 hdC1 hdCadd hdCmul hagree
  let invFun : Ω[(B ⊗[A] C)⁄k] →ₗ[B ⊗[A] C] P := dS.liftKaehlerDifferential
  have hleft : ∀ p : P, invFun (toFun p) = p := by
    have hcomp : invFun.comp toFun = LinearMap.id := by
      apply Submodule.linearMap_qext
      let fL : ((B ⊗[A] C) ⊗[B] Ω[B⁄k]) × ((B ⊗[A] C) ⊗[C] Ω[C⁄k]) →ₗ[B ⊗[A] C] P :=
        (invFun.comp toFun).comp (relations k A B C).mkQ
      let fR : ((B ⊗[A] C) ⊗[B] Ω[B⁄k]) × ((B ⊗[A] C) ⊗[C] Ω[C⁄k]) →ₗ[B ⊗[A] C] P :=
        (relations k A B C).mkQ
      have h1 : fL.comp (LinearMap.inl (B ⊗[A] C) ((B ⊗[A] C) ⊗[B] Ω[B⁄k]) ((B ⊗[A] C) ⊗[C] Ω[C⁄k])) =
          fR.comp (LinearMap.inl (B ⊗[A] C) ((B ⊗[A] C) ⊗[B] Ω[B⁄k]) ((B ⊗[A] C) ⊗[C] Ω[C⁄k])) := by
        apply TensorProduct.AlgebraTensorModule.ext
        intro s ω
        have hs : s ⊗ₜ[B] ω = s • ((1 : B ⊗[A] C) ⊗ₜ[B] ω) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hs, map_smul, map_smul]
        congr 1
        let gL : Ω[B⁄k] →ₗ[B] P :=
          ((fL.comp (LinearMap.inl (B ⊗[A] C) _ _)).restrictScalars B).comp
            (TensorProduct.mk B (B ⊗[A] C) Ω[B⁄k] 1)
        let gR : Ω[B⁄k] →ₗ[B] P :=
          ((fR.comp (LinearMap.inl (B ⊗[A] C) _ _)).restrictScalars B).comp
            (TensorProduct.mk B (B ⊗[A] C) Ω[B⁄k] 1)
        change gL ω = gR ω
        have hg : gL = gR := by
          apply Derivation.liftKaehlerDifferential_unique
          ext b
          change invFun (toFun (Submodule.Quotient.mk ((1 : B ⊗[A] C) ⊗ₜ[B] D k B b, 0))) = mkB b
          rw [htoB, one_smul]
          dsimp only [invFun]
          rw [Derivation.liftKaehlerDifferential_comp_D, hdS, hdC1, smul_zero, zero_add]
          exact one_smul _ _
        exact LinearMap.congr_fun hg ω
      have h2 : fL.comp (LinearMap.inr (B ⊗[A] C) ((B ⊗[A] C) ⊗[B] Ω[B⁄k]) ((B ⊗[A] C) ⊗[C] Ω[C⁄k])) =
          fR.comp (LinearMap.inr (B ⊗[A] C) ((B ⊗[A] C) ⊗[B] Ω[B⁄k]) ((B ⊗[A] C) ⊗[C] Ω[C⁄k])) := by
        apply TensorProduct.AlgebraTensorModule.ext
        intro s ω
        have hs : s ⊗ₜ[C] ω = s • ((1 : B ⊗[A] C) ⊗ₜ[C] ω) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hs, map_smul, map_smul]
        congr 1
        let gL : Ω[C⁄k] →ₗ[C] P :=
          ((fL.comp (LinearMap.inr (B ⊗[A] C) _ _)).restrictScalars C).comp
            (TensorProduct.mk C (B ⊗[A] C) Ω[C⁄k] 1)
        let gR : Ω[C⁄k] →ₗ[C] P :=
          ((fR.comp (LinearMap.inr (B ⊗[A] C) _ _)).restrictScalars C).comp
            (TensorProduct.mk C (B ⊗[A] C) Ω[C⁄k] 1)
        change gL ω = gR ω
        have hg : gL = gR := by
          apply Derivation.liftKaehlerDifferential_unique
          ext c
          change invFun (toFun (Submodule.Quotient.mk (0, (1 : B ⊗[A] C) ⊗ₜ[C] D k C c))) = mkC c
          rw [htoC, one_smul]
          dsimp only [invFun]
          rw [Derivation.liftKaehlerDifferential_comp_D, hdS, hdB1, smul_zero, add_zero]
          exact one_smul _ _
        exact LinearMap.congr_fun hg ω
      apply LinearMap.ext
      rintro ⟨x, y⟩
      change fL (x, y) = fR (x, y)
      have hxy : (x, y) = LinearMap.inl (B ⊗[A] C) _ _ x + LinearMap.inr (B ⊗[A] C) _ _ y := by
        ext <;> simp
      rw [hxy, map_add, map_add]
      exact congrArg₂ (· + ·) (LinearMap.congr_fun h1 x) (LinearMap.congr_fun h2 y)
    intro p
    exact LinearMap.congr_fun hcomp p
  have hright : ∀ ω : Ω[(B ⊗[A] C)⁄k], toFun (invFun ω) = ω := by
    have hcomp : toFun.comp invFun = LinearMap.id := by
      apply Derivation.liftKaehlerDifferential_unique
      ext s
      change toFun (invFun (D k (B ⊗[A] C) s)) = D k (B ⊗[A] C) s
      dsimp only [invFun]
      rw [Derivation.liftKaehlerDifferential_comp_D]
      induction s using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul b c =>
        rw [hdS, map_add, map_smul, map_smul, htoC, htoB, one_smul, one_smul]
        have hbc : b ⊗ₜ[A] c = (b ⊗ₜ[A] (1 : C)) * ((1 : B) ⊗ₜ[A] c) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hbc, Derivation.leibniz]
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy, map_add]
    intro ω
    exact LinearMap.congr_fun hcomp ω
  exact ⟨{ toLinearMap := toFun, invFun := invFun, left_inv := hleft, right_inv := hright },
    htoB, htoC⟩

theorem w_main : ∀ (k A B C : Type u) [CommRing k] [CommRing A] [CommRing B]
    [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [Algebra A C]
    [IsScalarTower k A B] [IsScalarTower k A C]
    [Algebra.FiniteType k A] [Algebra.FiniteType k B] [Algebra.FiniteType k C],
    (∃ ξ : B ⊗[k] C →ₐ[k] B ⊗[A] C,
      Function.Surjective ξ ∧ ∀ (b : B) (c : C), ξ (b ⊗ₜ[k] c) = b ⊗ₜ[A] c) ∧
    letI : Algebra C (B ⊗[A] C) := Algebra.TensorProduct.rightAlgebra
    ∃ e : ((((B ⊗[A] C) ⊗[B] Ω[B⁄k]) × ((B ⊗[A] C) ⊗[C] Ω[C⁄k])) ⧸ relations k A B C)
        ≃ₗ[B ⊗[A] C] Ω[(B ⊗[A] C)⁄k],
      (∀ (s : B ⊗[A] C) (b : B),
        e (Submodule.Quotient.mk (s ⊗ₜ[B] D k B b, 0)) = s • D k (B ⊗[A] C) (b ⊗ₜ[A] 1)) ∧
      (∀ (s : B ⊗[A] C) (c : C),
        e (Submodule.Quotient.mk (0, s ⊗ₜ[C] D k C c)) = s • D k (B ⊗[A] C) (1 ⊗ₜ[A] c)) := by
  intro k A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨part1 k A B C, part2 k A B C⟩

end Proof296233

end OMA.S_mo_296233

theorem OMA.solution : type_of% @OMA.S_mo_296233.main := OMA.S_mo_296233.w_main

