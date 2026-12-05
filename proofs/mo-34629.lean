import OMAStatements.S_mo_34629
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.TensorProduct.Quotient

open OMA.S_mo_34629 Submodule Ideal Quotient TensorProduct

private noncomputable def quotSmulEquiv {A : Type*} [CommRing A] (I₁ I₂ : Ideal A) (m n : ℕ) :
    (A ⧸ (I₁ ^ m ⊔ I₂ ^ n)) ≃ₗ[A]
      ((A ⧸ I₂ ^ n) ⧸ (I₁ ^ m • ⊤ : Submodule A (A ⧸ I₂ ^ n))) := by
  let f : A →ₗ[A] (A ⧸ I₂ ^ n) ⧸ (I₁ ^ m • ⊤ : Submodule A (A ⧸ I₂ ^ n)) :=
    (Submodule.mkQ (I₁ ^ m • ⊤ : Submodule A (A ⧸ I₂ ^ n))).comp
      (Ideal.Quotient.mkₐ A (I₂ ^ n)).toLinearMap
  have hker : (I₁ ^ m ⊔ I₂ ^ n : Ideal A) ≤ LinearMap.ker f := by
    intro a ha
    simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rcases Submodule.mem_sup.mp ha with ⟨x, hx, y, hy, rfl⟩
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hy, add_zero]
    have hx1 : Ideal.Quotient.mk (I₂ ^ n) x = x • (1 : A ⧸ I₂ ^ n) := by
      simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    rw [hx1]
    exact Submodule.smul_mem_smul hx Submodule.mem_top
  refine LinearEquiv.ofBijective (Submodule.liftQ _ f hker) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.Quotient.mk_eq_zero, Submodule.liftQ_apply, f, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Submodule.mkQ_apply] at hq ⊢
    have hrange : Submodule.map (Ideal.Quotient.mkₐ A (I₂ ^ n)).toLinearMap ⊤ =
        (⊤ : Submodule A (A ⧸ I₂ ^ n)) := by
      rw [Submodule.map_top, LinearMap.range_eq_top]
      exact Ideal.Quotient.mk_surjective
    rw [← hrange, ← Submodule.map_smul'', Submodule.mem_map] at hq
    rcases hq with ⟨x, hx, hxa⟩
    have hsub : a - x ∈ I₂ ^ n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      rw [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk] at hxa
      rw [hxa, sub_self]
    have hx' : x ∈ I₁ ^ m := by simpa using hx
    rw [← add_sub_cancel x a]
    exact Submodule.add_mem_sup hx' hsub
  · intro z
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Submodule.Quotient.mk a, rfl⟩

private lemma quotSmulEquiv_mk {A : Type*} [CommRing A] (I₁ I₂ : Ideal A) (m n : ℕ) (a : A) :
    quotSmulEquiv I₁ I₂ m n (Ideal.Quotient.mk (I₁ ^ m ⊔ I₂ ^ n) a) =
      Submodule.Quotient.mk (Ideal.Quotient.mk (I₂ ^ n) a) :=
  rfl

private noncomputable def quotPowEquivCompletion {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I₁ I₂ : Ideal A) (n : ℕ) :
    (AdicCompletion I₁ A ⧸ (Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂) ^ n)
      ≃ₗ[AdicCompletion I₁ A] AdicCompletion I₁ (A ⧸ I₂ ^ n) := by
  let B := AdicCompletion I₁ A
  have h1 : (Ideal.map (algebraMap A B) I₂) ^ n = Ideal.map (algebraMap A B) (I₂ ^ n) :=
    (Ideal.map_pow (algebraMap A B) I₂ n).symm
  haveI : Module.Finite A (A ⧸ I₂ ^ n) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ A (I₂ ^ n)).toLinearMap
      Ideal.Quotient.mk_surjective
  let e1 : (B ⧸ (Ideal.map (algebraMap A B) I₂) ^ n) ≃ₗ[B]
      (B ⧸ Ideal.map (algebraMap A B) (I₂ ^ n)) :=
    (Ideal.quotientEquivAlgOfEq B h1).toLinearEquiv
  let e2 : (B ⧸ Ideal.map (algebraMap A B) (I₂ ^ n)) ≃ₗ[B] (B ⊗[A] (A ⧸ I₂ ^ n)) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (I₂ ^ n)).toLinearEquiv
  let e3 : (B ⊗[A] (A ⧸ I₂ ^ n)) ≃ₗ[B] AdicCompletion I₁ (A ⧸ I₂ ^ n) :=
    AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I₁ (A ⧸ I₂ ^ n)
  exact (e1.trans e2).trans e3

private lemma quotPowEquivCompletion_mk_val {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I₁ I₂ : Ideal A) (n m : ℕ) (b : AdicCompletion I₁ A) :
    AdicCompletion.eval I₁ (A ⧸ I₂ ^ n) m
      (quotPowEquivCompletion I₁ I₂ n
        (Ideal.Quotient.mk ((Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂) ^ n) b)) =
      quotSmulEquiv I₁ I₂ m n
        (Ideal.Quotient.factor (le_sup_left : I₁ ^ m ≤ I₁ ^ m ⊔ I₂ ^ n)
          (AdicCompletion.evalₐ I₁ m b)) := by
  have h1 : quotPowEquivCompletion I₁ I₂ n
      (Ideal.Quotient.mk ((Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂) ^ n) b) =
      b • AdicCompletion.of I₁ (A ⧸ I₂ ^ n) 1 := by
    simp [quotPowEquivCompletion, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
  rw [h1]
  change (b • AdicCompletion.of I₁ (A ⧸ I₂ ^ n) 1).val m = _
  rw [AdicCompletion.smul_eval, AdicCompletion.val_smul_eq_evalₐ_smul]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I₁ m b)
  rw [← ha, Ideal.Quotient.factor_mk, quotSmulEquiv_mk]
  rw [← AdicCompletion.evalₐ_of I₁ m a, ← AdicCompletion.val_smul_eq_evalₐ_smul]
  change (algebraMap A (AdicCompletion I₁ A) a • AdicCompletion.of I₁ (A ⧸ I₂ ^ n) 1).val m = _
  rw [algebraMap_smul, AdicCompletion.val_smul_apply]
  change a • Submodule.Quotient.mk (1 : A ⧸ I₂ ^ n) = _
  rw [← Submodule.Quotient.mk_smul, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]

private lemma evalₐ_transition {A : Type*} [CommRing A] (I : Ideal A) {m n : ℕ} (hle : m ≤ n)
    (c : AdicCompletion I A) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (AdicCompletion.evalₐ I n c) =
      AdicCompletion.evalₐ I m c := by
  induction c using AdicCompletion.induction_on with | h f =>
  simp only [AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk]
  rw [Ideal.Quotient.eq]
  have hf := f.property hle
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hf
  exact (I ^ m).neg_mem_iff.mp (by simpa [neg_sub] using hf)

private noncomputable def etaMap {A : Type*} [CommRing A] (I₁ I₂ : Ideal A) (n : ℕ) :
    AdicCompletion (I₁ + I₂) A →ₗ[A] AdicCompletion I₁ (A ⧸ I₂ ^ n) where
  toFun c :=
    { val := fun m =>
        quotSmulEquiv I₁ I₂ m n
          (Ideal.Quotient.factor (by rw [Ideal.add_eq_sup]; exact Ideal.sup_pow_add_le_pow_sup_pow)
            (AdicCompletion.evalₐ (I₁ + I₂) (m + n) c))
      property := fun {m₁ m₂} hle => by
        have h1 := evalₐ_transition (I₁ + I₂) (Nat.add_le_add_right hle n) c
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (I₁ + I₂) (m₂ + n) c)
        dsimp only
        rw [← h1, ← ha, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk,
          Ideal.Quotient.factor_mk, quotSmulEquiv_mk, quotSmulEquiv_mk]
        rfl }
  map_add' c₁ c₂ := by
    ext m
    change (quotSmulEquiv I₁ I₂ m n) _ =
      (quotSmulEquiv I₁ I₂ m n) _ + (quotSmulEquiv I₁ I₂ m n) _
    rw [map_add, map_add, map_add]
  map_smul' a c := by
    ext m
    change (quotSmulEquiv I₁ I₂ m n) _ = a • (quotSmulEquiv I₁ I₂ m n) _
    have hs : AdicCompletion.evalₐ (I₁ + I₂) (m + n) (a • c) =
        a • AdicCompletion.evalₐ (I₁ + I₂) (m + n) c := map_smul _ a c
    rw [hs, ← Ideal.Quotient.factorₐ_apply A, map_smul, Ideal.Quotient.factorₐ_apply, map_smul]

private lemma etaMap_eval {A : Type*} [CommRing A] (I₁ I₂ : Ideal A) (n m : ℕ)
    (c : AdicCompletion (I₁ + I₂) A) :
    AdicCompletion.eval I₁ (A ⧸ I₂ ^ n) m (etaMap I₁ I₂ n c) =
      quotSmulEquiv I₁ I₂ m n
        (Ideal.Quotient.factor (by rw [Ideal.add_eq_sup]; exact Ideal.sup_pow_add_le_pow_sup_pow)
          (AdicCompletion.evalₐ (I₁ + I₂) (m + n) c)) :=
  rfl

private noncomputable def phiLevel {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I₁ I₂ : Ideal A) (n : ℕ) :
    AdicCompletion (I₁ + I₂) A →ₐ[A]
      (AdicCompletion I₁ A ⧸ (Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂) ^ n) :=
  let B := AdicCompletion I₁ A
  let J := Ideal.map (algebraMap A B) I₂
  let f : AdicCompletion (I₁ + I₂) A →ₗ[A] B ⧸ J ^ n :=
    ((quotPowEquivCompletion I₁ I₂ n).symm.restrictScalars A).toLinearMap.comp (etaMap I₁ I₂ n)
  have hcompat : ∀ (c : AdicCompletion (I₁ + I₂) A) (b : B) (m : ℕ),
      f c = Ideal.Quotient.mk (J ^ n) b →
      Ideal.Quotient.factor (le_sup_left : I₁ ^ m ≤ I₁ ^ m ⊔ I₂ ^ n)
        (AdicCompletion.evalₐ I₁ m b) =
      Ideal.Quotient.factor (by rw [Ideal.add_eq_sup]; exact Ideal.sup_pow_add_le_pow_sup_pow)
        (AdicCompletion.evalₐ (I₁ + I₂) (m + n) c) := by
    intro c b m hcb
    apply (quotSmulEquiv I₁ I₂ m n).injective
    rw [← quotPowEquivCompletion_mk_val, ← hcb]
    have happly : quotPowEquivCompletion I₁ I₂ n (f c) = etaMap I₁ I₂ n c := by
      simp [f]
    rw [happly, etaMap_eval]
  { toFun := f
    map_zero' := f.map_zero
    map_add' := f.map_add
    map_one' := by
      apply (quotPowEquivCompletion I₁ I₂ n).injective
      ext m
      change AdicCompletion.eval I₁ (A ⧸ I₂ ^ n) m (quotPowEquivCompletion I₁ I₂ n (f 1)) =
        AdicCompletion.eval I₁ (A ⧸ I₂ ^ n) m
          (quotPowEquivCompletion I₁ I₂ n (Ideal.Quotient.mk (J ^ n) 1))
      rw [quotPowEquivCompletion_mk_val]
      have happly : quotPowEquivCompletion I₁ I₂ n (f 1) = etaMap I₁ I₂ n 1 := by simp [f]
      rw [happly, etaMap_eval]
      simp
    map_mul' c₁ c₂ := by
      obtain ⟨b₁, hb₁⟩ := Ideal.Quotient.mk_surjective (f c₁)
      obtain ⟨b₂, hb₂⟩ := Ideal.Quotient.mk_surjective (f c₂)
      apply (quotPowEquivCompletion I₁ I₂ n).injective
      ext m
      have hmul : f c₁ * f c₂ = Ideal.Quotient.mk (J ^ n) (b₁ * b₂) := by
        rw [← hb₁, ← hb₂, ← map_mul]
      change AdicCompletion.eval I₁ (A ⧸ I₂ ^ n) m
          (quotPowEquivCompletion I₁ I₂ n (f (c₁ * c₂))) =
        AdicCompletion.eval I₁ (A ⧸ I₂ ^ n) m (quotPowEquivCompletion I₁ I₂ n (f c₁ * f c₂))
      rw [hmul, quotPowEquivCompletion_mk_val]
      have happly : quotPowEquivCompletion I₁ I₂ n (f (c₁ * c₂)) = etaMap I₁ I₂ n (c₁ * c₂) := by
        simp [f]
      rw [happly, etaMap_eval]
      congr 1
      rw [map_mul, map_mul, map_mul, map_mul,
        hcompat c₁ b₁ m hb₁.symm, hcompat c₂ b₂ m hb₂.symm]
    commutes' a := by
      have ha : algebraMap A (AdicCompletion (I₁ + I₂) A) a =
          a • (1 : AdicCompletion (I₁ + I₂) A) := Algebra.algebraMap_eq_smul_one a
      have ha' : algebraMap A (B ⧸ J ^ n) a = a • (1 : B ⧸ J ^ n) :=
        Algebra.algebraMap_eq_smul_one a
      change f (algebraMap A _ a) = algebraMap A (B ⧸ J ^ n) a
      rw [ha, map_smul, ha']
      congr 1
      apply (quotPowEquivCompletion I₁ I₂ n).injective
      ext m
      change AdicCompletion.eval I₁ (A ⧸ I₂ ^ n) m (quotPowEquivCompletion I₁ I₂ n (f 1)) =
        AdicCompletion.eval I₁ (A ⧸ I₂ ^ n) m
          (quotPowEquivCompletion I₁ I₂ n (Ideal.Quotient.mk (J ^ n) 1))
      rw [quotPowEquivCompletion_mk_val]
      have happly : quotPowEquivCompletion I₁ I₂ n (f 1) = etaMap I₁ I₂ n 1 := by simp [f]
      rw [happly, etaMap_eval]
      simp }

private lemma phiLevel_eq_mk_iff {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I₁ I₂ : Ideal A) (n : ℕ) (c : AdicCompletion (I₁ + I₂) A) (b : AdicCompletion I₁ A) :
    phiLevel I₁ I₂ n c =
      Ideal.Quotient.mk ((Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂) ^ n) b ↔
      ∀ m, Ideal.Quotient.factor (le_sup_left : I₁ ^ m ≤ I₁ ^ m ⊔ I₂ ^ n)
          (AdicCompletion.evalₐ I₁ m b) =
        Ideal.Quotient.factor (by rw [Ideal.add_eq_sup]; exact Ideal.sup_pow_add_le_pow_sup_pow)
          (AdicCompletion.evalₐ (I₁ + I₂) (m + n) c) := by
  constructor
  · intro h m
    apply (quotSmulEquiv I₁ I₂ m n).injective
    rw [← quotPowEquivCompletion_mk_val, ← h]
    have happly : quotPowEquivCompletion I₁ I₂ n (phiLevel I₁ I₂ n c) = etaMap I₁ I₂ n c := by
      simp [phiLevel]
    rw [happly, etaMap_eval]
  · intro h
    apply (quotPowEquivCompletion I₁ I₂ n).injective
    ext m
    change AdicCompletion.eval I₁ (A ⧸ I₂ ^ n) m
        (quotPowEquivCompletion I₁ I₂ n (phiLevel I₁ I₂ n c)) =
      AdicCompletion.eval I₁ (A ⧸ I₂ ^ n) m
        (quotPowEquivCompletion I₁ I₂ n
          (Ideal.Quotient.mk ((Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂) ^ n) b))
    rw [quotPowEquivCompletion_mk_val]
    have happly : quotPowEquivCompletion I₁ I₂ n (phiLevel I₁ I₂ n c) = etaMap I₁ I₂ n c := by
      simp [phiLevel]
    rw [happly, etaMap_eval, h m]

private lemma phiLevel_compat {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I₁ I₂ : Ideal A) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hle)).comp
        ((phiLevel I₁ I₂ n).restrictScalars A) =
      (phiLevel I₁ I₂ m).restrictScalars A := by
  ext c
  simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', Ideal.Quotient.factorₐ_apply]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (phiLevel I₁ I₂ n c)
  rw [← hb, Ideal.Quotient.factor_mk, eq_comm, phiLevel_eq_mk_iff]
  have hb' := (phiLevel_eq_mk_iff I₁ I₂ n c b).mp hb.symm
  intro k
  have hsub : I₁ ^ k ⊔ I₂ ^ n ≤ I₁ ^ k ⊔ I₂ ^ m :=
    sup_le le_sup_left (le_trans (Ideal.pow_le_pow_right hle) le_sup_right)
  have hlhs : Ideal.Quotient.factor (le_sup_left : I₁ ^ k ≤ I₁ ^ k ⊔ I₂ ^ m)
      (AdicCompletion.evalₐ I₁ k b) =
      Ideal.Quotient.factor hsub
        (Ideal.Quotient.factor (le_sup_left : I₁ ^ k ≤ I₁ ^ k ⊔ I₂ ^ n)
          (AdicCompletion.evalₐ I₁ k b)) := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I₁ k b)
    rw [← ha]; rfl
  rw [hlhs, hb' k]
  have htrans := evalₐ_transition (I₁ + I₂) (Nat.add_le_add_left hle k) c
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (I₁ + I₂) (k + n) c)
  rw [← htrans, ← ha]
  rfl

private noncomputable def phiMap {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I₁ I₂ : Ideal A) :
    AdicCompletion (I₁ + I₂) A →ₐ[A]
      AdicCompletion (Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂) (AdicCompletion I₁ A) :=
  (AdicCompletion.liftAlgHom (Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂)
    (fun n => (phiLevel I₁ I₂ n).restrictScalars A) (phiLevel_compat I₁ I₂)).restrictScalars A

private noncomputable def psiLevel {A : Type*} [CommRing A] (I₁ I₂ : Ideal A) (k : ℕ) :
    AdicCompletion (Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂) (AdicCompletion I₁ A) →ₐ[A]
      (A ⧸ (I₁ + I₂) ^ k) :=
  let B := AdicCompletion I₁ A
  let J := Ideal.map (algebraMap A B) I₂
  let qk : B →ₐ[A] (A ⧸ (I₁ + I₂) ^ k) :=
    (Ideal.Quotient.factorₐ A (Ideal.pow_right_mono le_sup_left k)).comp
      (AdicCompletion.evalₐ I₁ k)
  have hker : ∀ b ∈ J ^ k, qk b = 0 := by
    intro b hb
    rw [← RingHom.mem_ker]
    change b ∈ RingHom.ker qk.toRingHom
    have hle : J ^ k ≤ RingHom.ker qk.toRingHom := by
      rw [show J ^ k = Ideal.map (algebraMap A B) (I₂ ^ k) from (Ideal.map_pow _ _ _).symm,
        Ideal.map_le_iff_le_comap]
      intro a ha
      simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        qk, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_right_mono le_sup_right k ha
    exact hle hb
  (Ideal.Quotient.liftₐ (J ^ k) qk hker).comp ((AdicCompletion.evalₐ J k).restrictScalars A)

private lemma psiLevel_mk {A : Type*} [CommRing A] (I₁ I₂ : Ideal A) (k : ℕ)
    (x : AdicCompletion (Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂) (AdicCompletion I₁ A))
    (b : AdicCompletion I₁ A)
    (hb : AdicCompletion.evalₐ (Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂) k x =
      Ideal.Quotient.mk ((Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂) ^ k) b) :
    psiLevel I₁ I₂ k x =
      Ideal.Quotient.factor (Ideal.pow_right_mono le_sup_left k) (AdicCompletion.evalₐ I₁ k b) := by
  simp only [psiLevel, AlgHom.comp_apply, AlgHom.coe_restrictScalars', hb]
  rfl

private lemma psiLevel_compat {A : Type*} [CommRing A] (I₁ I₂ : Ideal A) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hle)).comp (psiLevel I₁ I₂ n) =
      psiLevel I₁ I₂ m := by
  ext x
  simp only [AlgHom.comp_apply, Ideal.Quotient.factorₐ_apply]
  have htr := evalₐ_transition (Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂) hle x
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂) n x)
  rw [psiLevel_mk I₁ I₂ n x b hb.symm]
  rw [psiLevel_mk I₁ I₂ m x b (by rw [← htr, ← hb, Ideal.Quotient.factor_mk])]
  have htr1 := evalₐ_transition I₁ hle b
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I₁ n b)
  rw [← htr1, ← ha]
  rfl

private noncomputable def psiMap {A : Type*} [CommRing A] (I₁ I₂ : Ideal A) :
    AdicCompletion (Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂) (AdicCompletion I₁ A) →ₐ[A]
      AdicCompletion (I₁ + I₂) A :=
  AdicCompletion.liftAlgHom (I₁ + I₂) (psiLevel I₁ I₂) (psiLevel_compat I₁ I₂)

private noncomputable def twoIdealEquiv {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I₁ I₂ : Ideal A) :
    AdicCompletion (Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂) (AdicCompletion I₁ A) ≃ₐ[A]
      AdicCompletion (I₁ + I₂) A :=
  AlgEquiv.ofAlgHom (psiMap I₁ I₂) (phiMap I₁ I₂)
    (AlgHom.ext fun c => AdicCompletion.ext_evalₐ fun k => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [psiMap, AdicCompletion.evalₐ_liftAlgHom _ _ (psiLevel_compat I₁ I₂)]
      have heval : AdicCompletion.evalₐ (Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂) k
          (phiMap I₁ I₂ c) = phiLevel I₁ I₂ k c := by
        rw [phiMap, AlgHom.coe_restrictScalars',
          AdicCompletion.evalₐ_liftAlgHom _ _ (phiLevel_compat I₁ I₂)]
        rfl
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (phiLevel I₁ I₂ k c)
      rw [psiLevel_mk I₁ I₂ k (phiMap I₁ I₂ c) b (heval.trans hb.symm)]
      have hkb := (phiLevel_eq_mk_iff I₁ I₂ k c b).mp hb.symm k
      have hle : I₁ ^ k ⊔ I₂ ^ k ≤ (I₁ + I₂) ^ k := by
        rw [Ideal.add_eq_sup]
        exact sup_le (Ideal.pow_right_mono le_sup_left k) (Ideal.pow_right_mono le_sup_right k)
      have hlhs : Ideal.Quotient.factor (Ideal.pow_right_mono le_sup_left k)
          (AdicCompletion.evalₐ I₁ k b) =
          Ideal.Quotient.factor hle
            (Ideal.Quotient.factor (le_sup_left : I₁ ^ k ≤ I₁ ^ k ⊔ I₂ ^ k)
              (AdicCompletion.evalₐ I₁ k b)) := by
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I₁ k b)
        rw [← ha]; rfl
      rw [hlhs, hkb]
      have htr := evalₐ_transition (I₁ + I₂) (Nat.le_add_right k k) c
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (I₁ + I₂) (k + k) c)
      rw [← htr, ← ha]
      rfl)
    (AlgHom.ext fun y => AdicCompletion.ext_evalₐ fun n => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [phiMap, AlgHom.coe_restrictScalars',
        AdicCompletion.evalₐ_liftAlgHom _ _ (phiLevel_compat I₁ I₂)]
      simp only [AlgHom.coe_restrictScalars']
      let J := Ideal.map (algebraMap A (AdicCompletion I₁ A)) I₂
      obtain ⟨b0, hb0⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n y)
      rw [← hb0, phiLevel_eq_mk_iff]
      intro m
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J (m + n) y)
      have hbn : Ideal.Quotient.mk (J ^ n) b = Ideal.Quotient.mk (J ^ n) b0 := by
        rw [hb0, ← evalₐ_transition J (Nat.le_add_left n m) y, ← hb, Ideal.Quotient.factor_mk]
      have heval_b0 : Ideal.Quotient.factor (le_sup_left : I₁ ^ m ≤ I₁ ^ m ⊔ I₂ ^ n)
          (AdicCompletion.evalₐ I₁ m b0) =
          Ideal.Quotient.factor (le_sup_left : I₁ ^ m ≤ I₁ ^ m ⊔ I₂ ^ n)
            (AdicCompletion.evalₐ I₁ m b) := by
        apply (quotSmulEquiv I₁ I₂ m n).injective
        rw [← quotPowEquivCompletion_mk_val, ← quotPowEquivCompletion_mk_val, hbn]
      rw [heval_b0]
      rw [psiMap, AdicCompletion.evalₐ_liftAlgHom _ _ (psiLevel_compat I₁ I₂)]
      rw [psiLevel_mk I₁ I₂ (m + n) y b hb.symm]
      have htr := evalₐ_transition I₁ (Nat.le_add_right m n) b
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I₁ (m + n) b)
      rw [← htr, ← ha]
      rfl)

private lemma map_algebraMap_pow_eq {A R₁ R₂ : Type*} [CommRing A] [CommRing R₁] [CommRing R₂]
    [Algebra A R₁] [Algebra A R₂] (e : R₁ ≃ₐ[A] R₂) (I : Ideal A) (n : ℕ) :
    (Ideal.map (algebraMap A R₂) I) ^ n =
      ((Ideal.map (algebraMap A R₁) I) ^ n).map (e : R₁ →+* R₂) := by
  rw [← Ideal.map_pow, ← Ideal.map_pow, Ideal.map_map]
  congr 1
  ext a
  exact (e.commutes a).symm

private lemma adicCompletionCongr_compat {A R₁ R₂ : Type*} [CommRing A] [CommRing R₁]
    [CommRing R₂] [Algebra A R₁] [Algebra A R₂] (e : R₁ ≃ₐ[A] R₂) (I : Ideal A)
    {m n : ℕ} (hle : m ≤ n) :
    let J₁ := Ideal.map (algebraMap A R₁) I
    let J₂ := Ideal.map (algebraMap A R₂) I
    (Ideal.Quotient.factorPow J₂ hle).comp
        (((Ideal.quotientEquivAlg (J₁ ^ n) (J₂ ^ n) e
            (map_algebraMap_pow_eq e I n)).toRingEquiv.toRingHom).comp
          (AdicCompletion.evalₐ J₁ n).toRingHom) =
      ((Ideal.quotientEquivAlg (J₁ ^ m) (J₂ ^ m) e
          (map_algebraMap_pow_eq e I m)).toRingEquiv.toRingHom).comp
        (AdicCompletion.evalₐ J₁ m).toRingHom := by
  ext x
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  let J₁ := Ideal.map (algebraMap A R₁) I
  have htr := evalₐ_transition J₁ hle x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J₁ n x)
  rw [← htr, ← hr, Ideal.Quotient.factor_mk]
  rfl

private noncomputable def adicCompletionCongrHom {A R₁ R₂ : Type*} [CommRing A] [CommRing R₁]
    [CommRing R₂] [Algebra A R₁] [Algebra A R₂] (e : R₁ ≃ₐ[A] R₂) (I : Ideal A) :
    AdicCompletion (Ideal.map (algebraMap A R₁) I) R₁ →ₐ[A]
      AdicCompletion (Ideal.map (algebraMap A R₂) I) R₂ :=
  let f : AdicCompletion (Ideal.map (algebraMap A R₁) I) R₁ →+*
      AdicCompletion (Ideal.map (algebraMap A R₂) I) R₂ :=
    AdicCompletion.liftRingHom (Ideal.map (algebraMap A R₂) I)
      (fun n => ((Ideal.quotientEquivAlg ((Ideal.map (algebraMap A R₁) I) ^ n)
          ((Ideal.map (algebraMap A R₂) I) ^ n) e
          (map_algebraMap_pow_eq e I n)).toRingEquiv.toRingHom).comp
        (AdicCompletion.evalₐ (Ideal.map (algebraMap A R₁) I) n).toRingHom)
      (adicCompletionCongr_compat e I)
  { __ := f
    commutes' := fun a => AdicCompletion.ext_evalₐ fun n => by
      change AdicCompletion.evalₐ (Ideal.map (algebraMap A R₂) I) n
          (f (algebraMap A _ a)) = _
      rw [AdicCompletion.evalₐ_liftRingHom]
      simp [AdicCompletion.algebraMap_apply] }

private lemma evalₐ_adicCompletionCongrHom {A R₁ R₂ : Type*} [CommRing A] [CommRing R₁]
    [CommRing R₂] [Algebra A R₁] [Algebra A R₂] (e : R₁ ≃ₐ[A] R₂) (I : Ideal A) (n : ℕ)
    (x : AdicCompletion (Ideal.map (algebraMap A R₁) I) R₁) :
    AdicCompletion.evalₐ (Ideal.map (algebraMap A R₂) I) n (adicCompletionCongrHom e I x) =
      Ideal.quotientEquivAlg ((Ideal.map (algebraMap A R₁) I) ^ n)
        ((Ideal.map (algebraMap A R₂) I) ^ n) e (map_algebraMap_pow_eq e I n)
        (AdicCompletion.evalₐ (Ideal.map (algebraMap A R₁) I) n x) :=
  AdicCompletion.evalₐ_liftRingHom _ _ (adicCompletionCongr_compat e I) n x

private noncomputable def adicCompletionCongr {A R₁ R₂ : Type*} [CommRing A] [CommRing R₁]
    [CommRing R₂] [Algebra A R₁] [Algebra A R₂] (e : R₁ ≃ₐ[A] R₂) (I : Ideal A) :
    AdicCompletion (Ideal.map (algebraMap A R₁) I) R₁ ≃ₐ[A]
      AdicCompletion (Ideal.map (algebraMap A R₂) I) R₂ :=
  AlgEquiv.ofAlgHom (adicCompletionCongrHom e I) (adicCompletionCongrHom e.symm I)
    (AlgHom.ext fun x => AdicCompletion.ext_evalₐ fun n => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, evalₐ_adicCompletionCongrHom]
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
        (AdicCompletion.evalₐ (Ideal.map (algebraMap A R₂) I) n x)
      rw [← hr]
      simp)
    (AlgHom.ext fun x => AdicCompletion.ext_evalₐ fun n => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, evalₐ_adicCompletionCongrHom]
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
        (AdicCompletion.evalₐ (Ideal.map (algebraMap A R₁) I) n x)
      rw [← hr]
      simp)

private lemma iterCompletion_equiv_sum {A : Type*} [CommRing A] [IsNoetherianRing A]
    (l : List (Ideal A)) :
    Nonempty ((iterCompletion A l).carrier ≃ₐ[A] AdicCompletion l.sum A) := by
  induction l using List.reverseRecOn with
  | nil =>
    exact ⟨AdicCompletion.ofAlgEquiv (⊥ : Ideal A)⟩
  | append_singleton l I ih =>
    rcases ih with ⟨e⟩
    have hfold : iterCompletion A (l ++ [I]) = stepCompletion (iterCompletion A l) I := by
      simp [iterCompletion]
    have hsum : (l ++ [I]).sum = l.sum + I := by simp
    rw [hfold, hsum]
    exact ⟨(adicCompletionCongr e I).trans (twoIdealEquiv l.sum I)⟩

theorem OMA.solution : type_of% @OMA.S_mo_34629.main := by
  intro A _ _
  refine ⟨fun I₁ I₂ => ?_, fun l => iterCompletion_equiv_sum l, fun {l₁ l₂} hperm => ?_⟩
  · refine ⟨⟨twoIdealEquiv I₁ I₂⟩, ?_⟩
    have e12 := twoIdealEquiv I₁ I₂
    rw [add_comm] at e12
    exact ⟨e12.trans (twoIdealEquiv I₂ I₁).symm⟩
  · obtain ⟨e₁⟩ := iterCompletion_equiv_sum l₁
    obtain ⟨e₂⟩ := iterCompletion_equiv_sum l₂
    have hsum : l₁.sum = l₂.sum := hperm.sum_eq
    exact ⟨e₁.trans (by rw [hsum]; exact e₂.symm)⟩
