import OMAStatements.S_mo_142599

open OMA.S_mo_142599
open scoped TensorProduct BigOperators

section

variable (k R S : Type) [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

private abbrev freeFP (T : Type) [CommRing T] [Algebra k T] (n : ℕ) : FP k T where
  carrier := Fin n → T
  addGroup := inferInstance
  rMod := inferInstance
  kMod := inferInstance
  scalarTower := inferInstance
  finitePresentation := inferInstance

private abbrev regularFP (T : Type) [CommRing T] [Algebra k T] : FP k T where
  carrier := T
  addGroup := inferInstance
  rMod := inferInstance
  kMod := inferInstance
  scalarTower := inferInstance
  finitePresentation := inferInstance

private abbrev freePair (n m : ℕ) : Pair k R S := (freeFP k R n, freeFP k S m)
private abbrev regularPair : Pair k R S := (regularFP k R, regularFP k S)

private theorem pure_scalar_action (X : Pair k R S) (r : R) (s : S)
    (x : X.1.carrier) (y : X.2.carrier) :
    (r ⊗ₜ[k] s : R ⊗[k] S) • (x ⊗ₜ[k] y : TProd k R S X) =
      (r • x) ⊗ₜ[k] (s • y) := by
  letI : Module S (X.1.carrier ⊗[k] X.2.carrier) :=
    rightMod k S X.1.carrier X.2.carrier
  letI : Module R (X.1.carrier ⊗[k] X.2.carrier) := TensorProduct.leftModule
  change r • (s • (x ⊗ₜ[k] y)) = _
  have hs : s • (x ⊗ₜ[k] y) = x ⊗ₜ[k] (s • y) := by
    change (TensorProduct.comm k X.1.carrier X.2.carrier).symm
      (s • (TensorProduct.comm k X.1.carrier X.2.carrier) (x ⊗ₜ[k] y)) = _
    simp only [TensorProduct.comm_tmul, TensorProduct.smul_tmul', TensorProduct.comm_symm_tmul]
  rw [hs, TensorProduct.smul_tmul']

private def actionAt {X : Pair k R S} (p : TProd k R S X) :
    (R ⊗[k] S) →+ TProd k R S X where
  toFun := fun z => z • p
  map_zero' := zero_smul _ _
  map_add' := fun x y => add_smul x y p

private def actionBy {X : Pair k R S} (z : R ⊗[k] S) :
    TProd k R S X →+ TProd k R S X where
  toFun := fun p => z • p
  map_zero' := smul_zero _
  map_add' := fun x y => smul_add z x y

private theorem regular_scalar_action (z : R ⊗[k] S)
    (q : TProd k R S (regularPair k R S)) :
    actionAt k R S (X := regularPair k R S) q z = (z * q : R ⊗[k] S) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul r s =>
    change actionBy k R S (X := regularPair k R S) (r ⊗ₜ[k] s) q = _
    induction q using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul u v =>
      exact (pure_scalar_action k R S (regularPair k R S) r s u v).trans
        (Algebra.TensorProduct.tmul_mul_tmul r u s v).symm

private theorem diagonal_tmul {X Y : Pair k R S}
    (a : X.1.carrier →ₗ[R] Y.1.carrier) (b : X.2.carrier →ₗ[S] Y.2.carrier)
    (x : X.1.carrier) (y : X.2.carrier) :
    Arrow.diagonal a b (x ⊗ₜ[k] y) = a x ⊗ₜ[k] b y := by
  change TensorProduct.map (a.restrictScalars k) (b.restrictScalars k) (x ⊗ₜ[k] y) = _
  simp

private def coordinate {n m : ℕ} (i : Fin n) (j : Fin m) :
    Arrow k R S (freePair k R S n m) (regularPair k R S) :=
  Arrow.diagonal (LinearMap.proj i) (LinearMap.proj j)

private def weightFromScalars {Q X : Pair k R S}
    (decode : TProd k R S Q →+ (R ⊗[k] S))
    (hdecode : ∀ z q, decode (actionAt k R S q z) = z * decode q)
    (p : TProd k R S X) : Arrow k R S Q X where
  toFun := fun q => decode q • p
  map_add' x y := by rw [map_add, add_smul]
  map_smul' z q := by
    change decode (actionAt k R S q z) • p = z • (decode q • p)
    rw [hdecode, mul_smul]

private def scalarWeight {X : Pair k R S} (p : TProd k R S X) :
    Arrow k R S (regularPair k R S) X :=
  weightFromScalars k R S (Q := regularPair k R S) (AddMonoidHom.id _)
    (regular_scalar_action k R S) p

private noncomputable def liftFromCoefficients {n m : ℕ} {X : Pair k R S}
    (p : Fin n → Fin m → TProd k R S X) :
    Arrow k R S (freePair k R S n m) X :=
  ∑ i, ∑ j, (scalarWeight k R S (p i j)).comp (coordinate k R S i j)

private theorem lift_tmul {n m : ℕ} {X : Pair k R S}
    (p : Fin n → Fin m → TProd k R S X) (r : Fin n → R) (s : Fin m → S) :
    liftFromCoefficients k R S p (r ⊗ₜ[k] s) =
      ∑ i, ∑ j, (r i ⊗ₜ[k] s j : R ⊗[k] S) • p i j := by
  simp only [liftFromCoefficients, LinearMap.sum_apply, LinearMap.comp_apply, coordinate,
    diagonal_tmul k R S, LinearMap.proj_apply, scalarWeight, weightFromScalars,
    LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.id_apply]

private theorem pi_decomposition {T : Type} [CommRing T] {n : ℕ} (r : Fin n → T) :
    (∑ i, r i • (Pi.single i (1 : T))) = r := by
  classical
  ext j
  simp [Pi.single_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_ite]

private theorem diagonal_surj {X Y : Pair k R S}
    (a : X.1.carrier →ₗ[R] Y.1.carrier) (b : X.2.carrier →ₗ[S] Y.2.carrier)
    (ha : Function.Surjective a) (hb : Function.Surjective b) :
    Function.Surjective (Arrow.diagonal a b) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul x y =>
    obtain ⟨u, rfl⟩ := ha x
    obtain ⟨v, rfl⟩ := hb y
    exact ⟨u ⊗ₜ[k] v, diagonal_tmul k R S a b u v⟩
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩

end

private theorem factor_cover (k R S : Type) [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    {X Y : Pair k R S} (f : Arrow k R S X Y) (hf : Function.Surjective f) :
    Good k R S f := by
  classical
  let _ : Module.FinitePresentation R Y.1.carrier := Y.1.finitePresentation
  let _ : Module.FinitePresentation S Y.2.carrier := Y.2.finitePresentation
  obtain ⟨n, α, hα⟩ := Module.Finite.exists_fin' R Y.1.carrier
  obtain ⟨m, β, hβ⟩ := Module.Finite.exists_fin' S Y.2.carrier
  let Z := freePair k R S n m
  let a : Z.1.carrier →ₗ[R] Y.1.carrier := α
  let b : Z.2.carrier →ₗ[S] Y.2.carrier := β
  have hA (r : Fin n → R) :
      (∑ i, r i • a (Pi.single i (1 : R))) = a r := by
    simp_rw [← map_smul]
    rw [← map_sum, pi_decomposition]
  have hB (s : Fin m → S) :
      (∑ j, s j • b (Pi.single j (1 : S))) = b s := by
    simp_rw [← map_smul]
    rw [← map_sum, pi_decomposition]
  choose p hp using fun i j => hf (a (Pi.single i (1 : R)) ⊗ₜ[k] b (Pi.single j (1 : S)))
  let g : Arrow k R S Z X := liftFromCoefficients k R S p
  have hfg : f.comp g = Arrow.diagonal a b := by
    apply DFunLike.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r s =>
      change f (liftFromCoefficients k R S p (r ⊗ₜ[k] s)) = Arrow.diagonal a b (r ⊗ₜ[k] s)
      rw [lift_tmul, diagonal_tmul k R S]
      simp only [map_sum, map_smul, hp]
      simp_rw [pure_scalar_action k R S Y]
      rw [← hA r, ← hB s, TensorProduct.sum_tmul]
      simp only [TensorProduct.tmul_sum]
  apply Good.cancel (g := g)
  rw [hfg]
  exact Good.diagonal a b (diagonal_surj k R S a b hα hβ)

theorem OMA.solution : type_of% @OMA.S_mo_142599.main := by
  intro k R S _ _ _ _ _ X Y f hf
  exact factor_cover k R S f hf
