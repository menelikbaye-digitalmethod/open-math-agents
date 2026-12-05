import OMAStatements.S_mo_64939

/-!
# Integral matrices of prime order

We use the cyclotomic case of the Latimer–MacDuffee correspondence. An integral
left eigenvector identifies the matrix lattice with an ideal of the cyclotomic
integers. Changing the integral basis corresponds to replacing that ideal by
an isomorphic ideal, which preserves precisely its ideal class.
-/

open Matrix Polynomial NumberField IsCyclotomicExtension
open scoped Matrix nonZeroDivisors NumberField

namespace IntegralMatrixClassification

noncomputable section

abbrev Idx (p : ℕ) := Fin (p - 1)
abbrev V (p : ℕ) := Idx p → ℤ
abbrev GLZ (p : ℕ) := Matrix.GeneralLinearGroup (Idx p) ℤ
abbrev K (p : ℕ) : Type := CyclotomicField p ℚ
abbrev R (p : ℕ) := 𝓞 (K p)

variable {p : ℕ} [hp : Fact p.Prime]

instance cyclotomicInstance : IsCyclotomicExtension {p} ℚ (K p) := by
  convert! CyclotomicField.isCyclotomicExtension p ℚ using 1

def root (p : ℕ) [Fact p.Prime] : R p := (zeta_spec p ℚ (K p)).toInteger

theorem root_primitive : IsPrimitiveRoot (root p) p :=
  (zeta_spec p ℚ (K p)).toInteger_isPrimitiveRoot

theorem root_generates : Algebra.adjoin ℤ ({root p} : Set (R p)) = ⊤ :=
  IsCyclotomicExtension.Rat.adjoin_singleton_eq_top (zeta_spec p ℚ (K p))

def idealBasis (I : (Ideal (R p))⁰) : Module.Basis (Idx p) ℤ (I : Ideal (R p)) :=
  let pb := (zeta_spec p ℚ (K p)).integralPowerBasis
  let b := pb.basis.reindex (finCongr (show pb.dim = p - 1 by
    simp [pb, Nat.totient_prime hp.out]))
  Ideal.selfBasis b I.1 (nonZeroDivisors.coe_ne_zero I)

def action (p : ℕ) : GLZ p ≃* (V p ≃ₗ[ℤ] V p) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

omit hp in
@[simp] theorem action_apply (A : GLZ p) (v : V p) : action p A v = A.val *ᵥ v := rfl

/-- A lattice on which the matrix acts as multiplication by the chosen root. -/
def Models (A : GLZ p) (I : (Ideal (R p))⁰) : Prop :=
  ∃ e : V p ≃ₗ[ℤ] (I : Ideal (R p)), ∀ v, e (action p A v) = root p • e v

theorem charpoly_eq (A : GLZ p) (h : orderOf A = p) :
    A.val.charpoly = cyclotomic p ℤ := by
  let f := (Int.castRingHom ℚ).mapMatrix (m := Idx p)
  let M := f A.val
  have mpow : M ^ p = 1 := by
    have hA : A ^ p = 1 := by simpa only [h] using pow_orderOf_eq_one A
    change (f A.val) ^ p = 1
    rw [← map_pow]
    simpa using congrArg f (congrArg Units.val hA)
  have mne : M ≠ 1 := by
    intro he
    have hf : Function.Injective f := by
      intro X Y hxy
      ext i j
      exact Int.cast_injective (α := ℚ) (congrArg (fun T : Matrix _ _ ℚ => T i j) hxy)
    have ha : A = 1 := Units.ext (hf (he.trans (map_one f).symm))
    exact hp.out.ne_one (by simpa [ha] using h.symm)
  have hd : minpoly ℚ M ∣ cyclotomic p ℚ * (X - 1) := by
    rw [cyclotomic_prime_mul_X_sub_one]
    exact minpoly.dvd ℚ M (by simp [mpow])
  have hc : cyclotomic p ℚ ∣ minpoly ℚ M := by
    rcases (cyclotomic.irreducible_rat hp.out.pos).isCoprime_or_dvd (minpoly ℚ M) with hc | hc
    · have hh := minpoly.dvd_iff.mp (hc.symm.dvd_of_dvd_mul_left hd)
      exact (mne (by simpa [sub_eq_zero] using hh)).elim
    · exact hc
  have heq := eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic p ℚ) M.charpoly_monic
    (hc.trans M.minpoly_dvd_charpoly) (by simp [natDegree_cyclotomic, Nat.totient_prime hp.out, Idx])
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_cyclotomic, ← Matrix.charpoly_map]
  exact heq

theorem root_induction {P : R p → Prop} (hz : P (root p))
    (hZ : ∀ k : ℤ, P (k : R p)) (ha : ∀ x y, P x → P y → P (x + y))
    (hm : ∀ x y, P x → P y → P (x * y)) (x : R p) : P x := by
  have hx : x ∈ Algebra.adjoin ℤ ({root p} : Set (R p)) := by rw [root_generates]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy => simpa [Set.mem_singleton_iff.mp hy] using hz
  | algebraMap k => exact hZ k
  | add x y _ _ hx hy => exact ha x y hx hy
  | mul x y _ _ hx hy => exact hm x y hx hy

/-- An integral left eigenvector gives a nonzero equivariant functional. -/
theorem eigenfunctional (A : GLZ p) (hA : orderOf A = p) :
    ∃ L : V p →ₗ[ℤ] R p, L ≠ 0 ∧ ∀ x, L (action p A x) = root p * L x := by
  classical
  let f := Int.castRingHom (R p)
  let M := A.val.map f
  let z := root p
  have hdet : (Matrix.scalar (Idx p) z - M).det = 0 := by
    rw [← Matrix.eval_charpoly]
    simpa [M, Matrix.charpoly_map, charpoly_eq A hA, map_cyclotomic, z] using
      (root_primitive (p := p)).isRoot_cyclotomic hp.out.pos
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hrow : w ᵥ* M = z • w := by
    have he := sub_eq_zero.mp ((Matrix.vecMul_sub _ _ _).symm.trans hw0)
    apply _root_.funext
    intro i
    simpa [Matrix.scalar, Matrix.vecMul_diagonal, mul_comm] using congrFun he.symm i
  let L := Fintype.linearCombination ℤ w
  have hL (x : V p) : L x = w ⬝ᵥ (f ∘ x) := by
    simp [L, dotProduct, Fintype.linearCombination_apply, f, zsmul_eq_mul,
      mul_comm]
  refine ⟨L, ?_, fun x => ?_⟩
  · intro hz
    apply hw
    ext i
    have h := DFunLike.congr_fun hz (Pi.single i 1)
    simpa [L, Fintype.linearCombination_apply_single] using h
  · rw [hL, hL, action_apply]
    have hmap : f ∘ (A.val *ᵥ x) = M *ᵥ (f ∘ x) := _root_.funext (fun i => f.map_mulVec A.val x i)
    rw [hmap, Matrix.dotProduct_mulVec, hrow, smul_dotProduct, smul_eq_mul]

/-- The image of the functional is a nonzero ideal, since the root generates the
ring. As a surjection between free lattices of equal rank it is an isomorphism. -/
theorem exists_model (A : GLZ p) (hA : orderOf A = p) :
    ∃ I, Models A I := by
  classical
  obtain ⟨L, hL, hact⟩ := eigenfunctional A hA
  let U := LinearMap.range L
  have stable (a : R p) : ∀ y ∈ U, a * y ∈ U := by
    apply root_induction (P := fun a => ∀ y ∈ U, a * y ∈ U)
    · rintro _ ⟨x, rfl⟩
      exact ⟨action p A x, hact x⟩
    · intro k y hy
      simpa [zsmul_eq_mul] using U.smul_mem k hy
    · intro a b ha hb y hy
      rw [add_mul]
      exact U.add_mem (ha y hy) (hb y hy)
    · intro a b ha hb y hy
      rw [mul_assoc]
      exact ha _ (hb y hy)
  let I : Ideal (R p) :=
    { carrier := U
      zero_mem' := U.zero_mem
      add_mem' := U.add_mem
      smul_mem' := stable }
  have hI : I ≠ 0 := by
    intro he
    apply hL
    apply LinearMap.ext
    intro x
    have hx : L x ∈ I := ⟨x, rfl⟩
    simpa [he] using hx
  let J : (Ideal (R p))⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
  let g : V p →ₗ[ℤ] I := L.codRestrict (I.restrictScalars ℤ) (fun x => ⟨x, rfl⟩)
  have hg : Function.Surjective g := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hi : Function.Injective g := OrzechProperty.injective_of_surjective_of_injective
    (idealBasis J).equivFun.symm.toLinearMap g (idealBasis J).equivFun.symm.injective hg
  exact ⟨J, LinearEquiv.ofBijective g ⟨hi, hg⟩, fun x => Subtype.ext (hact x)⟩

section IdealIsomorphism

variable {S : Type*} [CommRing S]

def scaleIdeal [IsDomain S] (I : Ideal S) (a : S) (ha : a ≠ 0) :
    I ≃ₗ[S] (Ideal.span {a} * I : Ideal S) := by
  let f : I →ₗ[S] (Ideal.span {a} * I : Ideal S) :=
    { toFun := fun x => ⟨a * x, Ideal.mem_span_singleton_mul.mpr ⟨x, x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (mul_add a x y)
      map_smul' := fun c x => Subtype.ext (mul_left_comm a c x) }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    exact Subtype.ext (mul_left_cancel₀ ha (congrArg Subtype.val h))
  · rintro ⟨b, hb⟩
    obtain ⟨x, hx, rfl⟩ := Ideal.mem_span_singleton_mul.mp hb
    exact ⟨⟨x, hx⟩, rfl⟩

theorem class_eq_iff_iso [IsDedekindDomain S] (I J : (Ideal S)⁰) :
    ClassGroup.mk0 I = ClassGroup.mk0 J ↔ Nonempty (I.val ≃ₗ[S] J.val) := by
  rw [ClassGroup.mk0_eq_mk0_iff]
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨(scaleIdeal I.val a ha).trans
      ((LinearEquiv.ofEq _ _ h).trans (scaleIdeal J.val b hb).symm)⟩
  · rintro ⟨e⟩
    obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (nonZeroDivisors.coe_ne_zero I)
    let u : I.val := ⟨a, haI⟩
    have hne : (e u : S) ≠ 0 := by
      intro he
      apply ha
      exact congrArg Subtype.val (e.map_eq_zero_iff.mp (Subtype.ext he))
    refine ⟨e u, a, hne, ha, (Ideal.span_singleton_mul_eq_span_singleton_mul _ _).mpr ?_⟩
    have swap (v : I.val) : (e u : S) * v = a * (e v : S) := by
      have h : (v : S) • u = a • v := Subtype.ext (mul_comm _ _)
      simpa only [map_smul, Submodule.coe_smul_of_tower, smul_eq_mul, mul_comm (v : S)] using
        congrArg Subtype.val (congrArg e h)
    constructor
    · intro v hv
      exact ⟨e ⟨v,hv⟩, (e ⟨v,hv⟩).2, swap ⟨v,hv⟩⟩
    · intro w hw
      obtain ⟨v, hv⟩ := e.surjective (⟨w,hw⟩ : J.val)
      exact ⟨v, v.2, by simpa [hv] using swap v⟩

end IdealIsomorphism

omit hp in
theorem conj_iff_intertwiner (A B : GLZ p) :
    IsConj A B ↔ ∃ d : V p ≃ₗ[ℤ] V p, ∀ x,
      d (action p A x) = action p B (d x) := by
  rw [isConj_iff]
  simp only [mul_inv_eq_iff_eq_mul]
  constructor
  · rintro ⟨C, h⟩
    refine ⟨action p C, fun x => ?_⟩
    have H := congrArg (action p) h
    rw [map_mul, map_mul] at H
    exact DFunLike.congr_fun H x
  · rintro ⟨d, h⟩
    refine ⟨(action p).symm d, (action p).injective ?_⟩
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact LinearEquiv.ext h

theorem models_conj_iff {A B : GLZ p} {I J : (Ideal (R p))⁰}
    (hI : Models A I) (hJ : Models B J) :
    IsConj A B ↔ ClassGroup.mk0 I = ClassGroup.mk0 J := by
  obtain ⟨e, he⟩ := hI
  obtain ⟨f, hf⟩ := hJ
  rw [conj_iff_intertwiner, class_eq_iff_iso]
  constructor
  · rintro ⟨d, hd⟩
    let g := e.symm.trans (d.trans f)
    have hz (x : I.val) : g (root p • x) = root p • g x := by
      obtain ⟨v, rfl⟩ := e.surjective x
      simp only [g, LinearEquiv.trans_apply, ← he, LinearEquiv.symm_apply_apply, hd, hf]
    have hs (a : R p) : ∀ x, g (a • x) = a • g x := by
      apply root_induction (P := fun a => ∀ x, g (a • x) = a • g x)
      · exact hz
      · intro k x
        simp only [Int.cast_smul_eq_zsmul, map_zsmul]
      · intro a b ha hb x
        simp only [add_smul, map_add, ha, hb]
      · intro a b ha hb x
        simp only [mul_smul, ha, hb]
    exact ⟨{ g.toAddEquiv with map_smul' := hs }⟩
  · rintro ⟨g⟩
    let d := e.trans ((g.restrictScalars ℤ).trans f.symm)
    refine ⟨d, fun v => f.injective ?_⟩
    simp only [d, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hf, he,
      LinearEquiv.restrictScalars_apply, map_smul]

theorem model_order {A : GLZ p} {I : (Ideal (R p))⁰} (hI : Models A I) :
    orderOf A = p := by
  obtain ⟨e, he⟩ := hI
  have hpow (n : ℕ) (x : V p) : e (action p (A ^ n) x) = root p ^ n • e x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, map_mul, LinearEquiv.mul_apply, ih, he, ← mul_smul, pow_succ]
  apply orderOf_eq_prime
  · apply (action p).injective
    ext1 x
    apply e.injective
    rw [map_one]
    change e (action p (A ^ p) x) = e x
    simpa only [root_primitive.pow_eq_one, one_smul] using hpow p x
  · intro hA
    obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (nonZeroDivisors.coe_ne_zero I)
    obtain ⟨v, hv⟩ := e.surjective (⟨a, haI⟩ : I.val)
    have h := he v
    rw [hA, map_one] at h
    change e v = root p • e v at h
    rw [hv] at h
    have h' : (1 : R p) * a = root p * a := by
      rw [one_mul]
      exact congrArg (fun x : I.val => (x : R p)) h
    exact root_primitive.ne_one hp.out.one_lt (mul_right_cancel₀ ha h'.symm)

theorem matrix_of_ideal (I : (Ideal (R p))⁰) : ∃ A : GLZ p, Models A I := by
  let e := (idealBasis I).equivFun.symm
  let u := (root_primitive (p := p)).isUnit hp.out.ne_zero
  let s := (LinearEquiv.smulOfUnit (M := I.val) u.unit).restrictScalars ℤ
  let A := (action p).symm (e.trans (s.trans e.symm))
  refine ⟨A, e, fun v => ?_⟩
  simp only [A, MulEquiv.apply_symm_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

end

open OMA.S_mo_64939

/-- Sending a lattice with its order-`p` automorphism to its cyclotomic ideal
class gives the classification up to integral change of basis. -/
noncomputable def classification (p : ℕ) [Fact p.Prime] :
    MatrixClasses p ≃ ClassGroup (R p) := by
  classical
  choose A ho hmk using (fun c : MatrixClasses p => c.property)
  choose I hI using (fun c => exists_model (A c) (ho c))
  apply Equiv.ofBijective (fun c => ClassGroup.mk0 (I c))
  constructor
  · intro c d he
    apply Subtype.ext
    rw [← hmk c, ← hmk d, ConjClasses.mk_eq_mk_iff_isConj]
    exact (models_conj_iff (hI c) (hI d)).mpr he
  · intro t
    obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective t
    obtain ⟨B, hB⟩ := matrix_of_ideal J
    let c : MatrixClasses p := ⟨ConjClasses.mk B, B, model_order hB, rfl⟩
    exact ⟨c, (models_conj_iff (hI c) hB).mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hmk c))⟩

end IntegralMatrixClassification

theorem OMA.solution : type_of% @OMA.S_mo_64939.main := by
  intro p hp
  let e := IntegralMatrixClassification.classification p
  exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans Nat.card_eq_fintype_card⟩
