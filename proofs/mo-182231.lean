import OMAStatements.S_mo_182231
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA

open scoped MonoidAlgebra

private def bsRelator : FreeGroup Bool :=
  FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true)⁻¹ *
    ((FreeGroup.of false) ^ 6)⁻¹

private abbrev bsRelations : Set (FreeGroup Bool) := {bsRelator}

private abbrev BS := PresentedGroup bsRelations

private def a : BS := PresentedGroup.of false
private def t : BS := PresentedGroup.of true

private lemma bs_relation : t * a * t⁻¹ = a ^ 6 := by
  have h : PresentedGroup.mk bsRelations bsRelator = 1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton bsRelator)
  unfold bsRelator at h
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow] at h
  exact eq_of_mul_inv_eq_one h

private def bsLift {K : Type*} [Group K] (x y : K) (h : y * x * y⁻¹ = x ^ 6) :
    BS →* K :=
  PresentedGroup.toGroup (f := fun b : Bool => if b then y else x) (by
    intro r hr
    have : r = bsRelator := Set.mem_singleton_iff.mp hr
    subst r
    simp [bsRelator, h])

@[simp] private lemma bsLift_a {K : Type*} [Group K] (x y : K) (h) :
    bsLift x y h a = x := by
  change PresentedGroup.toGroup _ (PresentedGroup.of false) = _
  rw [PresentedGroup.toGroup.of]
  rfl

@[simp] private lemma bsLift_t {K : Type*} [Group K] (x y : K) (h) :
    bsLift x y h t = y := by
  change PresentedGroup.toGroup _ (PresentedGroup.of true) = _
  rw [PresentedGroup.toGroup.of]
  rfl

private lemma bs_conjugate_pow (i : ℕ) : MulAut.conj (t ^ i) a = a ^ (6 ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', map_mul, MulAut.mul_apply, ih, map_pow]
    have h : MulAut.conj t a = a ^ 6 := bs_relation
    rw [h, ← pow_mul, pow_succ']

private lemma bs_move (i : ℕ) (m : ℤ) :
    t ^ i * a ^ m = a ^ ((6 : ℤ) ^ i * m) * t ^ i := by
  apply mul_inv_eq_iff_eq_mul.mp
  change MulAut.conj (t ^ i) (a ^ m) = _
  rw [map_zpow, bs_conjugate_pow, ← zpow_natCast, ← zpow_mul]
  norm_cast

-- Multiplication cancels the middle stable letters and moves the remaining power past a.
private lemma bs_normal_form (g : BS) :
    ∃ (i : ℕ) (m : ℤ) (j : ℕ), g = (t ^ i)⁻¹ * a ^ m * t ^ j := by
  let forms : Subgroup BS :=
    { carrier := {g | ∃ (i : ℕ) (m : ℤ) (j : ℕ), g = (t ^ i)⁻¹ * a ^ m * t ^ j}
      one_mem' := ⟨0, 0, 0, by simp⟩
      inv_mem' := by
        rintro _ ⟨i, m, j, rfl⟩
        exact ⟨j, -m, i, by simp [mul_inv_rev, mul_assoc]⟩
      mul_mem' := by
        rintro _ _ ⟨i, m, j, rfl⟩ ⟨k, n, q, rfl⟩
        rcases le_total j k with h | h
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
          have ha : a ^ m * (t ^ d)⁻¹ = (t ^ d)⁻¹ * a ^ ((6 : ℤ) ^ d * m) := by
            apply eq_inv_mul_iff_mul_eq.mpr
            rw [← mul_assoc, bs_move]
            simp
          refine ⟨d + i, (6 : ℤ) ^ d * m + n, q, ?_⟩
          calc
            _ = (t ^ i)⁻¹ * (a ^ m * (t ^ d)⁻¹) * a ^ n * t ^ q := by
              rw [pow_add t j d]
              have hc : Commute (t ^ j) (t ^ d) := (Commute.refl t).pow_pow _ _
              rw [hc.eq]
              group
            _ = _ := by rw [ha, pow_add, zpow_add]; group
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
          refine ⟨i, m + (6 : ℤ) ^ d * n, d + q, ?_⟩
          calc
            _ = (t ^ i)⁻¹ * a ^ m * (t ^ d * a ^ n) * t ^ q := by
              rw [pow_add t k d]
              have hc : Commute (t ^ k) (t ^ d) := (Commute.refl t).pow_pow _ _
              rw [hc.eq]
              group
            _ = _ := by rw [bs_move, pow_add, zpow_add]; group }
  apply PresentedGroup.generated_by bsRelations forms _ g
  intro b
  cases b
  · exact ⟨0, 1, 0, by change a = _; simp⟩
  · exact ⟨0, 0, 1, by change t = _; simp⟩

private def bsHeight {A : Type*} [AddGroup A] (r : A) : BS →* Multiplicative A :=
  bsLift 1 (Multiplicative.ofAdd r) (by simp)

@[simp] private lemma bsHeight_a {A : Type*} [AddGroup A] (r : A) :
    bsHeight r a = 1 := by simp [bsHeight]

@[simp] private lemma bsHeight_t {A : Type*} [AddGroup A] (r : A) :
    bsHeight r t = Multiplicative.ofAdd r := by simp [bsHeight]

private def shiftHom (R : Type*) [AddCommGroup R] : Multiplicative R →* Equiv.Perm R where
  toFun r := Equiv.addRight r.toAdd
  map_one' := by ext w; simp
  map_mul' r s := by
    ext w
    change w + (r.toAdd + s.toAdd) = (w + s.toAdd) + r.toAdd
    ac_rfl

private def scale {R : Type*} [CommRing R] (u : Rˣ) : Equiv.Perm R where
  toFun r := (u : R) * r
  invFun r := (↑u⁻¹ : R) * r
  left_inv r := by simp [← mul_assoc]
  right_inv r := by simp [← mul_assoc]

private lemma shift_pow {R : Type*} [CommRing R] (m : ℤ) :
    (shiftHom R (Multiplicative.ofAdd 1)) ^ m =
      shiftHom R (Multiplicative.ofAdd (m : R)) := by
  rw [← map_zpow]
  congr 1
  change m • (1 : R) = (m : R)
  simp

private def bsAffine {R : Type*} [CommRing R] (u : Rˣ) (hu : (u : R) = 6) :
    BS →* Equiv.Perm R :=
  bsLift (shiftHom R (Multiplicative.ofAdd 1)) (scale u) (by
    apply mul_inv_eq_iff_eq_mul.mpr
    rw [← zpow_natCast, shift_pow]
    ext w
    simp only [Equiv.Perm.mul_apply]
    change (u : R) * (w + 1) = (u : R) * w + (((6 : ℕ) : ℤ) : R)
    simp [mul_add, hu])

private lemma bsAffine_a_zpow_apply {R : Type*} [CommRing R] (u : Rˣ) (hu : (u : R) = 6)
    (m : ℤ) (x : R) : bsAffine u hu (a ^ m) x = x + (m : R) := by
  rw [map_zpow, bsAffine, bsLift_a, shift_pow]
  rfl

private lemma bsCast_ne_zero {k : ℤ} {n : ℕ} (hk : k ≠ 0) (hn : k.natAbs < n) :
    (k : ZMod n) ≠ 0 := by
  intro hz
  have hd : (n : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hn' : n ∣ k.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  have hp : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  exact (not_le_of_gt hn) (Nat.le_of_dvd hp hn')

private lemma bs_residuallyFinite : Group.ResiduallyFinite BS := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro g hg
  obtain ⟨i, m, j, rfl⟩ := bs_normal_form g
  by_cases hij : i = j
  · subst j
    have hm : m ≠ 0 := by
      intro he
      apply hg
      simp [he]
    let n := 6 * m.natAbs + 1
    have : NeZero n := ⟨by dsimp [n]; omega⟩
    have hc : (6 : ℕ).Coprime n :=
      (Nat.coprime_mul_left_add_right 6 1 m.natAbs).mpr (Nat.coprime_one_right 6)
    let u := ZMod.unitOfCoprime 6 hc
    have hu : (u : ZMod n) = 6 := ZMod.coe_unitOfCoprime 6 hc
    refine ⟨Equiv.Perm (ZMod n), inferInstance, inferInstance, bsAffine u hu, ?_⟩
    intro he
    simp only [map_mul, map_inv, map_pow] at he
    have hh : bsAffine u hu (a ^ m) = 1 := by
      calc
        _ = (bsAffine u hu t ^ i) *
              (((bsAffine u hu t ^ i)⁻¹ * bsAffine u hu (a ^ m)) * bsAffine u hu t ^ i) *
              (bsAffine u hu t ^ i)⁻¹ := by group
        _ = 1 := by rw [he]; simp
    have hz : bsAffine u hu (a ^ m) 0 = 0 :=
      congrArg (fun f : Equiv.Perm (ZMod n) => f 0) hh
    rw [bsAffine_a_zpow_apply, zero_add] at hz
    exact bsCast_ne_zero hm (by dsimp [n]; omega) hz
  · let k : ℤ := (j : ℤ) - (i : ℤ)
    let n := k.natAbs + 1
    have : NeZero n := ⟨by dsimp [n]; omega⟩
    refine ⟨Multiplicative (ZMod n), inferInstance, inferInstance, bsHeight (1 : ZMod n), ?_⟩
    intro he
    have hzero : (k : ZMod n) = 0 := by
      simpa [k, sub_eq_add_neg, add_comm] using
        (congrArg Multiplicative.toAdd (by simpa using he :
          (Multiplicative.ofAdd (1 : ZMod n) ^ i)⁻¹ *
            Multiplicative.ofAdd (1 : ZMod n) ^ j = 1))
    have hk : k ≠ 0 := by dsimp [k]; omega
    exact bsCast_ne_zero hk (Nat.lt_succ_self _) hzero

private def sixRat : ℚˣ := Units.mk0 6 (by norm_num)

private lemma sixRat_val : (sixRat : ℚ) = 6 := rfl

private lemma bs_a_infinite : Function.Injective (fun m : ℤ => a ^ m) := by
  intro m n h
  have he : bsAffine sixRat sixRat_val (a ^ m) 0 = bsAffine sixRat sixRat_val (a ^ n) 0 :=
    congrArg (fun g : BS => bsAffine sixRat sixRat_val g 0) h
  rw [bsAffine_a_zpow_apply, bsAffine_a_zpow_apply, zero_add, zero_add] at he
  exact_mod_cast he

section GroupRing

open MonoidAlgebra

private lemma restrict_monomial_mul {C G : Type*} [Group C] [Group G]
    (f : C →* G) (hf : Function.Injective f) (c : C) (b : ℤ[G]) :
    comapDomain f hf (of ℤ G (f c) * b) = of ℤ C c * comapDomain f hf b := by
  ext d
  change (comapDomain f hf (single (f c) 1 * b)).coeff d =
    (single c 1 * comapDomain f hf b).coeff d
  simp [← map_mul, ← map_inv]

-- Restrict the proposed inverse to the cyclic subgroup, then evaluate its generator at 3.
set_option maxHeartbeats 800000 in
private lemma cyclotomic_not_isUnit {G : Type*} [Group G] (g : G)
    (hg : Function.Injective (fun m : ℤ => g ^ m)) :
    ¬ IsUnit ((of ℤ G g) ^ 2 - of ℤ G g + 1) := by
  intro h
  obtain ⟨b, hb⟩ := h.exists_right_inv
  let C := Multiplicative ℤ
  let f : C →* G := zpowersHom G g
  have hf : Function.Injective f := hg
  let c : C := Multiplicative.ofAdd 1
  have hfc : f c = g := by
    change g ^ (1 : ℤ) = g
    exact zpow_one g
  let P : ℤ[G] →+ ℤ[C] := comapDomainAddMonoidHom f hf
  have hP_mul (d : C) :
      P (of ℤ G (f d) * b) = of ℤ C d * P b :=
    restrict_monomial_mul f hf d b
  have hP_one : P 1 = 1 := by
    change comapDomain f hf (1 : ℤ[G]) = (1 : ℤ[C])
    simpa only [map_one, ← one_def] using comapDomain_single_map (R := ℤ) f hf 1 1
  have hP_linear : P (of ℤ G g * b) = of ℤ C c * P b := by
    simpa only [hfc] using hP_mul c
  have hP_square : P ((of ℤ G g) ^ 2 * b) = (of ℤ C c) ^ 2 * P b := by
    have hl : of ℤ G (f (c ^ (2 : ℕ))) = (of ℤ G g) ^ 2 := by
      rw [map_pow f, hfc, map_pow (of ℤ G)]
    have hr : of ℤ C (c ^ (2 : ℕ)) = (of ℤ C c) ^ 2 := map_pow (of ℤ C) c 2
    have hh := hP_mul (c ^ (2 : ℕ))
    rw [hl, hr] at hh
    exact hh
  have hbc : ((of ℤ C c) ^ 2 - of ℤ C c + 1) * P b = 1 := by
    simpa only [add_mul, sub_mul, one_mul, map_add, map_sub, hP_square, hP_linear, hP_one]
      using congrArg P hb
  let u : (ZMod 7)ˣ := ZMod.unitOfCoprime 3 (by decide)
  let φ : C →* ZMod 7 := (Units.coeHom (ZMod 7)).comp (zpowersHom _ u)
  let ev := MonoidAlgebra.lift ℤ (ZMod 7) C φ
  have hev : ev (of ℤ C c) = 3 := by
    change MonoidAlgebra.lift ℤ (ZMod 7) C φ (of ℤ C c) = 3
    rw [MonoidAlgebra.lift_of]
    change (↑(u ^ (1 : ℤ)) : ZMod 7) = 3
    rw [zpow_one]
    exact ZMod.coe_unitOfCoprime 3 (by decide)
  have hc := congrArg ev hbc
  rw [map_mul, map_add, map_sub, map_pow, hev, map_one] at hc
  have hzero : (3 : ZMod 7) ^ 2 - 3 + 1 = 0 := by decide
  rw [hzero, zero_mul] at hc
  exact (by decide : (0 : ZMod 7) ≠ 1) hc

open scoped IsMulCommutative in
-- In the commutative algebra generated by x, x²-x+1 divides x⁶-1 and hence x-1.
private lemma cyclotomic_isUnit_of_pow {R : Type*} [Ring R] (x : R) (k : ℕ)
    (hx : (x ^ 6) ^ k = x) : IsUnit (x ^ 2 - x + 1) := by
  let A := Algebra.adjoin ℤ ({x} : Set R)
  let y : A := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
  have hy : (y ^ 6) ^ k = y := Subtype.ext hx
  have hdiv : y ^ 2 - y + 1 ∣ y ^ 6 - 1 :=
    ⟨(y + 1) * (y ^ 3 - 1), by ring⟩
  have hsub : y ^ 2 - y + 1 ∣ y - 1 := by
    calc
      _ ∣ (y ^ 6) ^ k - 1 := hdiv.trans (sub_one_dvd_pow_sub_one (y ^ 6) k)
      _ = y - 1 := by rw [hy]
  have hunit : IsUnit (y ^ 2 - y + 1) := by
    apply isUnit_iff_dvd_one.mpr
    have hmul : y ^ 2 - y + 1 ∣ y * (y - 1) := dvd_mul_of_dvd_right hsub y
    have hone : y ^ 2 - y + 1 - y * (y - 1) = 1 := by ring
    have hd := dvd_sub (dvd_refl (y ^ 2 - y + 1)) hmul
    rwa [hone] at hd
  exact hunit.map A.val

private lemma cyclotomic_isUnit_of_finite {G : Type*} [Group G] [Finite G] (g s : G)
    (h : s * g * s⁻¹ = g ^ 6) : IsUnit ((of ℤ G g) ^ 2 - of ℤ G g + 1) := by
  have hs : SemiconjBy s g (g ^ 6) := mul_inv_eq_iff_eq_mul.mp h
  have he : orderOf (g ^ 6) = orderOf g := (hs.orderOf_eq s).symm
  have hp : 0 < orderOf g := orderOf_pos g
  have hcop : Nat.Coprime (orderOf g) 6 := by
    change Nat.gcd (orderOf g) 6 = 1
    by_contra hn
    have hpos : 0 < Nat.gcd (orderOf g) 6 := Nat.gcd_pos_of_pos_left _ hp
    have hlt := Nat.div_lt_self hp (show 1 < Nat.gcd (orderOf g) 6 by omega)
    rw [← orderOf_pow g (n := 6), he] at hlt
    exact (lt_irrefl _) hlt
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime (x := g) hcop.symm
  apply cyclotomic_isUnit_of_pow _ k
  simpa only [map_pow] using congrArg (of ℤ G) hk

end GroupRing

end OMA

universe u

open OMA MonoidAlgebra in
private lemma bs_refutes : ¬ OMA.S_mo_182231.ResidualUnitDetection.{u} := by
  intro h
  unfold OMA.S_mo_182231.ResidualUnitDetection at h
  let e : BS ≃* ULift.{u} BS := MulEquiv.ulift.symm
  have : Group.IsFinitelyPresented (ULift.{u} BS) := Group.IsFinitelyPresented.equiv e
  have : Group.ResiduallyFinite BS := bs_residuallyFinite
  have : Group.ResiduallyFinite (ULift.{u} BS) := by
    rw [Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup]
    intro g hg
    apply e.symm.injective
    rw [map_one]
    exact Group.eq_one_iff_forall_finiteIndexNormalSubroup _
      (fun H => hg (H.comap e.symm.toMonoidHom))
  let a' := e a
  have ha : Function.Injective (fun m : ℤ => a' ^ m) := by
    intro m n hmn
    apply bs_a_infinite
    apply e.injective
    simpa only [a', map_zpow] using hmn
  have : Infinite (ULift.{u} BS) := Infinite.of_injective _ ha
  let x := of ℤ (ULift.{u} BS) a'
  apply cyclotomic_not_isUnit a' ha
  apply h (ULift.{u} BS) (x ^ 2 - x + 1)
  intro H
  let q := QuotientGroup.mk' H.toSubgroup
  let f := q.comp e.toMonoidHom
  have hq : q (e t) * q a' * (q (e t))⁻¹ = q a' ^ 6 := by
    change f t * f a * (f t)⁻¹ = f a ^ 6
    simpa only [map_mul, map_inv, map_pow] using congrArg f bs_relation
  let F := mapDomainAlgHom ℤ ℤ q
  change IsUnit (F (x ^ 2 - x + 1))
  have hFx : F x = of ℤ _ (q a') := by
    change mapDomain q (single a' 1) = single (q a') 1
    exact mapDomain_single
  rw [map_add, map_sub, map_pow, hFx, map_one]
  exact cyclotomic_isUnit_of_finite (q a') (q (e t)) hq

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182231.main) :=
  bs_refutes
