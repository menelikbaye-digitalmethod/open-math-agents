import OMAStatements.S_oeis_a373650
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

-- Problem: oeis-a373650 (statement written in this run, statements/oeis-a373650.lean)
-- Credit: @julianibarz

namespace OMA.A373650

open OMA.S_oeis_a373650 Subgroup

noncomputable def modelEquiv {n : ℕ} {G : Type} (h : Nat.card G = n) (hn : n ≠ 0) :
    Fin n ≃ G := (Fin.castOrderIso h.symm).toEquiv.trans (Nat.equivFinOfCardPos (h.symm ▸ hn)).symm

-- Transport each model to Fin n and count the resulting isomorphism classes.
theorem count_models {n m : ℕ} (hn : n ≠ 0) (G : Fin m → Type) [g : ∀ i, Group (G i)]
    (hc : ∀ i, Nat.card (G i) = n)
    (cover : ∀ (A : Type) [Group A], Nat.card A = n → ∃ i, Nonempty (A ≃* G i))
    (distinct : ∀ i j, Nonempty (G i ≃* G j) → i = j) : numGroups n = m := by
  let e i := modelEquiv (hc i) hn
  let f : Fin m → Quotient (groupIsoSetoid n) := fun i => Quotient.mk _ (e i).group
  have hb : Function.Bijective f := by
    constructor
    · intro i j hij
      obtain ⟨eqv⟩ : Nonempty (@MulEquiv _ _ (e i).group.toMul (e j).group.toMul) :=
        Quotient.exact hij
      let ij := @MulEquiv.trans _ _ _ (e i).group.toMul (e j).group.toMul _
        eqv (e j).mulEquiv
      exact distinct i j ⟨@MulEquiv.trans _ _ _ _ (e i).group.toMul _
        (@MulEquiv.symm _ _ (e i).group.toMul _ (e i).mulEquiv) ij⟩
    · intro q
      refine Quotient.inductionOn q ?_
      intro A
      letI : Group (Fin n) := A
      obtain ⟨i, ⟨eqv⟩⟩ := cover (Fin n) (Nat.card_fin n)
      refine ⟨i, Quotient.sound ?_⟩
      exact ⟨@MulEquiv.trans _ _ _ (e i).group.toMul _ A.toMul
        (e i).mulEquiv (@MulEquiv.symm _ _ A.toMul _ eqv)⟩
  exact (Nat.card_congr (Equiv.ofBijective f hb)).symm.trans (Nat.card_fin m)

theorem numGroups_prime {p : ℕ} (hp : p.Prime) : numGroups p = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  apply count_models hp.ne_zero (fun _ => Multiplicative (ZMod p))
  · intro i
    exact Nat.card_zmod p
  · intro A _ ha
    exact ⟨0, ⟨mulEquivOfPrimeCardEq ha (Nat.card_zmod p)⟩⟩
  · intro i j _
    exact Subsingleton.elim i j

theorem sylow_normal_of_index {A : Type*} [Group A] [Finite A] {p n : ℕ}
    [Fact p.Prime] (P : Sylow p A) (hi : P.index = n)
    (hn : ∀ k : ℕ, k ∣ n → k % p = 1 % p → k = 1) : (P : Subgroup A).Normal := by
  have hp := hn _ (hi ▸ P.card_dvd_index) (card_sylow_modEq_one p A)
  letI : Subsingleton (Sylow p A) := Finite.card_le_one_iff_subsingleton.mp hp.le
  exact Sylow.normal_of_subsingleton P

theorem sylow_prime_pow_card {A : Type*} [Group A] [Finite A] {p a n : ℕ}
    [hp : Fact p.Prime] (P : Sylow p A) (h : Nat.card A = p^a * n)
    (hn : ¬ p ∣ n) (hn0 : n ≠ 0) : Nat.card P = p^a := by
  have hd := Nat.factorization_eq_zero_of_not_dvd hn
  rw [P.card_eq_multiplicity, h, Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero) hn0,
    Finsupp.add_apply, hd, add_zero, Nat.factorization_pow_self hp.out]

theorem small_prime_square {A : Type*} [Group A] [Finite A] {p : ℕ}
    [hp : Fact p.Prime] (h : Nat.card A = p ^ 2) :
    Nonempty (A ≃* Multiplicative (ZMod (p ^ 2))) ∨
    Nonempty (A ≃* (Multiplicative (ZMod p) × Multiplicative (ZMod p))) := by
  classical
  by_cases hc : IsCyclic A
  · left
    exact ⟨(h ▸ zmodCyclicMulEquiv hc).symm⟩
  right
  haveI := IsPGroup.isMulCommutative_of_card_eq_prime_sq h
  have hor (x : A) (hx : x ≠ 1) : orderOf x = p := by
    obtain ⟨i, hi, hxpow⟩ := (Nat.dvd_prime_pow hp.out).1 (h ▸ orderOf_dvd_natCard x)
    interval_cases i
    · exact (hx (orderOf_eq_one_iff.mp (by simpa using hxpow))).elim
    · simpa using hxpow
    · exact (hc (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x, hxpow.trans h.symm⟩)).elim
  have hA : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp
    (h.symm ▸ (show 1 < p ^ 2 by nlinarith [hp.out.two_le]))
  obtain ⟨x, hx⟩ := exists_ne (1 : A)
  have htop : zpowers x ≠ ⊤ := fun hx => hc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, hx⟩)
  obtain ⟨y, hy, hy'⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr htop)
  have hy1 : y ≠ 1 := fun e => hy' (e ▸ (zpowers x).one_mem)
  have hxcard : Nat.card (zpowers x) = p := (Nat.card_zpowers x).trans (hor x hx)
  have hycard : Nat.card (zpowers y) = p := (Nat.card_zpowers y).trans (hor y hy1)
  have hdisj : Disjoint (zpowers x) (zpowers y) := by
    rw [disjoint_iff]
    by_contra hne
    obtain ⟨⟨z, hz⟩, hz1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
    have hZ : Nat.card (zpowers z) = p :=
      (Nat.card_zpowers z).trans (hor z (fun hh => hz1 (Subtype.ext hh)))
    have e₁ : zpowers z = zpowers x := eq_of_le_of_card_ge (zpowers_le.mpr hz.1) (by omega)
    have e₂ : zpowers z = zpowers y := eq_of_le_of_card_ge (zpowers_le.mpr hz.2) (by omega)
    have hym := mem_zpowers y
    rw [← e₂, e₁] at hym
    exact hy' hym
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let xG : zpowers x ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq hxcard (Nat.card_zmod p)
  let yG : zpowers y ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq hycard (Nat.card_zmod p)
  have hcomp := isComplement'_of_card_mul_and_disjoint
    (by rw [hxcard, hycard, h, pow_two]) hdisj
  letI : CommGroup A := IsPGroup.commGroupOfCardEqPrimeSq h
  let f := (zpowers x).subtype.coprod (zpowers y).subtype
  exact ⟨(MulEquiv.ofBijective f hcomp).symm.trans (xG.prodCongr yG)⟩

end OMA.A373650


namespace OMA.A373650

open Subgroup

-- The larger prime forces a unique Sylow subgroup. The other Sylow subgroup
-- supplies a complement because the two cardinalities are coprime.
theorem split_small {A : Type*} [Group A] [Finite A] {p q a b : ℕ}
    [hp : Fact p.Prime] [hq : Fact q.Prime] (hA : Nat.card A = p^a * q^b)
    (hsmall : q ^ b < p) (hcop : Nat.Coprime (p^a) (q^b))
    (hpq : ¬ p ∣ q^b) (hqp : ¬ q ∣ p^a) :
    ∃ (P : Sylow p A) (Q : Sylow q A) (φ : Q →* MulAut P),
      Nat.card P = p^a ∧ Nat.card Q = q^b ∧ Nonempty (A ≃* SemidirectProduct P Q φ) := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := A)
  obtain ⟨Q⟩ := Sylow.nonempty (p := q) (G := A)
  have hP := sylow_prime_pow_card P hA hpq (pow_ne_zero _ hq.out.ne_zero)
  have hQ := sylow_prime_pow_card Q (hA.trans (Nat.mul_comm _ _)) hqp
    (pow_ne_zero _ hp.out.ne_zero)
  have hidx : P.index = q^b := by
    have hi := (P : Subgroup A).index_mul_card
    rw [hP, hA, mul_comm (p^a)] at hi
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.out.pos) hi
  haveI : (P : Subgroup A).Normal := sylow_normal_of_index P hidx (by
    intro k hk hmod
    have hlt := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pow_pos hq.out.pos) hk) hsmall
    rwa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp.out.one_lt] at hmod)
  have hc : (P : Subgroup A).IsComplement' Q :=
    isComplement'_of_coprime (by rw [hP, hQ, hA]) (by rwa [hP, hQ])
  exact ⟨P, Q, _, hP, hQ, ⟨(SemidirectProduct.mulEquivSubgroup hc).symm⟩⟩

theorem count_pow_invariant {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (n : ℕ) : (∀ x : G, x ^ n = 1) ↔ (∀ x : H, x ^ n = 1) := by
  constructor
  · intro hx y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← map_pow, hx, map_one]
  · intro hy x
    apply e.injective
    rw [map_pow, hy, map_one]

theorem sd_comm {G H : Type*} [CommGroup G] [CommGroup H] (φ : H →* MulAut G) :
    (∀ x y : SemidirectProduct G H φ, x * y = y * x) ↔ φ = 1 := by
  constructor
  · intro hc
    apply MonoidHom.ext
    intro h
    apply MulEquiv.ext
    intro g
    have hh := congrArg SemidirectProduct.left
      (hc (SemidirectProduct.inr h) (SemidirectProduct.inl g))
    simpa using hh
  · rintro rfl x y
    apply SemidirectProduct.mulEquivProd.injective
    rw [map_mul, map_mul, mul_comm]

theorem count_comm_invariant {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : (∀ x y : G, x * y = y * x) ↔ (∀ x y : H, x * y = y * x) := by
  constructor
  · intro h x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, h]
  · intro h x y
    apply e.injective
    rw [map_mul, map_mul, h]

end OMA.A373650

namespace OMA.A373650
open Multiplicative

abbrev C (n : ℕ) := Multiplicative (ZMod n)

def gen (n : ℕ) : C n := ofAdd 1

theorem gen_pow_val {n : ℕ} [NeZero n] (a : C n) : gen n ^ a.toAdd.val = a := by
  apply ofAdd.symm.injective
  change a.toAdd.val • (1 : ZMod n) = a.toAdd
  simpa using ZMod.natCast_zmod_val a.toAdd

theorem gen_pow_card (n : ℕ) [NeZero n] : gen n ^ n = 1 := by
  change n • (1 : ZMod n) = 0
  simp

theorem cycHom_ext {n : ℕ} [NeZero n] {G : Type*} [Monoid G] {f g : C n →* G}
    (h : f (gen n) = g (gen n)) : f = g := by
  apply MonoidHom.ext
  intro a
  rw [← gen_pow_val a, map_pow, map_pow, h]

def cycLift {n : ℕ} [NeZero n] {G : Type*} [Monoid G] (x : G) (hx : x ^ n = 1) :
    C n →* G where
  toFun a := x ^ a.toAdd.val
  map_one' := by change x ^ (0 : ZMod n).val = 1; simp
  map_mul' a b := by
    change x ^ (a.toAdd + b.toAdd).val = x ^ a.toAdd.val * x ^ b.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    generalize a.toAdd.val + b.toAdd.val = k
    conv_rhs => rw [← Nat.mod_add_div k n]
    rw [pow_add, pow_mul, hx, one_pow, mul_one]

theorem cycLift_gen {n : ℕ} (hn : 1 < n) [NeZero n]
    {G : Type*} [Monoid G] (x : G) (hx : x ^ n = 1) : cycLift x hx (gen n) = x := by
  change x ^ (1 : ZMod n).val = x
  haveI : Fact (1 < n) := ⟨hn⟩
  rw [ZMod.val_one n, pow_one]

def inversion {G : Type*} [CommGroup G] : MulAut G where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := mul_inv

theorem inversion_sq {G : Type*} [CommGroup G] : (inversion : MulAut G) ^ 2 = 1 := by
  rw [pow_two]
  ext x
  exact inv_inv x

def cycAut (n : ℕ) : MulAut (C n) ≃* (ZMod n)ˣ :=
  (MulAutMultiplicative (ZMod n)).trans (ZMod.AddAutEquivUnits n).toMultiplicative

theorem cycAut_val_one (n : ℕ) : (cycAut n 1 : ZMod n) = 1 := by
  simp

theorem cycAut_val_inv (n : ℕ) : (cycAut n inversion : ZMod n) = -1 := rfl

theorem cycAut_root {n m : ℕ} (f : MulAut (C n)) (hf : f ^ m = 1) :
    (cycAut n f : ZMod n) ^ m = 1 := by
  change (Units.val (cycAut n f)) ^ m = 1
  rw [← Units.val_pow_eq_pow_val, ← map_pow, hf, map_one, Units.val_one]

theorem root37 : ∀ x : ZMod 37, x ^ 2 = 1 → x = 1 ∨ x = -1 := by decide
theorem root19 : ∀ x : ZMod 19, x ^ 4 = 1 → x = 1 ∨ x = -1 := by decide
theorem root25 : ∀ x : ZMod 25, x ^ 3 = 1 → x = 1 := by decide

theorem cyclic_action_cases {n m : ℕ} [NeZero m] (hm : 1 < m)
    (φ : C m →* MulAut (C n)) (hneg : (inversion : MulAut (C n)) ^ m = 1)
    (roots : ∀ x : ZMod n, x ^ m = 1 → x = 1 ∨ x = -1) :
    φ = 1 ∨ φ = cycLift inversion hneg := by
  have hp : φ (gen m) ^ m = 1 := by rw [← map_pow, gen_pow_card, map_one]
  rcases roots _ (cycAut_root _ hp) with h | h
  · left
    apply cycHom_ext
    apply (cycAut n).injective
    apply Units.ext
    simpa using h
  · right
    apply cycHom_ext
    rw [cycLift_gen hm]
    apply (cycAut n).injective
    apply Units.ext
    simpa only [cycAut_val_inv] using h

theorem cyclic_action25 (φ : C 3 →* MulAut (C 25)) : φ = 1 := by
  apply cycHom_ext
  have hp : φ (gen 3) ^ 3 = 1 := by rw [← map_pow, gen_pow_card, map_one]
  have h := root25 _ (cycAut_root _ hp)
  apply (cycAut 25).injective
  apply Units.ext
  simpa using h

end OMA.A373650


namespace OMA.A373650
open Multiplicative

abbrev V := ZMod 5 × ZMod 5

def sd_action_eq {N H : Type*} [Group N] [Group H] {φ ψ : H →* MulAut N}
    (h : φ = ψ) : SemidirectProduct N H φ ≃* SemidirectProduct N H ψ :=
  h ▸ MulEquiv.refl _

def planeRotation : AddAut V where
  toFun x := (-x.2, x.1 - x.2)
  invFun x := (x.2 - x.1, -x.1)
  left_inv x := by apply Prod.ext <;> dsimp <;> ring
  right_inv x := by apply Prod.ext <;> dsimp <;> ring
  map_add' x y := by apply Prod.ext <;> dsimp <;> ring

theorem planeRotation_cube : (planeRotation.toMultiplicative : MulAut (Multiplicative V)) ^ 3 = 1 := by
  apply MulEquiv.ext
  intro x
  apply ofAdd.symm.injective
  change planeRotation (planeRotation (planeRotation x.toAdd)) = x.toAdd
  apply Prod.ext <;> simp only [planeRotation, AddEquiv.coe_mk, Equiv.coe_fn_mk] <;> ring

def planeAction : C 3 →* MulAut (Multiplicative V) :=
  cycLift planeRotation.toMultiplicative planeRotation_cube

theorem no_cube_root5 : ∀ x : ZMod 5, x ^ 2 + x + 1 ≠ 0 := by decide

-- A moved vector gives a difference v for which v and T v form a basis.
theorem plane_basis (T : AddAut V) (ht : ∀ x, T (T (T x)) = x)
    (hne : ∃ x, T x ≠ x) : ∃ e : V ≃+ V, ∀ x, e (planeRotation x) = T (e x) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨x, hx⟩ := hne
  let v := T x - x
  have hv : v ≠ 0 := sub_ne_zero.mpr hx
  have htv : T (T v) = -v - T v := by
    dsimp [v]
    simp only [map_sub, ht]
    abel
  have hind : ∀ c : ZMod 5, T v ≠ c • v := by
    intro c hc
    have h₁ : T (T v) = (c * c) • v := by
      conv_lhs => rw [hc, ZMod.map_smul, hc, smul_smul]
    have h₂ : ((c ^ 2 + c + 1 : ZMod 5)) • v = 0 := by
      rw [add_smul, add_smul, one_smul, pow_two, ← h₁, ← hc, htv]
      abel
    exact no_cube_root5 c ((smul_eq_zero.mp h₂).resolve_right hv)
  let L : V →+ V :=
    { toFun := fun z => z.1 • v + z.2 • T v
      map_zero' := by dsimp; simp
      map_add' := fun a b => by dsimp; rw [add_smul, add_smul]; abel }
  have hker : ∀ z : V, L z = 0 → z = 0 := by
    intro z hz
    change z.1 • v + z.2 • T v = 0 at hz
    by_cases hb : z.2 = 0
    · have ha : z.1 = 0 := (smul_eq_zero.mp (by simpa [hb] using hz)).resolve_right hv
      exact Prod.ext ha hb
    · have hh := congrArg (fun w : V => z.2⁻¹ • w) hz
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hb, one_smul, smul_zero] at hh
      exact (hind _ (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hh)).elim
  have hinj : Function.Injective L := by
    intro a b hab
    apply sub_eq_zero.mp
    exact hker (a - b) (by simp [hab])
  let e := AddEquiv.ofBijective L (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e, fun z => ?_⟩
  change -z.2 • v + (z.1 - z.2) • T v = T (z.1 • v + z.2 • T v)
  simp only [map_add, ZMod.map_smul, htv, smul_sub, smul_neg, neg_smul, sub_smul]
  abel

theorem plane_action_cases (φ : C 3 →* MulAut (Multiplicative V)) :
    φ = 1 ∨ Nonempty
      (SemidirectProduct (Multiplicative V) (C 3) φ ≃*
        SemidirectProduct (Multiplicative V) (C 3) planeAction) := by
  by_cases h : φ (gen 3) = 1
  · left
    exact cycHom_ext h
  right
  let f := φ (gen 3)
  let T : AddAut V := f.toAdditive
  have hf : f ^ 3 = 1 := by rw [← map_pow, gen_pow_card, map_one]
  have ht (x : V) : T (T (T x)) = x := by
    exact congrArg (fun e : MulAut (Multiplicative V) => (e (ofAdd x)).toAdd) hf
  have hne : ∃ x, T x ≠ x := by
    by_contra! H
    apply h
    exact MulEquiv.ext (fun x => ofAdd.symm.injective (H x.toAdd))
  obtain ⟨e, he⟩ := plane_basis T ht hne
  let E := e.toMultiplicative
  have hφ : MonoidHom.comp (MulAut.congr E) planeAction = φ := by
    apply cycHom_ext
    rw [MonoidHom.comp_apply, planeAction, cycLift_gen (by decide)]
    apply MulEquiv.ext
    intro x
    apply ofAdd.symm.injective
    change e (planeRotation (e.symm x.toAdd)) = T x.toAdd
    rw [he, e.apply_symm_apply]
  have eqv := SemidirectProduct.congr' (φ₁ := planeAction) E (MulEquiv.refl (C 3))
  change SemidirectProduct (Multiplicative V) (C 3) planeAction ≃*
    SemidirectProduct (Multiplicative V) (C 3)
      (MonoidHom.comp (MulAut.congr E) (planeAction.comp (MonoidHom.id (C 3)))) at eqv
  have hh : MonoidHom.comp (MulAut.congr E) (planeAction.comp (MonoidHom.id (C 3))) = φ := by
    rw [MonoidHom.comp_id, hφ]
  exact ⟨(eqv.trans (sd_action_eq hh)).symm⟩

end OMA.A373650

namespace OMA.A373650
open Multiplicative

abbrev K := C 2 × C 2

def invert2 (n : ℕ) : C 2 →* MulAut (C n) := cycLift inversion inversion_sq

theorem invert_four (n : ℕ) : (inversion : MulAut (C n)) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, inversion_sq, one_pow]

def invert4 (n : ℕ) : C 4 →* MulAut (C n) := cycLift inversion (invert_four n)

def invertV : K →* MulAut (C 19) := (invert2 19).comp (MonoidHom.fst _ _)

def flipK : K ≃* K := MulEquiv.prodComm

theorem c2_sq (x : C 2) : x ^ 2 = 1 := by
  simpa only [show Nat.card (C 2) = 2 from Nat.card_zmod 2] using (pow_card_eq_one' (x := x))

def shearK : K ≃* K where
  toFun z := (z.1 * z.2, z.2)
  invFun z := (z.1 * z.2, z.2)
  left_inv z := by
    rcases z with ⟨x, y⟩
    change ((x * y) * y, y) = (x, y)
    rw [mul_assoc, ← pow_two, c2_sq, mul_one]
  right_inv z := by
    rcases z with ⟨x, y⟩
    change ((x * y) * y, y) = (x, y)
    rw [mul_assoc, ← pow_two, c2_sq, mul_one]
  map_mul' x y := Prod.ext (mul_mul_mul_comm _ _ _ _) rfl

theorem klein_hom_ext {G : Type*} [Monoid G] {f g : K →* G}
    (ha : f (gen 2, 1) = g (gen 2, 1)) (hb : f (1, gen 2) = g (1, gen 2)) :
    f = g := by
  have e₁ : f.comp (MonoidHom.inl _ _) = g.comp (MonoidHom.inl _ _) := cycHom_ext ha
  have e₂ : f.comp (MonoidHom.inr _ _) = g.comp (MonoidHom.inr _ _) := cycHom_ext hb
  apply MonoidHom.ext
  intro x
  have hx : (x.1, 1) * (1, x.2) = x := by simp
  rw [← hx, map_mul, map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun e₁ x.1) (DFunLike.congr_fun e₂ x.2)

theorem aut19_of_sq (f : MulAut (C 19)) (hf : f ^ 2 = 1) : f = 1 ∨ f = inversion := by
  have hp : f ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hf, one_pow]
  rcases root19 _ (cycAut_root _ hp) with h | h
  · left
    apply (cycAut 19).injective
    apply Units.ext
    simpa using h
  · right
    apply (cycAut 19).injective
    apply Units.ext
    simpa only [cycAut_val_inv] using h

theorem klein_congr (φ : K →* MulAut (C 19)) (e : K ≃* K)
    (he : φ = invertV.comp e.toMonoidHom) :
    Nonempty (SemidirectProduct (C 19) K φ ≃* SemidirectProduct (C 19) K invertV) := by
  refine ⟨SemidirectProduct.congr (MulEquiv.refl _) e ?_⟩
  intro g
  rw [he]
  rfl

theorem klein_action_cases (φ : K →* MulAut (C 19)) :
    φ = 1 ∨
      Nonempty (SemidirectProduct (C 19) K φ ≃* SemidirectProduct (C 19) K invertV) := by
  have hp (x : K) : x ^ 2 = 1 := Prod.ext (c2_sq x.1) (c2_sq x.2)
  have hc (x : K) : φ x = 1 ∨ φ x = inversion :=
    aut19_of_sq _ (by rw [← map_pow, hp, map_one])
  rcases hc (gen 2, 1) with ha | ha <;> rcases hc (1, gen 2) with hb | hb
  · exact Or.inl (klein_hom_ext ha hb)
  · right
    apply klein_congr φ flipK
    apply klein_hom_ext
    · exact ha.trans ((invert2 19).map_one).symm
    · exact hb.trans (cycLift_gen (by norm_num : 1 < 2) inversion inversion_sq).symm
  · right
    apply klein_congr φ (MulEquiv.refl K)
    apply klein_hom_ext
    · exact ha.trans (cycLift_gen (by norm_num : 1 < 2) inversion inversion_sq).symm
    · exact hb.trans ((invert2 19).map_one).symm
  · right
    apply klein_congr φ shearK
    apply klein_hom_ext
    · change φ (gen 2, 1) = invert2 19 (gen 2 * 1)
      rw [mul_one, invert2, cycLift_gen (by decide), ha]
    · change φ (1, gen 2) = invert2 19 (1 * gen 2)
      rw [one_mul, invert2, cycLift_gen (by decide), hb]

end OMA.A373650


namespace OMA.A373650

open OMA.S_oeis_a373650 Multiplicative

structure Model where
  carrier : Type
  group : Group carrier

def model (N H : Type) [Group N] [Group H] (φ : H →* MulAut N) : Model :=
  ⟨SemidirectProduct N H φ, inferInstance⟩

instance (M : Model) : Group M.carrier := M.group

def models74 : Fin 2 → Model := ![
  model (C 37) (C 2) 1,
  model (C 37) (C 2) (invert2 37)]

def models75 : Fin 3 → Model := ![
  model (C 25) (C 3) 1,
  model (Multiplicative V) (C 3) 1,
  model (Multiplicative V) (C 3) planeAction]

def models76 : Fin 4 → Model := ![
  model (C 19) (C 4) 1,
  model (C 19) (C 4) (invert4 19),
  model (C 19) K 1,
  model (C 19) K invertV]

@[simp] theorem cardC (n : ℕ) [NeZero n] : Nat.card (C n) = n := Nat.card_zmod n

@[simp] theorem cardV : Nat.card (Multiplicative V) = 25 := by
  change Nat.card (ZMod 5 × ZMod 5) = 25
  simp [Nat.card_prod, Nat.card_zmod]

theorem cyc_pow (n : ℕ) [NeZero n] (x : C n) : x ^ n = 1 := by
  simpa only [cardC] using (pow_card_eq_one' (x := x))

theorem sd_pow {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N} {a b : ℕ}
    (hN : ∀ x : N, x ^ a = 1) (hH : ∀ x : H, x ^ b = 1)
    (x : SemidirectProduct N H φ) : x ^ (b * a) = 1 := by
  have hright : (x ^ b).right = 1 := by
    change SemidirectProduct.rightHom (x ^ b) = 1
    rw [map_pow]
    exact hH _
  have heq : x ^ b = SemidirectProduct.inl (x ^ b).left :=
    SemidirectProduct.ext rfl hright
  rw [pow_mul, heq, ← map_pow, hN, map_one]

theorem plane_pow (x : Multiplicative V) : x ^ 5 = 1 := by
  let e : Multiplicative V ≃* C 5 × C 5 := MulEquiv.prodMultiplicative (ZMod 5) (ZMod 5)
  apply e.injective
  rw [map_pow, map_one]
  exact Prod.ext (cyc_pow 5 _) (cyc_pow 5 _)

theorem klein_pow (x : K) : x ^ 2 = 1 :=
  Prod.ext (c2_sq x.1) (c2_sq x.2)

theorem gen_pow_ne_one {n d : ℕ} (h : d % n ≠ 0) : gen n ^ d ≠ 1 := by
  intro hh
  have h' : d • (1 : ZMod n) = 0 := congrArg toAdd hh
  have h'' : (d : ZMod n) = 0 := by simpa using h'
  apply h
  simpa [ZMod.val_natCast] using congrArg ZMod.val h''

theorem inv_ne_one {n : ℕ} (hn : (1 : ZMod n) ≠ -1) :
    (inversion : MulAut (C n)) ≠ 1 := by
  intro e
  apply hn
  have h := congrArg (fun f : MulAut (C n) => (cycAut n f : ZMod n)) e
  rwa [cycAut_val_inv, cycAut_val_one, eq_comm] at h

theorem invert2_ne_one {n : ℕ} (hn : (1 : ZMod n) ≠ -1) : invert2 n ≠ 1 := by
  intro h
  have e := DFunLike.congr_fun h (gen 2)
  exact inv_ne_one hn ((cycLift_gen (by norm_num) _ _).symm.trans e)

theorem invert4_ne_one {n : ℕ} (hn : (1 : ZMod n) ≠ -1) : invert4 n ≠ 1 := by
  intro h
  have e := DFunLike.congr_fun h (gen 4)
  exact inv_ne_one hn ((cycLift_gen (by norm_num) _ _).symm.trans e)

theorem invertV_ne_one : invertV ≠ 1 := by
  intro h
  have e := DFunLike.congr_fun h (gen 2, 1)
  change invert2 19 (gen 2) = 1 at e
  exact inv_ne_one (by decide : (1 : ZMod 19) ≠ -1)
    ((cycLift_gen (by norm_num : 1 < 2) inversion inversion_sq).symm.trans e)

theorem planeAction_ne_one : planeAction ≠ 1 := by
  intro h
  have e := DFunLike.congr_fun h (gen 3)
  rw [planeAction, cycLift_gen (by norm_num)] at e
  have ex := DFunLike.congr_fun e (ofAdd ((1, 0) : V))
  exact (show (0 : ZMod 5) ≠ 1 by decide) (congrArg (fun x => x.toAdd.1) ex)

-- Commutativity and power identities distinguish the models of each order.
theorem models74_comm (i : Fin 2) :
    (∀ x y : (models74 i).carrier, x * y = y * x) ↔ i.val = 0 := by
  fin_cases i
  · exact (sd_comm _).trans (iff_of_true rfl rfl)
  · exact (sd_comm _).trans (iff_of_false (invert2_ne_one (by decide)) (by decide))

theorem models75_comm (i : Fin 3) :
    (∀ x y : (models75 i).carrier, x * y = y * x) ↔ i.val < 2 := by
  fin_cases i
  · exact (sd_comm _).trans (iff_of_true rfl (by norm_num))
  · exact (sd_comm _).trans (iff_of_true rfl (by norm_num))
  · exact (sd_comm _).trans (iff_of_false planeAction_ne_one (by norm_num))

theorem models75_pow (i : Fin 3) :
    (∀ x : (models75 i).carrier, x ^ 15 = 1) ↔ 0 < i.val := by
  fin_cases i
  · refine iff_of_false (fun h => ?_) (by norm_num)
    let f := SemidirectProduct.inl (φ := (1 : C 3 →* MulAut (C 25)))
    apply gen_pow_ne_one (n := 25) (d := 15) (by norm_num)
    apply SemidirectProduct.inl_injective (φ := (1 : C 3 →* MulAut (C 25)))
    change f (gen 25 ^ 15) = f 1
    rw [map_pow, map_one]
    exact h (f (gen 25))
  · exact iff_of_true (sd_pow plane_pow (cyc_pow 3)) (by norm_num)
  · exact iff_of_true (sd_pow plane_pow (cyc_pow 3)) (by norm_num)

theorem models76_comm (i : Fin 4) :
    (∀ x y : (models76 i).carrier, x * y = y * x) ↔ i.val % 2 = 0 := by
  fin_cases i
  · exact (sd_comm _).trans (iff_of_true rfl rfl)
  · exact (sd_comm _).trans (iff_of_false (invert4_ne_one (by decide)) (by decide))
  · exact (sd_comm _).trans (iff_of_true rfl rfl)
  · exact (sd_comm _).trans (iff_of_false invertV_ne_one (by decide))

theorem sd_not_pow38 (φ : C 4 →* MulAut (C 19)) :
    ¬ (∀ x : SemidirectProduct (C 19) (C 4) φ, x ^ 38 = 1) := by
  intro h
  have hh := h (SemidirectProduct.inr (gen 4))
  rw [← map_pow, ← map_one (SemidirectProduct.inr (φ := φ))] at hh
  exact gen_pow_ne_one (by norm_num) (SemidirectProduct.inr_injective hh)

set_option maxRecDepth 1024 in
theorem models76_pow (i : Fin 4) :
    (∀ x : (models76 i).carrier, x ^ 38 = 1) ↔ 2 ≤ i.val := by
  fin_cases i
  · exact iff_of_false (sd_not_pow38 _) (by norm_num)
  · exact iff_of_false (sd_not_pow38 _) (by norm_num)
  · exact iff_of_true (sd_pow (φ := (1 : K →* MulAut (C 19))) (cyc_pow 19) klein_pow) (by norm_num)
  · exact iff_of_true (sd_pow (φ := invertV) (cyc_pow 19) klein_pow) (by norm_num)

theorem cover74 (A : Type) [Group A] (h : Nat.card A = 74) :
    ∃ i, Nonempty (A ≃* (models74 i).carrier) := by
  letI : Finite A := Nat.finite_of_card_ne_zero (by rw [h]; norm_num)
  letI : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨P, Q, φ, hP, hQ, ⟨e⟩⟩ := split_small (p := 37) (q := 2) (a := 1) (b := 1)
    h (by norm_num) (by decide) (by norm_num) (by norm_num)
  let eP : P ≃* C 37 := mulEquivOfPrimeCardEq hP (cardC 37)
  let eQ : Q ≃* C 2 := mulEquivOfPrimeCardEq hQ (cardC 2)
  let e' := e.trans (SemidirectProduct.congr' (φ₁ := φ) eP eQ)
  rcases cyclic_action_cases (by norm_num)
    (MonoidHom.comp (MulAut.congr eP) (φ.comp eQ.symm)) inversion_sq root37 with hφ | hφ
  · exact ⟨0, ⟨e'.trans (sd_action_eq hφ)⟩⟩
  · exact ⟨1, ⟨e'.trans (sd_action_eq hφ)⟩⟩

theorem cover75 (A : Type) [Group A] (h : Nat.card A = 75) :
    ∃ i, Nonempty (A ≃* (models75 i).carrier) := by
  letI : Finite A := Nat.finite_of_card_ne_zero (by rw [h]; norm_num)
  letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨P, Q, φ, hP, hQ, ⟨e⟩⟩ := split_small (p := 5) (q := 3) (a := 2) (b := 1)
    h (by norm_num) (by decide) (by norm_num) (by norm_num)
  let eQ : Q ≃* C 3 := mulEquivOfPrimeCardEq hQ (cardC 3)
  rcases small_prime_square hP with heP | heP
  · obtain ⟨eP⟩ := heP
    change P ≃* C 25 at eP
    let e' := e.trans (SemidirectProduct.congr' (φ₁ := φ) eP eQ)
    exact ⟨0, ⟨e'.trans (sd_action_eq (cyclic_action25 _))⟩⟩
  · obtain ⟨eP⟩ := heP
    let eV := eP.trans (MulEquiv.prodMultiplicative (ZMod 5) (ZMod 5)).symm
    let e' := e.trans (SemidirectProduct.congr' (φ₁ := φ) eV eQ)
    rcases plane_action_cases (MonoidHom.comp
      (MulAut.congr eV) (φ.comp eQ.symm)) with hφ | hf
    · exact ⟨1, ⟨e'.trans (sd_action_eq hφ)⟩⟩
    · obtain ⟨f⟩ := hf
      exact ⟨2, ⟨e'.trans f⟩⟩

theorem cover76 (A : Type) [Group A] (h : Nat.card A = 76) :
    ∃ i, Nonempty (A ≃* (models76 i).carrier) := by
  letI : Finite A := Nat.finite_of_card_ne_zero (by rw [h]; norm_num)
  letI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨P, Q, φ, hP, hQ, ⟨e⟩⟩ := split_small (p := 19) (q := 2) (a := 1) (b := 2)
    h (by norm_num) (by decide) (by norm_num) (by norm_num)
  let eP : P ≃* C 19 := mulEquivOfPrimeCardEq hP (cardC 19)
  rcases small_prime_square hQ with heQ | heQ
  · obtain ⟨eQ⟩ := heQ
    change Q ≃* C 4 at eQ
    let e' := e.trans (SemidirectProduct.congr' (φ₁ := φ) eP eQ)
    rcases cyclic_action_cases (by norm_num)
      (MonoidHom.comp (MulAut.congr eP) (φ.comp eQ.symm)) (invert_four 19) root19 with hφ | hφ
    · exact ⟨0, ⟨e'.trans (sd_action_eq hφ)⟩⟩
    · exact ⟨1, ⟨e'.trans (sd_action_eq hφ)⟩⟩
  · obtain ⟨eQ⟩ := heQ
    let e' := e.trans (SemidirectProduct.congr' (φ₁ := φ) eP eQ)
    rcases klein_action_cases
      (MonoidHom.comp (MulAut.congr eP) (φ.comp eQ.symm)) with hφ | hf
    · exact ⟨2, ⟨e'.trans (sd_action_eq hφ)⟩⟩
    · obtain ⟨f⟩ := hf
      exact ⟨3, ⟨e'.trans f⟩⟩

theorem numGroups74 : numGroups 74 = 2 := by
  refine count_models (by norm_num) (fun i => (models74 i).carrier) ?_ cover74 ?_
  · intro i
    fin_cases i <;> change Nat.card (SemidirectProduct (C 37) (C 2) _) = 74
    all_goals simp
  · intro i j ⟨e⟩
    have h := (models74_comm i).symm.trans ((count_comm_invariant e).trans (models74_comm j))
    fin_cases i <;> fin_cases j <;> simp_all

theorem numGroups75 : numGroups 75 = 3 := by
  refine count_models (by norm_num) (fun i => (models75 i).carrier) ?_ cover75 ?_
  · intro i
    fin_cases i
    · change Nat.card (SemidirectProduct (C 25) (C 3) 1) = 75
      simp
    · change Nat.card (SemidirectProduct (Multiplicative V) (C 3) 1) = 75
      simp
    · change Nat.card (SemidirectProduct (Multiplicative V) (C 3) planeAction) = 75
      simp
  · intro i j ⟨e⟩
    have hc := (models75_comm i).symm.trans ((count_comm_invariant e).trans (models75_comm j))
    have hp := (models75_pow i).symm.trans ((count_pow_invariant e 15).trans (models75_pow j))
    fin_cases i <;> fin_cases j <;> simp_all

theorem numGroups76 : numGroups 76 = 4 := by
  refine count_models (by norm_num) (fun i => (models76 i).carrier) ?_ cover76 ?_
  · intro i
    fin_cases i
    · change Nat.card (SemidirectProduct (C 19) (C 4) 1) = 76
      simp
    · change Nat.card (SemidirectProduct (C 19) (C 4) (invert4 19)) = 76
      simp
    · change Nat.card (SemidirectProduct (C 19) K 1) = 76
      simp [K, Nat.card_prod]
    · change Nat.card (SemidirectProduct (C 19) K invertV) = 76
      simp [K, Nat.card_prod]
  · intro i j ⟨e⟩
    have hc := (models76_comm i).symm.trans ((count_comm_invariant e).trans (models76_comm j))
    have hp := (models76_pow i).symm.trans ((count_pow_invariant e 38).trans (models76_pow j))
    fin_cases i <;> fin_cases j <;> simp_all

end OMA.A373650

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373650.main) := by
  intro h
  have hterm : OMA.S_oeis_a373650.isTerm 72 :=
    ⟨OMA.A373650.numGroups_prime (by norm_num), OMA.A373650.numGroups74,
      OMA.A373650.numGroups75, OMA.A373650.numGroups76⟩
  exact h 72 37 hterm (by norm_num) (by norm_num) (by norm_num)

