import OMAStatements.S_mo_308984
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

namespace OMA.S_mo_308984.FactorSystem

open scoped commutatorElement

universe u v w

variable {G : Type u} {A : Type v} {B : Type w} [Group G] [CommGroup A] [CommGroup B]

private def pair (D : FactorSystem G A) (g : G) (a : A) : D.Total := (g, a)

private theorem pair_mul (D : FactorSystem G A) (g h : G) (a b : A) :
    D.pair g a * D.pair h b = D.pair (g * D.act a h * D.factor a b) (a * b) := rfl

private def embed (D : FactorSystem G A) : G →* D.Total where
  toFun g := D.pair g 1
  map_one' := rfl
  map_mul' g h := by
    change D.pair (g * h) 1 = D.pair g 1 * D.pair h 1
    rw [pair_mul]
    simp [D.act_one, D.factor_one_left]

private def proj (D : FactorSystem G A) : D.Total →* A where
  toFun x := (show G × A from x).2
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem pair_eq (D : FactorSystem G A) {g h : G} {a b : A}
    (e : D.pair g a = D.pair h b) : g = h :=
  congrArg (fun x : D.Total => (show G × A from x).1) e

private theorem embed_injective (D : FactorSystem G A) : Function.Injective D.embed :=
  fun _ _ h => D.pair_eq h

private theorem range_embed (D : FactorSystem G A) : D.embed.range = D.proj.ker := by
  ext x
  obtain ⟨g, a⟩ := x
  change (∃ h, D.pair h 1 = D.pair g a) ↔ a = 1
  constructor
  · rintro ⟨h, e⟩
    exact (congrArg D.proj e).symm
  · rintro rfl
    exact ⟨g, rfl⟩

private theorem embed_mul_pair (D : FactorSystem G A) (g h : G) (a : A) :
    D.embed g * D.pair h a = D.pair (g * h) a := by
  change D.pair g 1 * D.pair h a = _
  rw [pair_mul]
  simp [D.act_one, D.factor_one_left]

private theorem pair_mul_embed (D : FactorSystem G A) (g h : G) (a : A) :
    D.pair g a * D.embed h = D.pair (g * D.act a h) a := by
  change D.pair g a * D.pair h 1 = _
  rw [pair_mul]
  simp [D.factor_one_right]

private theorem commutator_pair (D : FactorSystem G A) (g h : G) (a b : A) :
    ⁅D.pair g a, D.pair h b⁆ =
      D.embed ((g * D.act a h * D.factor a b) * (h * D.act b g * D.factor b a)⁻¹) := by
  have comm_eq (x y : D.Total) : ⁅x, y⁆ = (x * y) * (y * x)⁻¹ := by
    rw [commutatorElement_def, mul_inv_rev, mul_assoc]
  rw [comm_eq, pair_mul, pair_mul, mul_comm b a, mul_inv_eq_iff_eq_mul, embed_mul_pair,
    inv_mul_cancel_right]

private theorem map_closure_values (D : FactorSystem G A) :
    (Subgroup.closure D.commutatorValues).map D.embed = commutator D.Total := by
  rw [MonoidHom.map_closure, commutator_eq_closure]
  congr 1
  ext x
  change (∃ y ∈ D.commutatorValues, D.embed y = x) ↔ x ∈ commutatorSet D.Total
  rw [mem_commutatorSet_iff]
  constructor
  · rintro ⟨_, ⟨g, h, a, b, rfl⟩, rfl⟩
    exact ⟨D.pair g a, D.pair h b, D.commutator_pair g h a b⟩
  · rintro ⟨⟨g, a⟩, ⟨h, b⟩, rfl⟩
    exact ⟨_, ⟨g, h, a, b, rfl⟩, (D.commutator_pair g h a b).symm⟩

private theorem generates_iff (D : FactorSystem G A) :
    D.Generates ↔ D.embed.range = commutator D.Total := by
  unfold Generates
  rw [← D.map_closure_values, MonoidHom.range_eq_map]
  exact (Subgroup.map_injective D.embed_injective).eq_iff.symm.trans eq_comm

private theorem map_derived {H K : Type*} [Group H] [Group K] (e : H ≃* K) :
    (commutator H).map e.toMonoidHom = commutator K := by
  rw [map_commutator_eq, MonoidHom.range_eq_top.mpr e.surjective, commutator_def]

private noncomputable def derivedEquiv {H K : Type*} [Group H] [Group K] (e : H ≃* K) :
    commutator H ≃* commutator K :=
  ((commutator H).equivMapOfInjective e.toMonoidHom e.injective).trans
    (MulEquiv.subgroupCongr (map_derived e))

private theorem derivedEquiv_apply {H K : Type*} [Group H] [Group K] (e : H ≃* K)
    (x : commutator H) : (derivedEquiv e x : K) = e x := rfl

private noncomputable def kernelEquiv (D : FactorSystem G A) (hD : D.Generates) :
    G ≃* commutator D.Total :=
  (MonoidHom.ofInjective D.embed_injective).trans
    (MulEquiv.subgroupCongr (D.generates_iff.mp hD))

private theorem kernelEquiv_apply (D : FactorSystem G A) (hD : D.Generates) (g : G) :
    (D.kernelEquiv hD g : D.Total) = D.embed g := rfl

section Extension

variable {H : Type*} [Group H] (S : GroupExtension G H A)

private noncomputable def sectionOf (a : A) : H := by
  classical
  exact if a = 1 then 1 else (S.rightHom_surjective a).choose

private theorem sectionOf_one : sectionOf S 1 = 1 := by
  classical
  simp [sectionOf]

private theorem proj_sectionOf (a : A) : S.rightHom (sectionOf S a) = a := by
  classical
  unfold sectionOf
  split
  · next h => simp [h]
  · exact (S.rightHom_surjective a).choose_spec

private noncomputable def factorOf (a b : A) : G :=
  (MonoidHom.ofInjective S.inl_injective).symm
    ⟨sectionOf S a * sectionOf S b * (sectionOf S (a * b))⁻¹, by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      simp only [map_mul, map_inv, proj_sectionOf, mul_inv_cancel]⟩

private theorem inl_factorOf (a b : A) :
    S.inl (factorOf S a b) = sectionOf S a * sectionOf S b * (sectionOf S (a * b))⁻¹ :=
  MonoidHom.apply_ofInjective_symm _ _

private noncomputable def ofExtension : FactorSystem G A where
  act a := S.conjAct (sectionOf S a)
  factor := factorOf S
  act_one := by rw [sectionOf_one, map_one]
  factor_one_left a := S.inl_injective (by simp [inl_factorOf, sectionOf_one])
  factor_one_right a := S.inl_injective (by simp [inl_factorOf, sectionOf_one])
  twist a b g := S.inl_injective (by
    simp only [map_mul, S.inl_conjAct_comm, inl_factorOf]
    group)
  cocycle a b c := S.inl_injective (by
    simp only [map_mul, S.inl_conjAct_comm, inl_factorOf, mul_assoc a b c]
    group)

private noncomputable def chartHom : (ofExtension S).Total →* H where
  toFun x :=
    let p : G × A := x
    S.inl p.1 * sectionOf S p.2
  map_one' := by
    change S.inl 1 * sectionOf S 1 = 1
    simp [sectionOf_one]
  map_mul' := by
    rintro ⟨g, a⟩ ⟨h, b⟩
    change S.inl (g * S.conjAct (sectionOf S a) h * factorOf S a b) * sectionOf S (a * b) =
      (S.inl g * sectionOf S a) * (S.inl h * sectionOf S b)
    simp only [map_mul, S.inl_conjAct_comm, inl_factorOf]
    group

private theorem proj_chartHom (g : G) (a : A) :
    S.rightHom (chartHom S ((ofExtension S).pair g a)) = a := by
  change S.rightHom (S.inl g * sectionOf S a) = a
  simp [proj_sectionOf]

private theorem chartHom_embed (g : G) : chartHom S ((ofExtension S).embed g) = S.inl g := by
  change S.inl g * sectionOf S 1 = S.inl g
  simp [sectionOf_one]

private theorem chartHom_bijective : Function.Bijective (chartHom S) := by
  constructor
  · rintro ⟨g, a⟩ ⟨h, b⟩ he
    have hab : a = b := by
      have hp := congrArg S.rightHom he
      change S.rightHom (chartHom S ((ofExtension S).pair g a)) =
        S.rightHom (chartHom S ((ofExtension S).pair h b)) at hp
      simpa only [proj_chartHom] using hp
    subst b
    change S.inl g * sectionOf S a = S.inl h * sectionOf S a at he
    exact congrArg (fun x => (x, a)) (S.inl_injective (mul_right_cancel he))
  · intro y
    let a := S.rightHom y
    have hy : y * (sectionOf S a)⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, proj_sectionOf]
      exact mul_inv_cancel a
    obtain ⟨g, hg⟩ := hy
    refine ⟨(ofExtension S).pair g a, ?_⟩
    change S.inl g * sectionOf S a = y
    rw [hg, inv_mul_cancel_right]

end Extension

private theorem classification (G : Type u) (H : Type v) [Group G] [Group H] :
    Nonempty (G ≃* commutator H) ↔
      ∃ (A : Type v) (aGroup : CommGroup A), letI := aGroup
        ∃ D : FactorSystem G A, D.Generates ∧ Nonempty (D.Total ≃* H) := by
  constructor
  · rintro ⟨e⟩
    let S : GroupExtension G H (Abelianization H) :=
      { inl := (commutator H).subtype.comp e.toMonoidHom
        rightHom := Abelianization.of
        inl_injective := Subtype.coe_injective.comp e.injective
        range_inl_eq_ker_rightHom := by
          rw [Abelianization.ker_of]
          ext x
          change (∃ g, (e g : H) = x) ↔ x ∈ commutator H
          constructor
          · rintro ⟨g, rfl⟩
            exact (e g).property
          · intro hx
            obtain ⟨g, hg⟩ := e.surjective ⟨x, hx⟩
            exact ⟨g, congrArg Subtype.val hg⟩
        rightHom_surjective := QuotientGroup.mk_surjective }
    let D := ofExtension S
    let F := MulEquiv.ofBijective (chartHom S) (chartHom_bijective S)
    refine ⟨Abelianization H, inferInstance, D, D.generates_iff.mpr ?_, ⟨F⟩⟩
    apply Subgroup.map_injective (f := F.toMonoidHom) F.injective
    rw [map_derived F]
    have hcomp : F.toMonoidHom.comp D.embed = S.inl := MonoidHom.ext (chartHom_embed S)
    rw [MonoidHom.range_eq_map, Subgroup.map_map, hcomp, ← MonoidHom.range_eq_map,
      S.range_inl_eq_ker_rightHom]
    exact Abelianization.ker_of H
  · rintro ⟨A, aGroup, D, hD, ⟨e⟩⟩
    exact ⟨(D.kernelEquiv hD).trans (derivedEquiv e)⟩

private def quotientEquiv (D : FactorSystem G A) (hD : D.Generates) :
    Abelianization D.Total ≃* A :=
  (QuotientGroup.quotientMulEquivOfEq ((D.generates_iff.mp hD).symm.trans D.range_embed)).trans
    (QuotientGroup.quotientKerEquivOfRightInverse D.proj (D.pair 1) fun _ => rfl)

private theorem quotientEquiv_apply (D : FactorSystem G A) (hD : D.Generates) (x : D.Total) :
    D.quotientEquiv hD (Abelianization.of x) = D.proj x := rfl

private theorem related_iff (D : FactorSystem G A) (E : FactorSystem G B)
    (hD : D.Generates) (hE : E.Generates) :
    Nonempty (D.Total ≃* E.Total) ↔ D.Related E := by
  constructor
  · rintro ⟨e⟩
    let f := (D.kernelEquiv hD).trans ((derivedEquiv e).trans (E.kernelEquiv hE).symm)
    let q := (D.quotientEquiv hD).symm.trans (e.abelianizationCongr.trans (E.quotientEquiv hE))
    let t (a : A) := (show G × B from e (D.pair 1 a)).1
    have hf (g : G) : e (D.embed g) = E.embed (f g) := by
      have h := (E.kernelEquiv hE).apply_symm_apply (derivedEquiv e (D.kernelEquiv hD g))
      change e (D.embed g) = E.embed ((E.kernelEquiv hE).symm (derivedEquiv e (D.kernelEquiv hD g)))
      simpa only [kernelEquiv_apply, derivedEquiv_apply] using (congrArg Subtype.val h).symm
    have hq (x : D.Total) : E.proj (e x) = q (D.proj x) := by
      change _ = E.quotientEquiv hE (e.abelianizationCongr ((D.quotientEquiv hD).symm (D.proj x)))
      have hx : (D.quotientEquiv hD).symm (D.proj x) = Abelianization.of x :=
        (D.quotientEquiv hD).symm_apply_eq.mpr (D.quotientEquiv_apply hD x).symm
      rw [hx, abelianizationCongr_of, quotientEquiv_apply]
    have ht (a : A) : e (D.pair 1 a) = E.pair (t a) (q a) :=
      Prod.ext rfl (hq (D.pair 1 a))
    have hcoord (g : G) (a : A) : e (D.pair g a) = E.pair (f g * t a) (q a) := by
      calc
        _ = e (D.embed g * D.pair 1 a) := by rw [embed_mul_pair, mul_one]
        _ = _ := by rw [map_mul, hf, ht, embed_mul_pair]
    refine ⟨f, q, t, E.pair_eq ((ht 1).symm.trans e.map_one), ?_, ?_⟩
    · intro a x
      have h : e (D.pair (D.act a x) a) = e (D.pair 1 a * D.embed x) := by
        rw [pair_mul_embed, one_mul]
      rw [hcoord, map_mul, ht, hf, pair_mul_embed] at h
      exact E.pair_eq h
    · intro a b
      have h : e (D.pair 1 a * D.pair 1 b) = e (D.pair (D.factor a b) (a * b)) := by
        rw [pair_mul, map_one, mul_one, one_mul]
      rw [map_mul, ht a, ht b, pair_mul, hcoord] at h
      exact (E.pair_eq h).symm
  · rintro ⟨f, q, t, _, htwist, hfactor⟩
    refine ⟨{
      toFun x :=
        let p : G × A := x
        E.pair (f p.1 * t p.2) (q p.2)
      invFun y :=
        let p : G × B := y
        D.pair (f.symm (p.1 * (t (q.symm p.2))⁻¹)) (q.symm p.2)
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_ }⟩
    · rintro ⟨g, a⟩
      change D.pair (f.symm (f g * t a * (t (q.symm (q a)))⁻¹)) (q.symm (q a)) = D.pair g a
      simp
    · rintro ⟨g, b⟩
      change E.pair (f (f.symm (g * (t (q.symm b))⁻¹)) * t (q.symm b)) (q (q.symm b)) =
        E.pair g b
      simp
    · rintro ⟨g, a⟩ ⟨h, b⟩
      change E.pair (f (g * D.act a h * D.factor a b) * t (a * b)) (q (a * b)) =
        E.pair (f g * t a) (q a) * E.pair (f h * t b) (q b)
      rw [pair_mul, map_mul q]
      apply congrArg (fun k => E.pair k (q a * q b))
      calc
        _ = f g * f (D.act a h) * (f (D.factor a b) * t (a * b)) := by
          simp only [map_mul, mul_assoc]
        _ = f g * (f (D.act a h) * t a) * E.act (q a) (t b) * E.factor (q a) (q b) := by
          rw [hfactor]
          simp only [mul_assoc]
        _ = _ := by rw [htwist]; simp only [map_mul, mul_assoc]

end OMA.S_mo_308984.FactorSystem

open OMA.S_mo_308984.FactorSystem in
theorem OMA.solution : type_of% @OMA.S_mo_308984.main := by
  intro G hG
  refine ⟨?_, ?_, ?_⟩
  · intro H hH
    exact classification G H
  · intro A B hA hB D E
    exact related_iff D E
  · intro A hA D
    exact Prod.finite_iff
