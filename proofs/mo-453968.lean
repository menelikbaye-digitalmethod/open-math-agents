import OMAStatements.S_mo_453968
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Algebra.Group.ULift
import Mathlib.Tactic.Group

open scoped Pointwise
open Function

namespace OMA.S_mo_453968

noncomputable section

/- A compression of a subgroup extends independently to every right coset. -/
private theorem amenable_subgroup {G : Type*} [Group G] (H : Subgroup G)
    (hG : Amenable G) : Amenable H := by
  classical
  rintro ⟨f, hf, hfin⟩
  let q (g : G) : G ⧸ H := (g⁻¹ : G)
  let r (a : G ⧸ H) : G := a.out⁻¹
  have hcos (g : G) : g * (r (q g))⁻¹ ∈ H := by
    have h := Quotient.out_eq' (q g)
    simpa [r] using QuotientGroup.eq.mp h.symm
  let h (g : G) : H := ⟨g * (r (q g))⁻¹, hcos g⟩
  let F (p : Bool × G) : G := (f (p.1, h p.2) : G) * r (q p.2)
  have hFq (p : Bool × G) : q (F p) = q p.2 := by
    rw [show q (F p) = (↑((r (q p.2))⁻¹ * (f (p.1, h p.2) : G)⁻¹) : G ⧸ H) by
      simp [q, F]]
    exact (QuotientGroup.eq.mpr (by simp [r, mul_assoc])).trans
      (Quotient.out_eq' _)
  apply hG
  refine ⟨F, ?_, ?_⟩
  · intro p p' eq
    have hq : q p.2 = q p'.2 := by simpa only [hFq] using congrArg q eq
    have he : f (p.1, h p.2) = f (p'.1, h p'.2) := by
      apply Subtype.ext
      apply mul_right_cancel (b := r (q p.2))
      simpa only [F, ← hq] using eq
    have hp := hf he
    exact Prod.ext (congrArg (Prod.fst : Bool × H → Bool) hp) (mul_right_cancel (b := (r (q p.2))⁻¹)
      (by simpa only [h, ← hq] using congrArg (fun a : Bool × H => (a.2 : G)) hp))
  · refine (hfin.image ((↑) : H → G)).subset ?_
    rintro _ ⟨p, rfl⟩
    refine ⟨f (p.1, h p.2) * (h p.2)⁻¹, ⟨(p.1, h p.2), rfl⟩, ?_⟩
    change (f (p.1, h p.2) : G) * (p.2 * (r (q p.2))⁻¹)⁻¹ = F p * p.2⁻¹
    simp [F, mul_assoc]

/- Lift the finite translation set to obtain a compression of the domain. -/
private theorem amenable_image {G Q : Type*} [Group G] [Group Q]
    (π : G →* Q) (hπ : Surjective π) (hG : Amenable G) : Amenable Q := by
  rintro ⟨f, hf, hfin⟩
  let lift (q : Q) := (hπ q).choose
  have hlift (q : Q) : π (lift q) = q := (hπ q).choose_spec
  let d (p : Bool × G) : Q := f (p.1, π p.2) * (π p.2)⁻¹
  let F (p : Bool × G) : G := lift (d p) * p.2
  have hF (p : Bool × G) : π (F p) = f (p.1, π p.2) := by
    simp [F, d, hlift]
  apply hG
  refine ⟨F, ?_, ?_⟩
  · intro a b h
    have e := hf (by simpa only [hF] using congrArg π h)
    have ed : d a = d b := congrArg (fun p : Bool × Q => f p * p.2⁻¹) e
    exact Prod.ext (congrArg (Prod.fst : Bool × Q → Bool) e)
      (mul_left_cancel (a := lift (d b)) (by simpa only [F, ed] using h))
  · refine (hfin.image lift).subset ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨d p, ⟨(p.1, π p.2), rfl⟩, by simp [F]⟩

private theorem amenable_of_finite_containment {G : Type*} [Group G]
    (h : ∀ S : Set G, S.Finite → ∃ H : Subgroup G, Finite H ∧ S ⊆ H) : Amenable G := by
  rintro ⟨f, hf, hs⟩
  obtain ⟨H, hH, hsub⟩ := h _ hs
  have hmem (p : Bool × H) : f (p.1, p.2) ∈ H := by
    have hh : f (p.1, p.2) * (p.2 : G)⁻¹ ∈ H := hsub ⟨(p.1, p.2), rfl⟩
    simpa using H.mul_mem hh p.2.property
  let F (p : Bool × H) : H := ⟨f (p.1, p.2), hmem p⟩
  have hF : Injective F := by
    intro a b eq
    have h' := hf (congrArg Subtype.val eq)
    exact Prod.ext (congrArg (Prod.fst : Bool × G → Bool) h') (Subtype.ext (congrArg Prod.snd h'))
  have hc := Nat.card_le_card_of_injective F hF
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hc
  have hp : Nat.card H ≠ 0 := Nat.card_ne_zero.mpr ⟨inferInstance, hH⟩
  omega

private def signedGenerator {ι : Type*} (a : ι × Bool) : FreeGroup ι :=
  FreeGroup.mk [a]

private theorem signedGenerator_pos {ι : Type*} (i : ι) :
    signedGenerator (i, true) = FreeGroup.of i := rfl

private theorem signedGenerator_neg {ι : Type*} (i : ι) :
    signedGenerator (i, false) = (FreeGroup.of i)⁻¹ := rfl

private theorem word_prefix {ι : Type*} [DecidableEq ι] (a : ι × Bool) (w : FreeGroup ι)
    (h : w.toWord.head? ≠ some (a.1, !a.2)) :
    (signedGenerator a * w).toWord = a :: w.toWord := by
  have hr : FreeGroup.IsReduced (a :: w.toWord) := by
    have hw : FreeGroup.IsReduced w.toWord := FreeGroup.isReduced_toWord
    cases he : w.toWord with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons b l =>
      rw [FreeGroup.isReduced_cons_cons]
      refine ⟨?_, he ▸ hw⟩
      intro hab
      by_contra hsign
      apply h
      simp only [he, List.head?_cons, Option.some.injEq]
      exact Prod.ext hab.symm (by
        have := Bool.eq_not_of_ne (Ne.symm hsign)
        exact this)
  have hs : (signedGenerator a).toWord = [a] := FreeGroup.IsReduced.singleton.reduce_eq
  rw [FreeGroup.toWord_mul, hs, List.singleton_append]
  exact hr.reduce_eq

/- Each copy is sent to words starting in its chosen generator, with either sign. -/
private theorem nonamenable_free {ι : Type*} [Nontrivial ι] : ¬ Amenable (FreeGroup ι) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  let i (c : Bool) : ι := if c then a else b
  have hi : Injective i := by
    intro c d h
    cases c <;> cases d <;> simp_all [i, Ne.symm hab]
  let F (p : Bool × FreeGroup ι) : FreeGroup ι :=
    if p.2.toWord.head? = some (i p.1, false) then p.2
    else signedGenerator (i p.1, true) * p.2
  have hhead (p : Bool × FreeGroup ι) : ∃ s, (F p).toWord.head? = some (i p.1, s) := by
    by_cases h : p.2.toWord.head? = some (i p.1, false)
    · exact ⟨false, by simp [F, h]⟩
    · exact ⟨true, by simp [F, h, word_prefix (i p.1, true) p.2 h]⟩
  intro hA
  apply hA
  refine ⟨F, ?_, ?_⟩
  · intro p q eq
    obtain ⟨s, hs⟩ := hhead p
    obtain ⟨t, ht⟩ := hhead q
    have hb : p.1 = q.1 := hi (congrArg Prod.fst (Option.some.inj (hs.symm.trans
      ((congrArg (fun x : FreeGroup ι => x.toWord.head?) eq).trans ht))))
    refine Prod.ext hb ?_
    by_cases hp : p.2.toWord.head? = some (i p.1, false) <;>
      by_cases hq : q.2.toWord.head? = some (i q.1, false)
    · simpa [F, hp, hq] using eq
    · have he := congrArg (fun x : FreeGroup ι => x.toWord.head?) eq
      simp [F, hp, hq, word_prefix (i q.1, true) q.2 hq, hb] at he
    · have he := congrArg (fun x : FreeGroup ι => x.toWord.head?) eq
      rw [show F p = signedGenerator (i p.1, true) * p.2 from if_neg hp,
        show F q = q.2 from if_pos hq, word_prefix (i p.1, true) p.2 hp, hq, hb] at he
      cases he
    · exact mul_left_cancel (by simpa only [F, if_neg hp, if_neg hq, hb] using eq)
  · apply (Set.toFinite ({1, signedGenerator (a, true), signedGenerator (b, true)} :
      Set (FreeGroup ι))).subset
    rintro _ ⟨⟨c, w⟩, rfl⟩
    by_cases h : w.toWord.head? = some (i c, false)
    · simp [F, h]
    · simp only [F, if_neg h]
      cases c <;> simp [i]

private theorem free_center_trivial {ι : Type*} [Nontrivial ι] {w : FreeGroup ι}
    (hw : ∀ g : FreeGroup ι, Commute g w) : w = 1 := by
  classical
  cases he : w.toWord with
  | nil => exact FreeGroup.toWord_eq_nil_iff.mp he
  | cons a l =>
    obtain ⟨i, hi⟩ := exists_ne a.1
    let s : Bool := !((w⁻¹.toWord.head?.map Prod.snd).getD true)
    have hn : w⁻¹.toWord.head? ≠ some (i, s) := by
      intro h
      have hs : (!((w⁻¹.toWord.head?.map Prod.snd).getD true)) = !s := by
        rw [h]
        rfl
      exact (show ∀ b : Bool, b ≠ !b by decide) s hs
    let g := signedGenerator (i, s)
    have hg : g⁻¹ = signedGenerator (i, !s) := by
      cases h : s <;> simp [g, h, signedGenerator_pos, signedGenerator_neg]
    have hl : (g * w).toWord = (i, s) :: w.toWord := by
      apply word_prefix
      intro h
      simp only [he, List.head?_cons, Option.some.injEq] at h
      exact hi (congrArg Prod.fst h).symm
    have hr : (w * g).toWord = w.toWord ++ [(i, s)] := by
      have hh : (g⁻¹ * w⁻¹).toWord = (i, !s) :: w⁻¹.toWord := by
        rw [hg]
        exact word_prefix _ _ (by simpa using hn)
      rw [← inv_inv (w * g), FreeGroup.toWord_inv, mul_inv_rev, hh,
        FreeGroup.invRev_cons, ← FreeGroup.toWord_inv, inv_inv]
      simp [FreeGroup.invRev]
    have h := congrArg List.head? (hl.symm.trans ((congrArg FreeGroup.toWord (hw g).eq).trans hr))
    simp only [he, List.cons_append, List.head?_cons, Option.some.injEq] at h
    exact (hi (congrArg Prod.fst h)).elim

private theorem cyclic_of_subsingleton_free {ι : Type*} [Subsingleton ι] :
    IsCyclic (FreeGroup ι) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    refine ⟨1, fun x => ?_⟩
    have hx : x = 1 := by
      induction x using FreeGroup.induction_on with
      | C1 => rfl
      | of a => exact isEmptyElim a
      | inv_of a => exact isEmptyElim a
      | mul a b ha hb => simp [ha, hb]
    simp [hx]
  | inr h =>
    let i := Classical.choice h
    refine ⟨FreeGroup.of i, fun x => ?_⟩
    change x ∈ Subgroup.zpowers (FreeGroup.of i)
    induction x using FreeGroup.induction_on with
    | C1 => exact Subgroup.one_mem _
    | of a =>
      rw [Subsingleton.elim a i]
      exact Subgroup.mem_zpowers _
    | inv_of a =>
      rw [Subsingleton.elim a i]
      exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
    | mul a b ha hb => exact Subgroup.mul_mem _ ha hb

private theorem free_cyclic_of_amenable {G : Type*} [Group G] [IsFreeGroup G]
    (hA : Amenable G) : IsCyclic G := by
  obtain ⟨ι, ⟨basis⟩⟩ := IsFreeGroup.nonempty_basis (G := G)
  have h := amenable_image basis.repr.toMonoidHom basis.repr.surjective hA
  have : Subsingleton ι := not_nontrivial_iff_subsingleton.mp
    (fun ht => @nonamenable_free ι ht h)
  have : IsCyclic (FreeGroup ι) := cyclic_of_subsingleton_free
  exact isCyclic_of_surjective basis.repr.symm.toMonoidHom basis.repr.symm.surjective

private theorem free_cyclic_of_center {G : Type*} [Group G] [IsFreeGroup G]
    {w : G} (hn : w ≠ 1) (hw : ∀ g : G, Commute g w) : IsCyclic G := by
  obtain ⟨ι, ⟨basis⟩⟩ := IsFreeGroup.nonempty_basis (G := G)
  have : Subsingleton ι := not_nontrivial_iff_subsingleton.mp (by
    intro ht
    have hh (g : FreeGroup ι) : Commute g (basis.repr w) := by
      obtain ⟨x, rfl⟩ := basis.repr.surjective g
      exact (hw x).map basis.repr.toMonoidHom
    exact hn (basis.repr.injective ((@free_center_trivial ι ht _ hh).trans
      (map_one basis.repr).symm)))
  have : IsCyclic (FreeGroup ι) := cyclic_of_subsingleton_free
  exact isCyclic_of_surjective basis.repr.symm.toMonoidHom basis.repr.symm.surjective

private theorem centralizer_cyclic {ι : Type*} {w : FreeGroup ι} (hn : w ≠ 1) :
    IsCyclic (Subgroup.centralizer ({w} : Set (FreeGroup ι))) := by
  let C := Subgroup.centralizer ({w} : Set (FreeGroup ι))
  let z : C := ⟨w, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl w).eq⟩
  apply free_cyclic_of_center (w := z) (fun h => hn (congrArg Subtype.val h))
  intro g
  exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp g.property)

private theorem cyclic_subgroup_commute {G : Type*} [Group G] (A : Subgroup G)
    [IsCyclic A] {a b : G} (ha : a ∈ A) (hb : b ∈ A) : Commute a b :=
  (show Commute (⟨a, ha⟩ : A) (⟨b, hb⟩ : A) from
    (IsMulCommutative.is_comm.comm _ _)).map A.subtype

private theorem conj_mem_conjugate {G : Type*} [Group G] (A : Subgroup G)
    {x : G} (hx : x ∈ A) (g : G) : g * x * g⁻¹ ∈ ConjAct.toConjAct g • A := by
  simpa only [← ConjAct.toConjAct_smul] using Subgroup.smul_mem_pointwise_smul_iff.mpr hx

private theorem conj_map {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (A : Subgroup G) (g : G) :
    (ConjAct.toConjAct g • A).map f = ConjAct.toConjAct (f g) • A.map f := by
  simp [Subgroup.pointwise_smul_def]
  ext x
  simp [ConjAct.toConjAct_smul]

private theorem conj_comap {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (A : Subgroup Q) (g : G) :
    ConjAct.toConjAct g • A.comap f = (ConjAct.toConjAct (f g) • A).comap f := by
  ext x
  simp only [Subgroup.mem_comap, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ConjAct.smul_def, map_mul, map_inv, ConjAct.ofConjAct_toConjAct]

private theorem commensurated_comap {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (A : Subgroup Q) (hA : Commensurated A) : Commensurated (A.comap f) := by
  intro g
  rw [conj_comap]
  exact ⟨Subgroup.relIndex_comap_ne_zero f (hA (f g)).1,
    Subgroup.relIndex_comap_ne_zero f (hA (f g)).2⟩

private theorem commensurated_map {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hf : Surjective f) (A : Subgroup G) (hA : Commensurated A) :
    Commensurated (A.map f) := by
  have h {B C : Subgroup G} (hBC : B.relIndex C ≠ 0) :
      (B.map f).relIndex (C.map f) ≠ 0 := by
    rw [← Subgroup.relIndex_comap]
    exact mt (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map f B)) hBC
  rintro q
  obtain ⟨g, rfl⟩ := hf q
  rw [← conj_map]
  exact ⟨h (hA g).1, h (hA g).2⟩

private theorem amenable_of_injective {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hf : Injective f) (hQ : Amenable Q) : Amenable G := by
  let e := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  exact amenable_image e.symm.toMonoidHom e.symm.surjective (amenable_subgroup f.range hQ)

private abbrev Free := FreeGroup Bool

/- Commensuration forces the centralizer of a nonidentity element to be normal.
Conjugation on that cyclic centralizer then kills every commutator. -/
private theorem free_commensurated_amenable_bot (C : Subgroup Free)
    (hA : Amenable C) (hC : Commensurated C) : C = ⊥ := by
  classical
  by_contra hn
  obtain ⟨⟨x, hx⟩, hxn⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hn
  have hnx : x ≠ 1 := fun e => hxn (Subtype.ext e)
  have : IsCyclic C := free_cyclic_of_amenable hA
  have hconj (g : Free) : Commute (g * x * g⁻¹) x := by
    let y := g * x * g⁻¹
    have hy : y ≠ 1 := by simpa [y, ← mul_assoc] using hnx
    obtain ⟨n, hn, _, hmem⟩ :=
      Subgroup.exists_pow_mem_of_relIndex_ne_zero (hC g).2 (conj_mem_conjugate C hx g)
    let A := Subgroup.centralizer ({y ^ n} : Set Free)
    have : IsCyclic A := centralizer_cyclic
      (mt (pow_eq_one_iff_left hn.ne').mp hy)
    have hxy : x ∈ A := Subgroup.mem_centralizer_singleton_iff.mpr
      (cyclic_subgroup_commute C hx hmem.1).eq
    have hyy : y ∈ A := Subgroup.mem_centralizer_singleton_iff.mpr
      ((Commute.refl y).pow_right n).eq
    exact cyclic_subgroup_commute A hyy hxy
  let A := Subgroup.centralizer ({x} : Set Free)
  have : IsCyclic A := centralizer_cyclic hnx
  have hnormal : A.Normal := ⟨by
    intro z hz g
    let y := g * x * g⁻¹
    have hy : y ≠ 1 := by simpa [y, ← mul_assoc] using hnx
    let B := Subgroup.centralizer ({y} : Set Free)
    have : IsCyclic B := centralizer_cyclic hy
    have hz' : g * z * g⁻¹ ∈ B :=
      Subgroup.mem_centralizer_singleton_iff.mpr
        ((show Commute z x from Subgroup.mem_centralizer_singleton_iff.mp hz).map
          (MulAut.conj g).toMonoidHom).eq
    have hx' : x ∈ B := Subgroup.mem_centralizer_singleton_iff.mpr (hconj g).symm.eq
    exact Subgroup.mem_centralizer_singleton_iff.mpr (cyclic_subgroup_commute B hz' hx').eq⟩
  let action : Free →* MulAut A := MulAut.conjNormal
  have hc (g h : Free) : Commute (action g) (action h) := by
    obtain ⟨m, hm⟩ := (action g).toMonoidHom.map_cyclic
    obtain ⟨n, hn⟩ := (action h).toMonoidHom.map_cyclic
    apply MulEquiv.ext
    intro z
    change action g (action h z) = action h (action g z)
    simp only [MulEquiv.coe_toMonoidHom] at hm hn
    rw [hm, hn, hn, hm, ← zpow_mul, ← zpow_mul, mul_comm]
  let a : Free := FreeGroup.of false
  let b : Free := FreeGroup.of true
  let w := a * b * a⁻¹ * b⁻¹
  have hw : action w = 1 := by
    simp only [w, map_mul, map_inv]
    rw [(hc a b).eq]
    group
  let z : A := ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl x).eq⟩
  have hwA : w ∈ A := by
    have he := congrArg (fun f : MulAut A => (f z : Free)) hw
    simp only [action, MulAut.conjNormal_apply, MulAut.one_apply] at he
    exact Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp he)
  have hbad := (cyclic_subgroup_commute A hwA (hnormal.conj_mem w hwA a)).eq
  exact (show w * (a * w * a⁻¹) ≠ (a * w * a⁻¹) * w by
    dsimp only [a, b, w]
    decide) hbad

private abbrev Two := Multiplicative (ZMod 2)

private def tau : Two := Multiplicative.ofAdd 1

private theorem tau_ne_one : tau ≠ (1 : Two) := by decide

private theorem tau_mul_tau : tau * tau = 1 := by decide

private theorem two_cases (q : Two) : q = 1 ∨ q = tau := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  exact h (Multiplicative.toAdd q)

private theorem two_mul_self (q : Two) : q * q = 1 := by
  rcases two_cases q with rfl | rfl
  · simp
  · exact tau_mul_tau

private theorem two_inv (q : Two) : q⁻¹ = q :=
  inv_eq_of_mul_eq_one_left (two_mul_self q)

private def invertGenerators : Free →* Free :=
  FreeGroup.lift fun b => (FreeGroup.of b)⁻¹

private theorem invertGenerators_apply (b : Bool) :
    invertGenerators (FreeGroup.of b) = (FreeGroup.of b)⁻¹ := FreeGroup.lift_apply_of

private theorem invertGenerators_involutive : Involutive invertGenerators := by
  have h : invertGenerators.comp invertGenerators = MonoidHom.id Free := by
    apply FreeGroup.ext_hom
    intro b
    simp only [MonoidHom.comp_apply, invertGenerators_apply, map_inv, inv_inv, MonoidHom.id_apply]
  exact fun x => DFunLike.congr_fun h x

private def involution : MulAut Free :=
  { invertGenerators with
    invFun := invertGenerators
    left_inv := invertGenerators_involutive
    right_inv := invertGenerators_involutive }

private theorem involution_mul_self : involution * involution = 1 :=
  MulEquiv.ext invertGenerators_involutive

private def twoAction : Two →* MulAut Free where
  toFun q := if q = 1 then 1 else involution
  map_one' := if_pos rfl
  map_mul' q r := by
    rcases two_cases q with rfl | rfl <;> rcases two_cases r with rfl | rfl <;>
      simp [tau_ne_one, tau_mul_tau, involution_mul_self]

/- Both involutions below project to the same element of the order-two factor.
The parity of the first free generator distinguishes them. -/
private abbrev Lamp := SemidirectProduct Free Two twoAction

private def generatorParity : Free →* Two :=
  FreeGroup.lift fun b => if b then 1 else tau

private theorem parity_of (b : Bool) :
    generatorParity (FreeGroup.of b) = (if b then 1 else tau) := FreeGroup.lift_apply_of

private theorem parity_involution (w : Free) : generatorParity (involution w) = generatorParity w := by
  have h : generatorParity.comp invertGenerators = generatorParity := by
    apply FreeGroup.ext_hom
    intro b
    simp only [MonoidHom.comp_apply, invertGenerators_apply, map_inv, two_inv]
  exact DFunLike.congr_fun h w

private def parity : Lamp →* Two where
  toFun z := generatorParity z.left
  map_one' := map_one _
  map_mul' z w := by
    change generatorParity (z.left * twoAction z.right w.left) =
      generatorParity z.left * generatorParity w.left
    rw [map_mul]
    rcases two_cases z.right with h | h
    · simp [twoAction, h]
    · simp [twoAction, h, tau_ne_one, parity_involution]

private def lampRight : Lamp →* Two := SemidirectProduct.rightHom

private def lampInl : Free →* Lamp := SemidirectProduct.inl

private def t : Lamp := ⟨1, tau⟩

private def s : Lamp := ⟨FreeGroup.of false, tau⟩

private theorem t_mul_t : t * t = 1 := by
  apply SemidirectProduct.ext
  · simp [t]
  · exact tau_mul_tau

private theorem s_mul_s : s * s = 1 := by
  apply SemidirectProduct.ext
  · change FreeGroup.of false * twoAction tau (FreeGroup.of false) = 1
    simp only [twoAction, MonoidHom.coe_mk, OneHom.coe_mk, if_neg tau_ne_one]
    exact mul_inv_cancel _
  · exact tau_mul_tau

private theorem s_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_left s_mul_s

private theorem parity_t : parity t = 1 := map_one generatorParity

private theorem parity_s : parity s = tau := parity_of false

private theorem t_ne_one : t ≠ 1 := fun h => tau_ne_one (congrArg SemidirectProduct.right h)

private theorem lamp_right_injective (C : Subgroup Lamp) (hA : Amenable C)
    (hC : Commensurated C) : Set.InjOn lampRight C := by
  have hi : Injective lampInl := SemidirectProduct.inl_injective
  let D := C.comap lampInl
  let f : D →* C :=
    (lampInl.comp D.subtype).codRestrict C fun z => z.property
  have hf : Injective f := fun x y h => Subtype.ext (hi (congrArg Subtype.val h))
  have hD : D = ⊥ := free_commensurated_amenable_bot D
    (amenable_of_injective f hf hA) (commensurated_comap lampInl C hC)
  have hker (x : Lamp) (hx : x ∈ C) (hx₁ : lampRight x = 1) : x = 1 := by
    have he : lampInl x.left = x := SemidirectProduct.ext rfl hx₁.symm
    have hx₂ : x.left ∈ D := by change lampInl x.left ∈ C; rwa [he]
    rw [hD, Subgroup.mem_bot] at hx₂
    rw [← he, hx₂, map_one]
  intro x hx y hy h
  have hm : lampRight (x * y⁻¹) = 1 := by simp [h]
  exact mul_inv_eq_one.mp (hker (x * y⁻¹) (C.mul_mem hx (C.inv_mem hy)) hm)

private theorem lamp_torsion_free_kernel {z : Lamp} (hz : lampRight z = 1)
    (hsq : z * z = 1) : z = 1 := by
  have he : lampInl z.left = z := SemidirectProduct.ext rfl hz.symm
  rw [← he, ← map_mul] at hsq
  have h := (SemidirectProduct.inl_injective (φ := twoAction))
    (hsq.trans (map_one lampInl).symm)
  have hn : z.left = 1 := (sq_eq_one).mp (by simpa only [pow_two] using h)
  rw [← he, hn, map_one]

private theorem lamp_involution_fixed {z : Lamp} (hz : parity z = 1) (hz₂ : z * z = 1)
    (hc : Commute z s) : z = 1 := by
  rcases two_cases (lampRight z) with h | h
  · exact lamp_torsion_free_kernel h hz₂
  · have hr : lampRight (z * s) = 1 := by rw [map_mul, h]; exact tau_mul_tau
    have hp : (z * s) * (z * s) = 1 := by
      rw [← pow_two, hc.mul_pow, pow_two, pow_two, hz₂, s_mul_s, mul_one]
    have he : z = s⁻¹ := eq_inv_of_mul_eq_one_left (lamp_torsion_free_kernel (z := z * s) hr hp)
    rw [he, s_inv, parity_s] at hz
    exact (tau_ne_one hz).elim

private def tailSection : Two →* Lamp where
  toFun q := if q = 1 then 1 else s
  map_one' := if_pos rfl
  map_mul' q r := by
    rcases two_cases q with rfl | rfl <;> rcases two_cases r with rfl | rfl <;>
      simp [tau_ne_one, tau_mul_tau, s_mul_s]

private theorem tailSection_tau : tailSection tau = s := by
  change (if tau = 1 then 1 else s) = s
  exact if_neg tau_ne_one

private theorem parity_tailSection (q : Two) : parity (tailSection q) = q := by
  rcases two_cases q with rfl | rfl
  · simp
  · rw [tailSection_tau, parity_s]

/-- The lamp sequences have constant parity and are eventually equal to the corresponding
constant section. -/
private def globalGroup : Subgroup (ℕ → Lamp) where
  carrier := {f | (∀ i, parity (f i) = parity (f 0)) ∧
    ∃ N : ℕ, ∀ i ≥ N, f i = tailSection (parity (f 0))}
  one_mem' := by
    exact ⟨fun _ => rfl, ⟨0, by intro i hi; simp⟩⟩
  mul_mem' := by
    intro f g hf hg
    obtain ⟨hfp, Nf, hfN⟩ := hf
    obtain ⟨hgp, Ng, hgN⟩ := hg
    refine ⟨fun i => by simp [hfp i, hgp i], max Nf Ng, fun i hi => ?_⟩
    have h₁ := hfN i ((le_max_left _ _).trans hi)
    have h₂ := hgN i ((le_max_right _ _).trans hi)
    change f i * g i = tailSection (parity (f 0 * g 0))
    rw [h₁, h₂, map_mul, map_mul]
  inv_mem' := by
    intro f hf
    obtain ⟨hfp, Nf, hfN⟩ := hf
    refine ⟨fun i => by simp [hfp i], Nf, fun i hi => ?_⟩
    change (f i)⁻¹ = tailSection (parity (f 0)⁻¹)
    rw [hfN i hi, map_inv, map_inv]

private abbrev Global := ↥globalGroup

private def globalEval (i : ℕ) : Global →* Lamp :=
  (Pi.evalMonoidHom (fun _ : ℕ => Lamp) i).comp globalGroup.subtype

private def globalParity : Global →* Two := parity.comp (globalEval 0)

private theorem global_parity (f : Global) (i : ℕ) :
    parity (globalEval i f) = globalParity f := f.property.1 i

private theorem global_tail (f : Global) :
    ∃ N : ℕ, ∀ i ≥ N, globalEval i f = tailSection (globalParity f) := f.property.2

private def splice (i : ℕ) (x : Lamp) : Global :=
  ⟨fun j => if j = i then x else tailSection (parity x), by
    have hp (j : ℕ) :
        parity (if j = i then x else tailSection (parity x)) = parity x := by
      by_cases he : j = i <;> simp [he, parity_tailSection]
    refine ⟨fun j => (hp j).trans (hp 0).symm, i + 1, fun j hj => ?_⟩
    have he : j ≠ i := by omega
    change (if j = i then x else tailSection (parity x)) =
      tailSection (parity (if 0 = i then x else tailSection (parity x)))
    rw [if_neg he, hp 0]⟩

private theorem globalEval_surjective (i : ℕ) : Surjective (globalEval i) := by
  intro x
  exact ⟨splice i x, if_pos rfl⟩

private def globalFlip : Global :=
  ⟨fun _ => s, fun _ => rfl, 0, by intro i hi; rw [parity_s, tailSection_tau]⟩

private theorem global_countable : Countable Global := by
  have : Countable Free := (FreeGroup.toWord_injective (α := Bool)).countable
  have hLamp : Injective (fun z : Lamp => (z.left, z.right)) := fun _ _ h =>
    SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have : Countable Lamp := hLamp.countable
  let cutoff (f : Global) := (global_tail f).choose
  let code (f : Global) : Σ n : ℕ, (Fin n → Lamp) × Two :=
    ⟨cutoff f, fun i => globalEval i f, globalParity f⟩
  apply Function.Injective.countable (f := code)
  intro f g he
  have hn : cutoff f = cutoff g := congrArg Sigma.fst he
  have hgp : globalParity f = globalParity g := congrArg
    (fun x : Σ n : ℕ, (Fin n → Lamp) × Two => x.2.2) he
  apply Subtype.ext
  funext i
  change globalEval i f = globalEval i g
  by_cases hi : i < cutoff f
  · let get (x : Σ n : ℕ, (Fin n → Lamp) × Two) : Lamp :=
      if h : i < x.1 then x.2.1 ⟨i, h⟩ else 1
    have e := congrArg get he
    change (if h : i < cutoff f then globalEval i f else 1) =
      (if h : i < cutoff g then globalEval i g else 1) at e
    rwa [dif_pos hi, dif_pos (hn ▸ hi)] at e
  · have hle : cutoff g ≤ i := hn ▸ Nat.le_of_not_gt hi
    rw [(global_tail f).choose_spec i (Nat.le_of_not_gt hi),
      (global_tail g).choose_spec i hle, hgp]

private def indexTwoSubgroup : Subgroup Global := globalParity.ker

private theorem indexTwoSubgroup_index : indexTwoSubgroup.index = 2 := by
  have hs : Surjective globalParity := by
    intro q
    rcases two_cases q with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨globalFlip, parity_s⟩
  rw [indexTwoSubgroup, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top]
  simp only [Two, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private abbrev HGroup := ↥indexTwoSubgroup

private def evalH (i : ℕ) : HGroup →* Lamp :=
  (globalEval i).comp indexTwoSubgroup.subtype

private theorem h_parity (h : HGroup) (i : ℕ) : parity (evalH i h) = 1 :=
  (global_parity h.1 i).trans h.property

private theorem h_tail (h : HGroup) :
    ∃ N : ℕ, ∀ i ≥ N, evalH i h = 1 := by
  obtain ⟨N, hN⟩ := global_tail h.1
  exact ⟨N, fun i hi => (hN i hi).trans (by rw [show globalParity h.1 = 1 from h.property, map_one])⟩

private def lampSection : Two →* Lamp := SemidirectProduct.inr

private def lampFinite : Subgroup Lamp := lampSection.range

private theorem t_mem_lampFinite : t ∈ lampFinite := ⟨tau, rfl⟩

private instance : Finite lampFinite :=
  Finite.of_surjective lampSection.rangeRestrict lampSection.rangeRestrict_surjective

private def witnessSubgroup : Subgroup HGroup where
  carrier := {h | ∀ i, evalH i h ∈ lampFinite}
  one_mem' := by intro i; rw [map_one]; exact lampFinite.one_mem
  mul_mem' := by
    intro x y hx hy i
    rw [map_mul]
    exact lampFinite.mul_mem (hx i) (hy i)
  inv_mem' := by
    intro x hx i
    rw [map_inv]
    exact lampFinite.inv_mem (hx i)

private abbrev Witness := ↥witnessSubgroup

private def witnessEval (i : ℕ) : Witness →* lampFinite :=
  ((evalH i).comp witnessSubgroup.subtype).codRestrict lampFinite (fun a => a.property i)

private theorem witness_infinite : Infinite Witness := by
  let δ (i : ℕ) : Witness := ⟨⟨splice i t, by
    change parity (if 0 = i then t else tailSection (parity t)) = 1
    by_cases hi : 0 = i <;> simp [hi, parity_t]⟩, by
    intro j
    change (if j = i then t else tailSection (parity t)) ∈ lampFinite
    by_cases h : j = i
    · rw [if_pos h]
      exact t_mem_lampFinite
    · rw [if_neg h, parity_t, map_one]
      exact lampFinite.one_mem⟩
  apply Infinite.of_injective δ
  intro i j hij
  by_contra he
  have h := congrArg (fun a : Witness => (witnessEval i a : Lamp)) hij
  change (if i = i then t else tailSection (parity t)) =
    (if i = j then t else tailSection (parity t)) at h
  rw [if_pos rfl, if_neg he, parity_t, map_one] at h
  exact t_ne_one h

private def initialCoordinates (N : ℕ) : Witness →* (Fin N → lampFinite) :=
  MonoidHom.pi (fun i : Fin N => witnessEval (i : ℕ))

private def supportBounded (N : ℕ) : Subgroup Witness where
  carrier := {a | ∀ i ≥ N, witnessEval i a = 1}
  one_mem' _ _ := map_one _
  mul_mem' hx hy i hi := by rw [map_mul, hx i hi, hy i hi, mul_one]
  inv_mem' hx i hi := by rw [map_inv, hx i hi, inv_one]

private theorem finite_supportBounded (N : ℕ) : Finite (supportBounded N) := by
  apply Finite.of_injective ((initialCoordinates N).comp (supportBounded N).subtype)
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext i
  by_cases hi : i < N
  · exact congrArg (fun f : Fin N → lampFinite => (f ⟨i, hi⟩ : Lamp)) hab
  · exact congrArg Subtype.val ((a.property i (Nat.le_of_not_gt hi)).trans
      (b.property i (Nat.le_of_not_gt hi)).symm)

private theorem witness_amenable : Amenable Witness := by
  apply amenable_of_finite_containment
  intro S hS
  let N (a : Witness) := (h_tail a.1).choose
  obtain ⟨n, hn⟩ := (hS.image N).bddAbove
  refine ⟨supportBounded n, finite_supportBounded n, ?_⟩
  intro a ha i hi
  apply Subtype.ext
  exact (h_tail a.1).choose_spec i ((hn ⟨a, ha, rfl⟩).trans hi)

private theorem commensurated_of_relIndex {G : Type*} [Group G] (A : Subgroup G)
    (h : ∀ g : G, (ConjAct.toConjAct g • A).relIndex A ≠ 0) : Commensurated A := by
  intro g
  refine ⟨h g, ?_⟩
  have h' := h g⁻¹
  rw [← Subgroup.relIndex_pointwise_smul (ConjAct.toConjAct g) (ConjAct.toConjAct g⁻¹ • A) A,
    smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at h'
  exact h'

private theorem witness_commensurated : Commensurated witnessSubgroup := by
  apply commensurated_of_relIndex
  intro g
  obtain ⟨N, hN⟩ := h_tail g
  let B := (initialCoordinates N).ker
  have hB : B ≤ (ConjAct.toConjAct g • witnessSubgroup).subgroupOf witnessSubgroup := by
    intro a ha
    have hc : Commute g a.1 := by
      apply Subtype.ext
      apply Subtype.ext
      funext i
      change evalH i g * evalH i a.1 = evalH i a.1 * evalH i g
      by_cases hi : i < N
      · have h : evalH i a.1 = 1 := congrArg
          (fun f : Fin N → lampFinite => (f ⟨i, hi⟩ : Lamp)) ha
        rw [h, one_mul, mul_one]
      · rw [hN i (Nat.le_of_not_gt hi), one_mul, mul_one]
    have he : g * a.1 * g⁻¹ = a.1 := by rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]
    change a.1 ∈ ConjAct.toConjAct g • witnessSubgroup
    rw [← he]
    exact conj_mem_conjugate witnessSubgroup a.property g
  exact (Subgroup.finiteIndex_of_le hB).index_ne_zero

/- Intersect with the index-two subgroup and with the conjugate by the constant
involution. Each projection of the resulting subgroup is trivial. -/
private theorem finite_of_amenable_commensurated (C : Subgroup Global)
    (hA : Amenable C) (hC : Commensurated C) : Finite C := by
  let D := (ConjAct.toConjAct globalFlip • C) ⊓ indexTwoSubgroup
  have : indexTwoSubgroup.FiniteIndex := ⟨by simp [indexTwoSubgroup_index]⟩
  have hD : D.relIndex C ≠ 0 := Subgroup.relIndex_inf_ne_zero (hC globalFlip).1
    (Subgroup.isFiniteRelIndex_of_finiteIndex (H := indexTwoSubgroup) (K := C)).relIndex_ne_zero
  have hbot : D ⊓ C = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hxC : x ∈ C := hx.2
    have hxH : x ∈ indexTwoSubgroup := hx.1.2
    have hxFlip : (ConjAct.toConjAct globalFlip)⁻¹ • x ∈ C :=
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx.1.1
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    funext i
    let e := globalEval i
    let p := e x
    let B := C.map e
    have hB : Commensurated B := commensurated_map e (globalEval_surjective i) C hC
    have hAB : Amenable B := amenable_image (e.subgroupMap C) (e.subgroupMap_surjective C) hA
    have hj := lamp_right_injective B hAB hB
    have hp : p ∈ B := Subgroup.mem_map_of_mem e hxC
    have hp' : s * p * s⁻¹ ∈ B := by
      have h := Subgroup.mem_map_of_mem e hxFlip
      change e ((ConjAct.toConjAct globalFlip)⁻¹ • x) ∈ B at h
      have he : e globalFlip = s := rfl
      simpa only [ConjAct.smul_def, map_inv, ConjAct.ofConjAct_toConjAct, inv_inv,
        map_mul, he, s_inv, p] using h
    have hc : Commute p s := by
      apply Eq.symm
      apply mul_inv_eq_iff_eq_mul.mp
      apply hj hp' hp
      simp only [map_mul, map_inv]
      simp [mul_assoc]
    have hsq : p * p = 1 := hj (B.mul_mem hp hp) B.one_mem
      (by simp only [map_mul, map_one, two_mul_self])
    exact lamp_involution_fixed ((global_parity x i).trans hxH) hsq hc
  have h := hD
  rw [← Subgroup.inf_relIndex_right D C, hbot, Subgroup.relIndex_bot_left] at h
  exact Nat.finite_of_card_ne_zero h

end

end OMA.S_mo_453968

open OMA.S_mo_453968 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453968.main) := by
  intro h
  let e : ULift Global ≃* Global := MulEquiv.ulift
  have : Countable Global := global_countable
  have : Countable (ULift Global) := e.injective.countable
  let H := indexTwoSubgroup.comap e.toMonoidHom
  have hidx : H.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_comap_of_surjective _ e.surjective]
    simp [indexTwoSubgroup_index]
  let f : H →* HGroup := e.toMonoidHom.subgroupComap indexTwoSubgroup
  have hf : Injective f := fun a b hab => Subtype.ext (e.injective (congrArg Subtype.val hab))
  have hfs : Surjective f :=
    e.toMonoidHom.subgroupComap_surjective_of_surjective indexTwoSubgroup e.surjective
  let A := witnessSubgroup.comap f
  let g : A →* Witness := f.subgroupComap witnessSubgroup
  have hgs : Surjective g := f.subgroupComap_surjective_of_surjective witnessSubgroup hfs
  have hgi : Injective g := fun a b hab => Subtype.ext (hf (congrArg Subtype.val hab))
  have : Infinite Witness := witness_infinite
  have hInf : Infinite A := Infinite.of_surjective g hgs
  have hA : Amenable A := amenable_of_injective g hgi witness_amenable
  have hComm : Commensurated A := commensurated_comap f witnessSubgroup witness_commensurated
  obtain ⟨C, hC, hAmenable, hCommensurated⟩ := h (ULift Global) H hidx ⟨A, hInf, hA, hComm⟩
  let B := C.map e.toMonoidHom
  have hB : Infinite B := Infinite.of_injective (e.subgroupMap C) (e.subgroupMap C).injective
  have hBA : Amenable B := amenable_image (e.toMonoidHom.subgroupMap C)
    (e.toMonoidHom.subgroupMap_surjective C) hAmenable
  exact hB.not_finite (finite_of_amenable_commensurated B hBA
    (commensurated_map e.toMonoidHom e.surjective C hCommensurated))
