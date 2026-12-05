import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1
import Mathlib
/-! Elementary lower bounds for roots of x^(pq) when subgroups of order pq are absent. -/
open scoped Pointwise
namespace SemiprimeRoots

variable {G : Type*} [Group G] [Finite G]
omit [Finite G] in
theorem normalized_product {P Q : Subgroup G} (hn : Q ≤ Subgroup.normalizer P)
    (hd : Disjoint Q P) : Nat.card (Q ⊔ P : Subgroup G) = Nat.card Q * Nat.card P := by
  let f (t : Q × P) : (Q ⊔ P : Subgroup G) :=
    ⟨t.1.val * t.2.val, (Q ⊔ P : Subgroup G).mul_mem
      (show t.1.val ∈ Q ⊔ P from (le_sup_left : Q ≤ Q ⊔ P) t.1.2) (show t.2.val ∈ Q ⊔ P from (le_sup_right : P ≤ Q ⊔ P) t.2.2)⟩
  have inj : Function.Injective f := fun _ _ h =>
    Subgroup.mul_injective_of_disjoint hd (congrArg Subtype.val h)
  have sur : Function.Surjective f := by
    intro x
    have hx := x.2
    change x.val ∈ (↑(Q ⊔ P : Subgroup G) : Set G) at hx
    rw [Subgroup.coe_mul_of_left_le_normalizer_right Q P hn] at hx
    obtain ⟨q,hq,p,hp,e⟩ := hx
    exact ⟨(⟨q,hq⟩,⟨p,hp⟩),Subtype.ext e⟩
  exact (Nat.card_eq_of_bijective f ⟨inj,sur⟩).symm.trans (Nat.card_prod Q P)

theorem conj_normalizes {p : ℕ} (hp : p.Prime) {P : Subgroup G} (hP : Nat.card P = p)
    {x y : P} (hx : x ≠ 1) {g : G} (hxy : MulAut.conj g x.val = y.val) :
    g ∈ Subgroup.normalizer P := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_prime_card hP hx (g' := (⟨z,hz⟩ : P)))
    have hzk : x.val ^ k = z := congrArg Subtype.val hk
    change MulAut.conj g z ∈ P
    rw [← hzk, map_zpow,hxy]
    exact P.zpow_mem y.2 k
  · let f : G →* G := (MulAut.conj g).toMonoidHom
    have e : P ≃* P.map f := P.equivMapOfInjective f (MulAut.conj g).injective
    exact (Nat.card_congr e.toEquiv).le

omit [Finite G] in
theorem normalizer_trivial {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {P Q : Subgroup G} (hP : Nat.card P = p) (hQ : Nat.card Q = q)
    (none : ¬∃ L : Subgroup G, Nat.card L = p*q) {g : Q}
    (hg : g.val ∈ Subgroup.normalizer P) : g = 1 := by
  by_contra hh
  let : Fact q.Prime := ⟨hq⟩
  have hin : Q ≤ Subgroup.normalizer P := by
    intro x hx
    obtain ⟨j,e⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_prime_card hQ hh (g' := (⟨x,hx⟩ : Q)))
    have hj : g.val ^ j = x := congrArg Subtype.val e
    rw [← hj]
    exact (Subgroup.normalizer (P : Set G)).zpow_mem hg j
  have cop := (Nat.coprime_primes hq hp).mpr hpq.symm
  apply none
  refine ⟨Q ⊔ P, ?_⟩
  rw [normalized_product hin (Subgroup.disjoint_of_coprime_natCard (by rwa [hQ,hP])),hQ,hP,Nat.mul_comm]


theorem many_elements {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {P Q : Subgroup G} (hP : Nat.card P = p) (hQ : Nat.card Q = q)
    (none : ¬∃ L : Subgroup G, Nat.card L = p*q) :
    q*(p-1) ≤ {g : G | orderOf g = p}.ncard := by
  classical
  let f (v : Q × {x : P // x ≠ 1}) : {g : G | orderOf g = p} :=
    ⟨MulAut.conj v.1.val v.2.val.val, by
      change orderOf (MulAut.conj v.1.val v.2.val.val) = p
      rw [MulEquiv.orderOf_eq, Subgroup.orderOf_coe]
      have dv := orderOf_dvd_natCard v.2.val
      rw [hP] at dv
      exact ((Nat.dvd_prime hp).mp dv).resolve_left (fun h => v.2.2 (orderOf_eq_one_iff.mp h))⟩
  have inject : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have eqn : MulAut.conj a.val x.val.val = MulAut.conj b.val y.val.val := congrArg Subtype.val h
    have hxy : MulAut.conj (b⁻¹*a : Q).val x.val.val = y.val.val := by
      simpa [MulAut.conj_apply,mul_assoc] using congrArg (MulAut.conj b.val⁻¹) eqn
    have hnorm := conj_normalizes hp hP x.2 hxy
    have eqab := normalizer_trivial hp hq hpq hP hQ none hnorm
    have hab : a = b := (inv_mul_eq_one.mp eqab).symm
    subst b
    have hval := (MulAut.conj a.val).injective eqn
    exact Prod.ext rfl (Subtype.ext (Subtype.ext hval))
  have bound := Nat.card_le_card_of_injective f inject
  have cut : Nat.card {x : P // x ≠ 1} = Nat.card P - 1 := by
    let := Fintype.ofFinite P
    simp [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  simpa only [Nat.card_prod,cut,hQ,hP,Nat.card_coe_set_eq] using bound


theorem gap {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (dv : p*q ∣ Nat.card G) (none : ¬ ∃ L : Subgroup G, Nat.card L = p*q) :
    1 + q*(p-1) + p*(q-1) ≤ {g : G | g^(p*q) = 1}.ncard := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨P,hP⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p (n := 1)
    (by simpa using (dvd_mul_right p q).trans dv)
  obtain ⟨Q,hQ⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) q (n := 1)
    (by simpa using (dvd_mul_left q p).trans dv)
  simp only [pow_one] at hP hQ
  have lp := many_elements hp hq hpq hP hQ none
  have lq := many_elements hq hp hpq.symm hQ hP (by simpa [Nat.mul_comm] using none)
  let X : Set G := {g | orderOf g = p}
  let Y : Set G := {g | orderOf g = q}
  have dis : Disjoint X Y := Set.disjoint_left.mpr (fun _ hx hy => hpq (hx.symm.trans hy))
  have hn : (1 : G) ∉ X ∪ Y := by simp [X,Y, Ne.symm hp.ne_one, Ne.symm hq.ne_one]
  have incl : insert 1 (X ∪ Y) ⊆ {g : G | g^(p*q)=1} := by
    intro g hg
    rcases hg with rfl | h
    · simp
    · apply orderOf_dvd_iff_pow_eq_one.mp
      rcases h with hx | hy
      · rw [show orderOf g = p from hx]; exact dvd_mul_right _ _
      · rw [show orderOf g = q from hy]; exact dvd_mul_left _ _
  have card := Set.ncard_le_ncard incl
  rw [Set.ncard_insert_of_notMem hn, Set.ncard_union_eq dis] at card
  change q*(p-1) ≤ X.ncard at lp
  change p*(q-1) ≤ Y.ncard at lq
  omega

/-- Frobenius's extremal root-set conjecture for the product of two distinct primes. -/
theorem frobenius_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (dv : p*q ∣ Nat.card G) (hc : {g : G | g^(p*q)=1}.ncard = p*q) :
    ∃ H : Subgroup G, ∀ g : G, g ∈ H ↔ g^(p*q)=1 := by
  classical
  have existsH : ∃ H : Subgroup G, Nat.card H = p*q := by
    by_contra none
    have h := gap hp hq hpq dv none
    rw [hc] at h
    have a := hp.two_le
    have b := hq.two_le
    have hp1 : p - 1 + 1 = p := by omega
    have hq1 : q - 1 + 1 = q := by omega
    nlinarith [Nat.mul_le_mul (show 1 ≤ p-1 by omega) (show 1 ≤ q-1 by omega),
      congrArg (fun t => q*t) hp1, congrArg (fun t => p*t) hq1]
  obtain ⟨H,hH⟩ := existsH
  have sub : (H : Set G) ⊆ {g : G | g^(p*q)=1} := by
    intro g hg
    exact orderOf_dvd_iff_pow_eq_one.mp (hH ▸ H.orderOf_dvd_natCard hg)
  have eqn := Set.eq_of_subset_of_ncard_le sub
    (show {g : G | g^(p*q)=1}.ncard ≤ (H : Set G).ncard by
      rw [hc,← Nat.card_coe_set_eq]; exact hH.symm.le)
  exact ⟨H,fun g => Set.ext_iff.mp eqn g⟩

end SemiprimeRoots
/-! Count the roots by generators of their cyclic subgroups. -/
namespace SemiprimeRoots

variable {G : Type*} [Group G] [Fintype G]

theorem generators_card (H : Subgroup G) [IsCyclic H] :
    ({x : G | Subgroup.zpowers x = H} : Set G).ncard = (Nat.card H).totient := by
  classical
  let e : {x : G | Subgroup.zpowers x = H} ≃ {x : H | orderOf x = Nat.card H} :=
    { toFun := fun x => ⟨⟨x.val, (congrArg (fun U : Subgroup G => x.val ∈ U) x.2).mp (Subgroup.mem_zpowers _)⟩, by
        change orderOf (⟨x.val, _⟩ : H) = Nat.card H
        rw [← Subgroup.orderOf_coe]; change orderOf x.val = Nat.card H
        rw [← Nat.card_zpowers, show Subgroup.zpowers x.val = H from x.2]⟩
      invFun := fun y => ⟨y.val.val, by
        apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem y.val.2)
        rw [Nat.card_zpowers, Subgroup.orderOf_coe, show orderOf y.val = Nat.card H from y.2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e]
  let := Fintype.ofFinite H
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]
  exact IsCyclic.card_orderOf_eq_totient (dvd_refl _)

theorem totient_count (n : ℕ) :
    {g : G | g^n=1}.ncard =
      ∑ᶠ H : {H : Subgroup G // IsCyclic H ∧ Nat.card H ∣ n}, (Nat.card H.val).totient := by
  classical
  let good : Finset (Subgroup G) := {H : Subgroup G | IsCyclic H ∧ Nat.card H ∣ n}.toFinite.toFinset
  have mem (H : Subgroup G) : H ∈ good ↔ IsCyclic H ∧ Nat.card H ∣ n := by simp [good]
  have he (x : G) : Subgroup.zpowers x ∈ good ↔ x^n=1 := by
    rw [mem,Nat.card_zpowers,and_iff_right (inferInstance : IsCyclic (Subgroup.zpowers x)),
      orderOf_dvd_iff_pow_eq_one]
  have eqn := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset G) good Subgroup.zpowers
  simp_rw [he] at eqn
  rw [Set.ncard_eq_toFinset_card']
  have sets : ({g : G | g^n=1} : Set G).toFinset = Finset.univ.filter (fun x : G => x^n=1) := by ext; simp
  rw [sets]
  rw [← eqn, finsum_eq_sum_of_fintype]
  let e : good ≃ {H : Subgroup G // IsCyclic H ∧ Nat.card H ∣ n} :=
    Equiv.subtypeEquivRight (fun H => mem H)
  rw [← Equiv.sum_comp e]
  change _ = ∑ H ∈ good.attach, (Nat.card (H.val : Subgroup G)).totient
  rw [Finset.sum_attach good (fun H : Subgroup G => (Nat.card H).totient)]
  apply Finset.sum_congr rfl
  intro H hH
  let := ((mem H).mp hH).1
  have hh := generators_card H (G := G)
  simpa [Set.ncard_eq_toFinset_card'] using hh

end SemiprimeRoots


namespace FrobeniusHall
open Subgroup
variable {G : Type} [Group G] [Finite G]

/-- Pull back a subgroup through a quotient, or split its preimage if
the kernel order is coprime to the order of the chosen subgroup. -/
theorem lift_order (N : Subgroup G) [N.Normal] (H : Subgroup (G ⧸ N)) :
    (∃ L : Subgroup G, Nat.card L=Nat.card H*Nat.card N) ∧
    ((Nat.card N).Coprime (Nat.card H) → ∃ L : Subgroup G, Nat.card L=Nat.card H) := by
  let f := QuotientGroup.mk' N
  let L := H.comap f
  have incl : N≤L := by
    intro x hx
    change f x∈H
    rw [show f x=1 from (QuotientGroup.eq_one_iff x).2 hx]
    exact H.one_mem
  let K := N.subgroupOf L
  let proj : L →* H := (f.comp L.subtype).codRestrict H (fun x => x.2)
  have onto : Function.Surjective proj := by
    intro x
    obtain ⟨v,hv⟩ := QuotientGroup.mk_surjective x.val
    have val : f v=x.val := hv
    exact ⟨⟨v,by change f v∈H;rw [val];exact x.2⟩,Subtype.ext val⟩
  have ker : proj.ker=K := by
    ext x
    change proj x=1 ↔ x.val∈N
    rw [←Subtype.val_inj]
    exact QuotientGroup.eq_one_iff x.val
  have kc : Nat.card K=Nat.card N := Nat.card_congr (subgroupOfEquivOfLe incl).toEquiv
  have idx : K.index=Nat.card H := by
    rw [←ker,Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective proj onto).toEquiv
  constructor
  · exact ⟨L,by rw [←idx,←kc,Subgroup.index_mul_card]⟩
  · intro cop
    have kk : K.Normal := by rw [←ker];infer_instance
    obtain ⟨D,comp⟩ := Subgroup.exists_right_complement'_of_coprime (N:=K) (kc.symm ▸ idx.symm ▸ cop)
    refine ⟨D.map L.subtype,?_⟩
    exact (Nat.card_congr (D.equivMapOfInjective _ L.subtype_injective).toEquiv).symm.trans
      (comp.symm.index_eq_card.symm.trans idx)

/-- The last nontrivial derived subgroup contains a nontrivial normal
subgroup of prime-power order. -/
theorem characteristic_prime_power [Group.IsSolvable G] [Nontrivial G] :
    ∃ (K : Subgroup G) (p e : ℕ), K.Characteristic ∧ p.Prime ∧ 1<Nat.card K ∧ Nat.card K=p^e ∧ ∀ x : K,x^p=1 := by
  classical
  have ex := Group.IsSolvable.solvable (G:=G)
  let k := Nat.find ex
  have finish : derivedSeries G k=⊥ := Nat.find_spec ex
  have pos : 0<k := by
    by_contra! h
    have := (show k=0 by omega) ▸ finish
    exact top_ne_bot (by simpa only [derivedSeries_zero] using this)
  let A := derivedSeries G (k-1)
  have non : A≠⊥ := Nat.find_min ex (show k-1<k by omega)
  have aa : ⁅A,A⁆=⊥ := by
    change derivedSeries G ((k-1)+1)=⊥
    rwa [Nat.sub_add_cancel pos]
  have comm := Subgroup.commutator_self_eq_bot_iff.mp aa
  let p := (Nat.card A).minFac
  have ca : 1<Nat.card A := (Subgroup.one_lt_card_iff_ne_bot A).2 non
  have hp : p.Prime := Nat.minFac_prime (by omega)
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G:=A) p (Nat.minFac_dvd _)
  let K : Subgroup G := {
    carrier := {x | x∈A ∧ x^p=1}
    one_mem' := ⟨A.one_mem,one_pow _⟩
    mul_mem' := fun {x y} hx hy => ⟨A.mul_mem hx.1 hy.1,by
      have c : Commute x y := congrArg Subtype.val (mul_comm' (⟨x,hx.1⟩:A) (⟨y,hy.1⟩:A))
      rw [c.mul_pow,hx.2,hy.2,one_mul]⟩
    inv_mem' := fun {x} hx => ⟨A.inv_mem hx.1,by rw [inv_pow,hx.2,inv_one]⟩ }
  have normal : K.Characteristic := by
    constructor
    intro φ
    ext x
    change (φ x∈A ∧ (φ x)^p=1) ↔ x∈A ∧ x^p=1
    have mem : φ x∈A ↔ x∈A :=
      SetLike.ext_iff.mp ((derivedSeries_characteristic G (k-1)).fixed φ) x
    rw [mem,←map_pow,φ.map_eq_one_iff]
  have pg : IsPGroup p K := isPGroup_iff_pow_pow_eq_one.mpr (fun x =>
    ⟨1,by rw [pow_one];exact Subtype.ext x.2.2⟩)
  have kn : K≠⊥ := by
    intro h
    have mem : a.val∈K := ⟨a.2,by rw [←ha,←Subgroup.coe_pow,pow_orderOf_eq_one,Subgroup.coe_one]⟩
    rw [h,Subgroup.mem_bot] at mem
    have ao : a=1 := Subtype.ext mem
    exact hp.ne_one (ha.symm.trans (by rw [ao,orderOf_one]))
  obtain ⟨e,he⟩ := pg.exists_card_eq
  exact ⟨K,p,e,normal,hp,(Subgroup.one_lt_card_iff_ne_bot K).2 kn,he,fun x => Subtype.ext x.2.2⟩

theorem normal_prime_power [Group.IsSolvable G] [Nontrivial G] :
    ∃ (K : Subgroup G) (p e : ℕ), K.Normal ∧ p.Prime ∧ 1<Nat.card K ∧ Nat.card K=p^e ∧ ∀ x : K,x^p=1 := by
  obtain ⟨K,p,e,ch,h⟩ := characteristic_prime_power (G:=G)
  letI := ch
  exact ⟨K,p,e,inferInstance,h⟩

/-- Hall's existence theorem for finite solvable groups, for each coprime
factorization of their order. -/
theorem hall_of_solvable (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (m n : ℕ) (size : Nat.card G=m*n) (cop : m.Coprime n) :
    ∃ H : Subgroup G, Nat.card H=n := by
  classical
  by_cases one : Nat.card G=1
  · have div : n ∣ Nat.card G := size.symm ▸ dvd_mul_left n m
    exact ⟨⊥,by simp [Nat.dvd_one.mp (one ▸ div)]⟩
  letI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by have := Nat.card_pos (α:=G);omega)
  obtain ⟨K,p,e,normal,prime,large,order,_⟩ := normal_prime_power (G:=G)
  letI := normal
  let q := Nat.card (G ⧸ K)
  let r := Nat.card K
  change r=p^e at order
  have sizeQ : Nat.card G=q*r := Subgroup.card_eq_card_quotient_mul_card_subgroup K
  have smaller : q<Nat.card G := by
    have qp : 0<q := Nat.card_pos
    change 1<r at large
    rw [sizeQ];nlinarith
  have dv : r ∣ m*n := size ▸ K.card_subgroup_dvd_card
  have cancel {a b : ℕ} (h : q*r=(a*b)*r) : q=a*b := Nat.eq_of_mul_eq_mul_right (by exact Nat.card_pos) h
  by_cases pn : p∣n
  · have pm : ¬p∣m := fun pm => prime.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd pm pn)
    have rm : r.Coprime m := order.symm ▸ (prime.coprime_iff_not_dvd.mpr pm).pow_left e
    obtain ⟨j,nj⟩ := rm.dvd_of_dvd_mul_left dv
    have sz : q=m*j := cancel (by rw [←sizeQ,size,nj];ac_rfl)
    obtain ⟨H,eq⟩ := hall_of_solvable (G ⧸ K) m j sz (cop.coprime_dvd_right (nj ▸ dvd_mul_left j r))
    obtain ⟨L,hl⟩ := (lift_order K H).1
    exact ⟨L,by rw [hl,eq,nj];exact mul_comm ..⟩
  · have rn : r.Coprime n := order.symm ▸ (prime.coprime_iff_not_dvd.mpr pn).pow_left e
    obtain ⟨j,mj⟩ := rn.dvd_of_dvd_mul_right dv
    have sz : q=j*n := cancel (by rw [←sizeQ,size,mj];ac_rfl)
    obtain ⟨H,eq⟩ := hall_of_solvable (G ⧸ K) j n sz (cop.coprime_dvd_left (mj ▸ dvd_mul_left j r))
    obtain ⟨L,hl⟩ := (lift_order K H).2 (eq.symm ▸ rn)
    exact ⟨L,hl.trans eq⟩
termination_by Nat.card G

private abbrev roots (G : Type) [Group G] (n : ℕ) : Set G := {x | x^n=1}

private theorem all_lifts (K : Subgroup G) [K.Normal] {s : ℕ}
    (exp : ∀ x : K,x^s=1) (t : ℕ) :
    Nat.card K*(roots (G ⧸ K) t).ncard ≤ (roots G (t*s)).ncard := by
  let S := roots (G ⧸ K) t
  have sub : QuotientGroup.mk ⁻¹' S ⊆ roots G (t*s) := by
    intro x hx
    have ker : x^t∈K := (QuotientGroup.eq_one_iff (x^t)).1 (by
      change (QuotientGroup.mk' K) (x^t)=1
      rw [map_pow];exact hx)
    change x^(t*s)=1
    rw [pow_mul]
    exact congrArg Subtype.val (exp (⟨x^t,ker⟩:K))
  have count := Set.ncard_le_ncard sub
  rwa [←Nat.card_coe_set_eq,QuotientGroup.card_preimage_mk,Nat.card_coe_set_eq] at count

private theorem coprime_lifts (K : Subgroup G) [K.Normal] (n : ℕ) (cop : (Nat.card K).Coprime n) :
    (roots (G ⧸ K) n).ncard ≤ (roots G n).ncard := by
  let f := QuotientGroup.mk' K
  let F : roots G n → roots (G ⧸ K) n := fun x => ⟨f x,by change (f x.val)^n=1;rw [←map_pow,x.2,map_one]⟩
  apply Nat.card_le_card_of_surjective F
  intro y
  obtain ⟨x,hx⟩ := QuotientGroup.mk_surjective y.val
  have xy : f x=y.val := hx
  obtain ⟨k,zero,one⟩ := Nat.chineseRemainder cop 0 1
  have ker : x^n∈K := (QuotientGroup.eq_one_iff (x^n)).1 (by
    change f (x^n)=1
    rw [map_pow,xy];exact y.2)
  have hpow : (x^n)^(Nat.card K)=1 := congrArg Subtype.val (pow_card_eq_one' (x:=(⟨x^n,ker⟩ : K)))
  have exp : (x^k)^n=1 := by
    rw [←pow_mul,mul_comm,pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hpow).trans (Nat.modEq_zero_iff_dvd.mp zero))
  refine ⟨⟨x^k,exp⟩,Subtype.ext ?_⟩
  change f (x^k)=y.val
  rw [map_pow,xy]
  exact (pow_eq_pow_iff_modEq.mpr (Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one y.2) one)).trans (pow_one _)

private theorem cancel_gcd {n r q : ℕ} (nr : n ∣ q*r) (rp : 0<r) :
    n/(n.gcd r) ∣ q := by
  let s := n.gcd r
  have sp : 0<s := Nat.gcd_pos_of_pos_right n rp
  have cn : n/s*s=n := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have cr : r/s*s=r := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have co : (n/s).Coprime (r/s) := Nat.coprime_div_gcd_div_gcd sp
  apply co.dvd_of_dvd_mul_right
  apply (Nat.mul_dvd_mul_iff_right sp).mp
  rwa [cn,mul_assoc,cr]

/-- At least n elements of a finite solvable group solve x^n=1 for
every n dividing the order. Equality forces a subgroup of order n. -/
theorem solvable_roots (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (n : ℕ) (div : n ∣ Nat.card G) : n≤(roots G n).ncard ∧
    ((roots G n).ncard=n → ∃ H : Subgroup G, Nat.card H=n) := by
  classical
  by_cases one : Nat.card G=1
  · have hn := Nat.dvd_one.mp (one ▸ div)
    subst n
    have eq : roots G 1={1} := by ext x;simp [roots]
    simp [eq]
  letI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by have := Nat.card_pos (α:=G);omega)
  obtain ⟨K,p,e,normal,prime,large,order,exp⟩ := normal_prime_power (G:=G)
  letI := normal
  let q := Nat.card (G ⧸ K)
  let r := Nat.card K
  change r=p^e at order
  have size : Nat.card G=q*r := Subgroup.card_eq_card_quotient_mul_card_subgroup K
  have smaller : q<Nat.card G := by
    have A : 0<q := Nat.card_pos
    change 1<r at large
    rw [size];nlinarith
  have np := Nat.pos_of_dvd_of_pos div (Nat.card_pos (α:=G))
  rw [size] at div
  by_cases pn : p∣n
  · let s := n.gcd r
    let t := n/s
    have sp : 0<s := Nat.gcd_pos_of_pos_left r np
    have ts : t*s=n := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
    have tp : 0<t := by by_contra! no;rw [Nat.eq_zero_of_le_zero no,zero_mul] at ts;omega
    have sr : s≤r := Nat.le_of_dvd Nat.card_pos (Nat.gcd_dvd_right ..)
    have pr : p∣r := by
      rw [order]
      apply dvd_pow_self
      intro zero
      change 1<r at large
      rw [order,zero,pow_zero] at large;omega
    have ps : p∣s := Nat.dvd_gcd pn pr
    have powS (x : K) : x^s=1 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (exp x)).trans ps)
    obtain ⟨qlow,qlift⟩ := solvable_roots (G ⧸ K) t (cancel_gcd div Nat.card_pos)
    have bound := all_lifts K powS t
    rw [ts] at bound
    change r*_≤_ at bound
    constructor
    · calc n = s*t := ts.symm.trans (mul_comm ..)
           _ ≤ _ := (Nat.mul_le_mul sr qlow).trans bound
    · intro eq
      have exacts : s=r := by
        by_contra h
        have hi := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne sr h) tp
        have other := (Nat.mul_le_mul_left r qlow).trans bound
        rw [eq,←ts,mul_comm t s] at other;omega
      have qeq : (roots (G ⧸ K) t).ncard=t := by
        apply le_antisymm _ qlow
        apply Nat.le_of_mul_le_mul_left (c:=r) _ (by exact Nat.card_pos)
        calc _ ≤ _ := bound
             _ = n := eq
             _ = r*t := by rw [←exacts,mul_comm s t,ts]
      obtain ⟨H,h⟩ := qlift qeq
      obtain ⟨L,hl⟩ := (lift_order K H).1
      exact ⟨L,by rw [hl,h];change t*r=n;rw [←exacts,ts]⟩
  · have cop : r.Coprime n := order.symm ▸ (prime.coprime_iff_not_dvd.mpr pn).pow_left e
    obtain ⟨low,lift⟩ := solvable_roots (G ⧸ K) n (cop.symm.dvd_of_dvd_mul_right div)
    have bound := coprime_lifts K n cop
    refine ⟨low.trans bound,fun eq => ?_⟩
    obtain ⟨H,h⟩ := lift (le_antisymm (bound.trans_eq eq) low)
    obtain ⟨L,hl⟩ := (lift_order K H).2 (h.symm ▸ cop)
    exact ⟨L,hl.trans h⟩
termination_by Nat.card G

/-- A solvable subgroup whose order is divisible by n suffices, even
when the ambient group is nonsolvable. -/
theorem solvable_subgroup {n : ℕ} (L : Subgroup G) [Group.IsSolvable L]
    (dv : n ∣ Nat.card L) (total : {x : G | x^n=1}.ncard=n) :
    ∃ H : Subgroup G, Nat.card H=n := by
  let emb : roots L n → roots G n := fun x =>
    ⟨x.val.val,congrArg Subtype.val x.2⟩
  have inj : Function.Injective emb := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : roots G n => z.val) h))
  have leq : (roots L n).ncard≤(roots G n).ncard := Nat.card_le_card_of_injective emb inj
  obtain ⟨low,lift⟩ := solvable_roots L n dv
  obtain ⟨H,eq⟩ := lift (le_antisymm (leq.trans_eq total) low)
  exact ⟨H.map L.subtype,(Subgroup.card_map_of_injective L.subtype_injective).trans eq⟩

end FrobeniusHall

namespace FrobeniusCount
private abbrev R (G : Type) [Group G] (n : ℕ) := {x : G // x^n=1}
private abbrev C {G : Type} [Group G] (x : G) := Subgroup.centralizer ({x}:Set G)
private theorem congr_pow {G : Type} [Group G] {x : G} {m i j : ℕ} (h : x^m=1)
    (e : i ≡ j [MOD m]) : x^i=x^j :=
  pow_eq_pow_iff_modEq.mpr (Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one h) e)
private theorem kills {G : Type} [Group G] {x : G} {m i : ℕ} (h : x^m=1) (e : m∣i) :
    x^i=1 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one h).trans e)

/-- The coprime components of a root via the Chinese remainder theorem. -/
private noncomputable def split {G : Type} [Group G] {m n : ℕ} (cop : m.Coprime n) :
    R G (m*n) ≃ (Σ y : R G m, R (C y.val) n) := by
  let i := (Nat.chineseRemainder cop 1 0).val
  let j := (Nat.chineseRemainder cop 0 1).val
  have im : i ≡ 1 [MOD m] := (Nat.chineseRemainder cop 1 0).2.1
  have inn : i ≡ 0 [MOD n] := (Nat.chineseRemainder cop 1 0).2.2
  have jm : j ≡ 0 [MOD m] := (Nat.chineseRemainder cop 0 1).2.1
  have jn : j ≡ 1 [MOD n] := (Nat.chineseRemainder cop 0 1).2.2
  have one : i+j ≡ 1 [MOD m*n] := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    ⟨by simpa using im.add jm,by simpa using inn.add jn⟩
  let forward (x : R G (m*n)) : Σ y : R G m, R (C y.val) n :=
    ⟨⟨x.val^i,by rw [←pow_mul,mul_comm i];exact kills x.2 (Nat.mul_dvd_mul_left _ (Nat.modEq_zero_iff_dvd.mp inn))⟩,
      ⟨⟨x.val^j,Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl x.val).pow_left j |>.pow_right i).eq⟩,
        Subtype.ext (by change (x.val^j)^n=1;rw [←pow_mul];exact kills x.2 (Nat.mul_dvd_mul_right (Nat.modEq_zero_iff_dvd.mp jm) _))⟩⟩
  let backward (q : Σ y : R G m, R (C y.val) n) : R G (m*n) :=
    ⟨q.1.val*q.2.val.val,by
      have co : Commute q.1.val q.2.val.val := (Subgroup.mem_centralizer_singleton_iff.mp q.2.val.2).symm
      have nz : q.2.val.val^n=1 := congrArg Subtype.val q.2.2
      rw [co.mul_pow,kills q.1.2 (dvd_mul_right ..),kills nz (dvd_mul_left ..),one_mul]⟩
  refine ⟨forward,backward,?_,?_⟩
  · intro x
    apply Subtype.ext
    change x.val^i*x.val^j=x.val
    rw [←pow_add,congr_pow x.2 one,pow_one]
  · rintro ⟨⟨a,ha⟩,⟨⟨b,hba⟩,hb⟩⟩
    have co : Commute a b := (Subgroup.mem_centralizer_singleton_iff.mp hba).symm
    have bn : b^n=1 := congrArg Subtype.val hb
    have first : (a*b)^i=a := by rw [co.mul_pow,congr_pow ha im,congr_pow bn inn,pow_one,pow_zero,mul_one]
    have second : (a*b)^j=b := by rw [co.mul_pow,congr_pow ha jm,congr_pow bn jn,pow_zero,pow_one,one_mul]
    have ext {v w : Σ y : R G m, R (C y.val) n}
        (h : v.1.val=w.1.val) (k : v.2.val.val=w.2.val.val) : v=w := by
      obtain ⟨⟨c,hc⟩,⟨⟨d,hd⟩,hdn⟩⟩ := v
      obtain ⟨⟨c',hc'⟩,⟨⟨d',hd'⟩,hdn'⟩⟩ := w
      change c=c' at h
      change d=d' at k
      subst c';subst d';rfl
    exact ext first second

/-- Count roots of a product of coprime exponents by roots in centralizers. -/
theorem root_count {G : Type} [Group G] [Finite G] (m n : ℕ) (cop : m.Coprime n) :
    {g : G | g^(m*n)=1}.ncard = ∑ᶠ y : {g : G // g^m=1},
      {z : Subgroup.centralizer ({y.val}:Set G) | z^n=1}.ncard := by
  classical
  letI := Fintype.ofFinite (R G m)
  rw [finsum_eq_sum_of_fintype]
  exact (Nat.card_congr (split (G:=G) cop)).trans Nat.card_sigma

private noncomputable abbrev count (G : Type) [Group G] (n : ℕ) : ℕ := Nat.card (R G n)

private theorem count_iso {G H : Type} [Group G] [Group H] (e : G ≃* H) (n : ℕ) :
    count G n=count H n := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e.toEquiv
  intro x
  change x^n=1 ↔ (e x)^n=1
  rw [←map_pow,←map_one e,e.injective.eq_iff]

private noncomputable def central_conj {G : Type} [Group G] (e : G ≃* G) (x : G) :
    C x ≃* C (e x) := by
  refine (e.subgroupMap _).trans (MulEquiv.subgroupCongr ?_)
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    change e w*e x=e x*e w
    simpa only [map_mul] using congrArg e (Subgroup.mem_centralizer_singleton_iff.mp hw)
  · intro hz
    refine ⟨e.symm z,Subgroup.mem_centralizer_singleton_iff.mpr ?_,e.apply_symm_apply _⟩
    apply e.injective
    simpa only [map_mul,e.apply_symm_apply] using Subgroup.mem_centralizer_singleton_iff.mp hz

private theorem class_index {G : Type} [Group G] [Finite G] (x : G) :
    (ConjClasses.mk x).carrier.ncard=(C x).index := by
  have h := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) x)
  rw [ConjAct.orbit_eq_carrier_conjClasses,ConjAct.stabilizer_eq_centralizer] at h
  exact h

private theorem proper {G : Type} [Group G] {x : G} :
    C x=⊤ ↔ x∈Subgroup.center G := by
  rw [Subgroup.eq_top_iff',Subgroup.mem_center_iff]
  exact forall_congr' fun _ => Subgroup.mem_centralizer_singleton_iff

private theorem class_sum {G : Type} [Group G] [Fintype G] (f : G → ℕ)
    (invar : ∀ a b, IsConj a b → f a=f b) (N : ℕ)
    (div : ∀ a, N ∣ (C a).index*f a) : N ∣ ∑ a, f a := by
  classical
  letI := Fintype.ofFinite (ConjClasses G)
  rw [←Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=Finset.univ) (g:=ConjClasses.mk)
    (by simp) f]
  apply Finset.dvd_sum
  intro c _
  obtain ⟨a,rfl⟩ := c.exists_rep
  let S := Finset.univ.filter (fun g : G => ConjClasses.mk g = ConjClasses.mk a)
  have hcard : S.card=(C a).index := by
    rw [←class_index]
    change S.card=Nat.card (ConjClasses.mk a).carrier
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    exact Finset.filter_congr (fun _ _ => ConjClasses.mem_carrier_iff_mk_eq.symm)
  change N ∣ ∑ g ∈ S,f g
  have eq : (∑ g ∈ S,f g)=∑ _g ∈ S,f a := by
    apply Finset.sum_congr rfl
    intro g hg
    exact invar _ _ (ConjClasses.mk_eq_mk_iff_isConj.mp (Finset.mem_filter.mp hg).2)
  rw [eq,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hcard]
  exact div a

private theorem conjugate_properties {G : Type} [Group G] {x y : G} (h : IsConj x y) (m n : ℕ) :
    (x^m=1 ↔ y^m=1) ∧ (x∈Subgroup.center G ↔ y∈Subgroup.center G) ∧
    count (C x) n=count (C y) n := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  let e := MulAut.conj g
  change e x=y at hg
  subst y
  constructor
  · rw [←map_pow,map_eq_one_iff _ e.injective]
  constructor
  · constructor
    · intro hx;exact (inferInstance : (Subgroup.center G).Normal).conj_mem _ hx g
    · intro hx
      have h := (inferInstance : (Subgroup.center G).Normal).conj_mem _ hx g⁻¹
      simpa [e,MulAut.conj_apply,mul_assoc] using h
  · exact count_iso (central_conj e x) n

/-- Split central roots from noncentral conjugacy classes, whose contributions
are multiples of the indicated prime power. -/
private theorem weight_mod {G : Type} [Group G] [Fintype G] (m n P : ℕ) (co : m.Coprime n)
    (properDiv : ∀ x : G, x∉Subgroup.center G → P ∣ (C x).index * count (C x) n) :
    ∃ A : ℕ, P ∣ A ∧ count G (m*n) = count (Subgroup.center G) m * count G n + A := by
  classical
  let U := Finset.univ.filter (fun x : G => x^m=1)
  let Z := Finset.univ.filter (fun x : G => x^m=1 ∧ x∈Subgroup.center G)
  let f (x : G) := if x^m=1 ∧ x∉Subgroup.center G then count (C x) n else 0
  refine ⟨∑ x,f x,class_sum f ?_ P ?_,?_⟩
  · intro a b h
    obtain ⟨t,u,v⟩ := conjugate_properties h m n
    dsimp only [f];simp only [t,u,v]
  · intro a
    dsimp only [f]
    split_ifs with h
    · exact properDiv a h.2
    · simp
  have ze : Nat.card {x : G // x^m=1 ∧ x∈Subgroup.center G} = count (Subgroup.center G) m := by
    apply Nat.card_congr
    exact ⟨fun x => ⟨⟨x.val,x.2.2⟩,Subtype.ext x.2.1⟩,
      fun x => ⟨x.val.val,congrArg Subtype.val x.2,x.val.2⟩,fun _ => rfl,fun _ => rfl⟩
  have cz : Z.card=count (Subgroup.center G) m := by
    rwa [Nat.card_eq_fintype_card,Fintype.card_subtype] at ze
  have eq := root_count (G:=G) m n co
  rw [finsum_eq_sum_of_fintype] at eq
  change count G (m*n)=∑ y : R G m,count (C y.val) n at eq
  rw [←Finset.sum_subtype U (by simp [U]) (fun x => count (C x) n)] at eq
  change count G (m*n)=_ at eq
  rw [eq,←cz]
  have sumz : Z.card*count G n=∑ x, if x^m=1 ∧ x∈Subgroup.center G then count G n else 0 := by
    rw [←Finset.sum_filter];simp [Z]
  dsimp only [U]
  rw [sumz,←Finset.sum_add_distrib,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x∈Subgroup.center G
  · have c : count (C x) n=count G n := (count_iso ((MulEquiv.subgroupCongr (proper.mpr h)).trans Subgroup.topEquiv) n)
    by_cases hx : x^m=1 <;> simp [f,h,hx] <;> simpa only [count,Nat.card_eq_fintype_card] using c
  · by_cases hx : x^m=1 <;> simp [f,h,hx]

private theorem abelian_coprime (A : Type) [CommGroup A] [Finite A] {p m : ℕ}
    (prime : p.Prime) (co : p.Coprime m) : p.Coprime (count A m) := by
  let K := (powMonoidHom (α:=A) m).ker
  have eq : Nat.card K=count A m := rfl
  rw [←eq]
  apply prime.coprime_iff_not_dvd.mpr
  intro dv
  letI : Fact p.Prime := ⟨prime⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G:=K) p dv
  have hxm : x^m=1 := Subtype.ext x.2
  exact prime.coprime_iff_not_dvd.mp co (hx ▸ orderOf_dvd_of_pow_eq_one hxm)

private theorem saturate (G : Type) [Group G] [Finite G] (p k : ℕ) (prime : p.Prime)
    (dv : (ordProj[p] (Nat.card G)) ∣ p^k) : count G (p^k)=count G (ordProj[p] (Nat.card G)) := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  constructor
  · intro hx
    obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow prime).1 (orderOf_dvd_of_pow_eq_one hx)
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [ha]
    exact (prime.pow_dvd_iff_dvd_ordProj Nat.card_pos.ne').1 (ha ▸ orderOf_dvd_natCard x)
  · exact fun hx => kills hx dv

private theorem saturated (G : Type) [Group G] [Finite G] (p : ℕ) (prime : p.Prime) :
    (ordProj[p] (Nat.card G)) ∣ count G (ordProj[p] (Nat.card G)) := by
  classical
  letI := Fintype.ofFinite G
  let P := ordProj[p] (Nat.card G)
  let m := ordCompl[p] (Nat.card G)
  have localDiv (x : G) (nc : x∉Subgroup.center G) : P ∣ (C x).index*count (C x) P := by
    have small : Nat.card (C x)<Nat.card G := lt_of_not_ge (fun h => nc (proper.mp ((C x).eq_top_of_le_card h)))
    have prev := saturated (C x) p prime
    have norm := saturate (C x) p ((Nat.card G).factorization p) prime
      (Nat.ordProj_dvd_ordProj_of_dvd Nat.card_pos.ne' (C x).card_subgroup_dvd_card p)
    change count (C x) P=_ at norm
    rw [norm]
    change ordProj[p] (Nat.card G) ∣ _
    rw [←(C x).index_mul_card,Nat.ordProj_mul p (Subgroup.index_ne_zero_of_finite (H:=C x)) Nat.card_pos.ne']
    exact Nat.mul_dvd_mul (Nat.ordProj_dvd ..) prev
  have cop : p.Coprime m := Nat.coprime_ordCompl prime Nat.card_pos.ne'
  obtain ⟨A,hA,eq⟩ := weight_mod (G:=G) m P P (cop.symm.pow_right _) localDiv
  have full : m*P=Nat.card G := (mul_comm ..).trans (Nat.ordProj_mul_ordCompl_eq_self _ _)
  have all : count G (m*P)=Nat.card G := by
    rw [full]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv (fun x : G => (pow_card_eq_one' : x^(Nat.card G)=1)))
  have divides : P ∣ count (Subgroup.center G) m * count G P := by
    have dv : P ∣ count (Subgroup.center G) m * count G P + A :=
      eq ▸ (all.symm ▸ Nat.ordProj_dvd (Nat.card G) p)
    exact (Nat.dvd_add_iff_left hA).mpr dv
  letI : CommGroup (Subgroup.center G) := { (inferInstance : Group (Subgroup.center G)) with mul_comm := mul_comm' }
  exact ((abelian_coprime (Subgroup.center G) prime cop).pow_left _).dvd_of_dvd_mul_left divides
termination_by Nat.card G

private theorem saturated_product (G : Type) [Group G] [Finite G] (p m : ℕ) (prime : p.Prime)
    (co : p.Coprime m) : (ordProj[p] (Nat.card G)) ∣ count G (m*(ordProj[p] (Nat.card G))) := by
  classical
  letI := Fintype.ofFinite G
  let P := ordProj[p] (Nat.card G)
  have localDiv (x : G) (_nc : x∉Subgroup.center G) : P ∣ (C x).index*count (C x) P := by
    have norm := saturate (C x) p ((Nat.card G).factorization p) prime
      (Nat.ordProj_dvd_ordProj_of_dvd Nat.card_pos.ne' (C x).card_subgroup_dvd_card p)
    change count (C x) P=_ at norm
    rw [norm]
    change ordProj[p] (Nat.card G) ∣ _
    rw [←(C x).index_mul_card,Nat.ordProj_mul p (Subgroup.index_ne_zero_of_finite (H:=C x)) Nat.card_pos.ne']
    exact Nat.mul_dvd_mul (Nat.ordProj_dvd ..) (saturated (C x) p prime)
  obtain ⟨A,hA,eq⟩ := weight_mod (G:=G) m P P (co.symm.pow_right _) localDiv
  rw [eq]
  exact dvd_add (dvd_mul_of_dvd_right (saturated G p prime) _) hA

private theorem pure_compare (G : Type) [Group G] [Finite G] (p a b : ℕ) (prime : p.Prime)
    (ab : a≤b) : count G (p^a) ≡ count G (p^b) [MOD p^a] := by
  classical
  letI := Fintype.ofFinite G
  let val (j : ℕ) (H : Subgroup G) := if IsCyclic H ∧ Nat.card H ∣ p^j then (Nat.card H).totient else 0
  have sum (j : ℕ) : count G (p^j)=∑ H,val j H := by
    let good := Finset.univ.filter (fun H : Subgroup G => IsCyclic H ∧ Nat.card H∣p^j)
    have e := SemiprimeRoots.totient_count (G:=G) (p^j)
    rw [finsum_eq_sum_of_fintype] at e
    change count G (p^j)=_ at e
    rw [←Finset.sum_subtype good (by simp [good]) (fun H : Subgroup G => (Nat.card H).totient)] at e
    simpa only [good,Finset.sum_filter,val] using e
  rw [sum,sum]
  apply Nat.ModEq.sum
  intro H _
  by_cases small : IsCyclic H ∧ Nat.card H ∣ p^a
  · have big : IsCyclic H ∧ Nat.card H ∣ p^b := ⟨small.1,small.2.trans (pow_dvd_pow _ ab)⟩
    simp only [val,if_pos small,if_pos big,Nat.ModEq.refl]
  by_cases big : IsCyclic H ∧ Nat.card H ∣ p^b
  · obtain ⟨j,_,order⟩ := (Nat.dvd_prime_pow prime).1 big.2
    have high : a<j := by
      by_contra! low
      exact small ⟨big.1,order ▸ pow_dvd_pow p low⟩
    have dv : p^a ∣ (Nat.card H).totient := by
      rw [order,Nat.totient_prime_pow prime (by omega)]
      exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
    simpa only [val,if_pos big,if_neg small] using (Nat.modEq_zero_iff_dvd.mpr dv).symm
  · simp only [val,if_neg big,if_neg small,Nat.ModEq.refl]

/-- Frobenius's divisibility theorem for the roots of unity of a finite
group. Every divisor of its order divides the number of roots. -/
theorem frobenius (G : Type) [Group G] [Finite G] (n : ℕ) (div : n ∣ Nat.card G) :
    n ∣ {x : G | x^n=1}.ncard := by
  classical
  letI := Fintype.ofFinite G
  change n ∣ count G n
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k prime pk
  let m := ordCompl[p] n
  let a := n.factorization p
  let b := (Nat.card G).factorization p
  have nz : n≠0 := (Nat.pos_of_dvd_of_pos div Nat.card_pos).ne'
  have cop : p.Coprime m := Nat.coprime_ordCompl prime nz
  have ab : a≤b := (Nat.factorization_le_iff_dvd nz Nat.card_pos.ne').mpr div p
  have eq : m*p^a=n := (mul_comm ..).trans (Nat.ordProj_mul_ordCompl_eq_self ..)
  have both (j : ℕ) :
      count G (m*p^j) = ∑ y : R G m, count (C y.val) (p^j) := by
    have lim := root_count (G:=G) m (p^j) (cop.symm.pow_right _)
    rwa [finsum_eq_sum_of_fintype] at lim
  have congr : count G (m*p^a) ≡ count G (m*p^b) [MOD p^a] := by
    rw [both,both]
    exact Nat.ModEq.sum (fun y _ => pure_compare (C y.val) p a b prime ab)
  have large := saturated_product G p m prime cop
  have low : p^a ∣ count G n := by
    rw [←eq,←Nat.modEq_zero_iff_dvd]
    exact congr.trans (Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow p ab).trans large))
  exact ((prime.pow_dvd_iff_dvd_ordProj nz).1 pk).trans low

/-- The gcd formulation also handles exponents which do not divide the order. -/
theorem frobenius_gcd (G : Type) [Group G] [Finite G] (n : ℕ) :
    n.gcd (Nat.card G) ∣ {x : G | x^n=1}.ncard := by
  have eq : {x : G | x^n=1}={x : G | x^(n.gcd (Nat.card G))=1} := by
    ext x
    simp only [Set.mem_setOf_eq,←orderOf_dvd_iff_pow_eq_one]
    exact ⟨fun h => Nat.dvd_gcd h (orderOf_dvd_natCard x),fun h => h.trans (Nat.gcd_dvd_left ..)⟩
  rw [eq]
  exact frobenius _ _ (Nat.gcd_dvd_right ..)

/-- For a divisor of the order, at least n elements are n-th roots.
The identity ensures that the multiple in Frobenius's theorem is positive. -/
theorem lower_bound (G : Type) [Group G] [Finite G] (n : ℕ) (h : n∣Nat.card G) :
    n≤{x : G | x^n=1}.ncard := by
  letI : Nonempty (R G n) := ⟨1,one_pow _⟩
  exact Nat.le_of_dvd (Nat.card_pos (α:=R G n)) (frobenius G n h)

/-- If the root count is greater than n, it is already at least 2n. -/
theorem gap (G : Type) [Group G] [Finite G] (n : ℕ) (h : n∣Nat.card G)
    (strict : n<{x : G | x^n=1}.ncard) : 2*n≤{x : G | x^n=1}.ncard := by
  obtain ⟨k,e⟩ := frobenius G n h
  have two : 2≤k := by
    by_contra! small
    interval_cases k <;> simp_all
  rw [e,mul_comm n k]
  exact Nat.mul_le_mul_right n two

private theorem subgroup_bound {G : Type} [Group G] [Finite G] (M : Subgroup G) (n : ℕ) :
    {x : M | x^n=1}.ncard≤{x : G | x^n=1}.ncard := by
  let f : R M n → R G n := fun x => ⟨x.val.val,congrArg Subtype.val x.2⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : R G n => z.val) h)))

theorem minimal_descent (leaf : ∀ (L : Type) [Group L] [Fintype L] (n : ℕ),
    n∣Nat.card L → {x : L | x^n=1}.ncard=n →
    (∀ M : Subgroup L, n∣Nat.card M → M=⊤) →
    (∀ (D : Type) [Group D] [Fintype D] (m : ℕ), Nat.card D < Nat.card L →
      m∣Nat.card D → {x : D | x^m=1}.ncard=m → ∃ H : Subgroup D, ∀ x : D, x∈H ↔ x^m=1) →
    ∃ H : Subgroup L, ∀ x : L, x∈H ↔ x^n=1)
    (G : Type) [Group G] [Fintype G] (n : ℕ) (dv : n∣Nat.card G)
    (count : {x : G | x^n=1}.ncard=n) : ∃ H : Subgroup G, ∀ x : G, x∈H ↔ x^n=1 := by
  classical
  by_cases min : ∀ M : Subgroup G,n∣Nat.card M → M=⊤
  · apply leaf G n dv count min
    intro D _ _ m small div ct
    exact minimal_descent leaf D m div ct
  push_neg at min
  obtain ⟨M,dvM,properM⟩ := min
  have small : Nat.card M<Nat.card G := lt_of_not_ge (fun h => properM (M.eq_top_of_le_card h))
  have eq : {x : M | x^n=1}.ncard=n :=
    le_antisymm ((subgroup_bound M n).trans_eq count) (lower_bound M n dvM)
  obtain ⟨D,hd⟩ := minimal_descent leaf M n dvM eq
  have ds : (D : Set M)={x : M | x^n=1} := Set.ext hd
  have order : Nat.card (D.map M.subtype)=n := by
    rw [Subgroup.card_map_of_injective M.subtype_injective]
    change Nat.card (D : Set M)=n
    rw [Nat.card_coe_set_eq,ds,eq]
  let K := D.map M.subtype
  have incl : (K : Set G) ⊆ {x : G | x^n=1} := fun x hx =>
    orderOf_dvd_iff_pow_eq_one.mp (order ▸ K.orderOf_dvd_natCard hx)
  have ee := Set.eq_of_subset_of_ncard_le incl (show {x : G | x^n=1}.ncard≤(K : Set G).ncard by
    rw [count,←Nat.card_coe_set_eq];exact order.symm.le)
  exact ⟨K,fun g => Set.ext_iff.mp ee g⟩
termination_by Nat.card G
decreasing_by all_goals simpa only [Nat.card_eq_fintype_card] using small

end FrobeniusCount

namespace FrobeniusIndex
variable {G : Type} [Group G] [Finite G]

/-- A Hall kernel of order dividing n reduces the root set exactly to the
preimage of a root set of exponent n/|K| in the quotient. -/
theorem lift_hall (K : Subgroup G) [K.Normal] (t : ℕ)
    (cop : (Nat.card K).Coprime (Nat.card (G ⧸ K))) (x : G) :
    x^(t*Nat.card K)=1 ↔ ((QuotientGroup.mk' K) x)^t=1 := by
  let f := QuotientGroup.mk' K
  constructor
  · intro h
    let z := (f x)^t
    have kill : z^(Nat.card K)=1 := by
      change (f x^t)^(Nat.card K)=1
      rw [←pow_mul,←map_pow,h,map_one]
    apply orderOf_eq_one_iff.mp
    have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one kill) (orderOf_dvd_natCard z)
    rw [cop.gcd_eq_one] at d
    exact Nat.dvd_one.mp d
  · intro h
    have mem : x^t∈K := (QuotientGroup.eq_one_iff _).1 (by
      change f (x^t)=1;rw [map_pow];exact h)
    rw [pow_mul]
    exact congrArg Subtype.val (pow_card_eq_one' (x:=(⟨x^t,mem⟩:K)))

/-- An element not killed by the prime-index exponent forces the full
p-part of the group order to occur in one cyclic Sylow subgroup. -/
theorem cyclic_sylow {n p : ℕ} (prime : p.Prime) (size : Nat.card G=p*n)
    (x : G) (bad : x^n≠1) : ∃ P : Sylow p G,IsCyclic P ∧ x∈Subgroup.centralizer (P:Set G) := by
  classical
  letI : Fact p.Prime := ⟨prime⟩
  obtain ⟨k,eq⟩ := orderOf_dvd_natCard x
  have kp : k≠0 := by intro z;rw [z,mul_zero] at eq;exact Nat.card_pos.ne' eq
  have pk : ¬p∣k := by
    rintro ⟨j,h⟩
    apply bad
    apply orderOf_dvd_iff_pow_eq_one.mp
    refine ⟨j,Nat.eq_of_mul_eq_mul_left prime.pos ?_⟩
    rw [←size,eq,h];ac_rfl
  let u := ordProj[p] (Nat.card G)
  have factor : u=ordProj[p] (orderOf x) := by
    dsimp only [u]
    rw [eq,Nat.ordProj_mul _ (orderOf_pos _).ne' kp]
    simp [Nat.factorization_eq_zero_of_not_dvd pk]
  have du : u ∣ orderOf x := factor ▸ Nat.ordProj_dvd .. 
  let y := x^(orderOf x/u)
  have yo : orderOf y=u := orderOf_pow_orderOf_div (orderOf_pos _).ne' du
  let D := Subgroup.zpowers y
  have dc : Nat.card D=u := (Nat.card_zpowers y).trans yo
  have pg : IsPGroup p D := IsPGroup.of_card (n:=(Nat.card G).factorization p) dc
  obtain ⟨P,le⟩ := pg.exists_le_sylow
  have same : D=(P:Subgroup G) := Subgroup.eq_of_le_of_card_ge le (P.card_eq_multiplicity.trans dc.symm).le
  refine ⟨P,same ▸ (inferInstance : IsCyclic (Subgroup.zpowers y)),?_⟩
  change x∈Subgroup.centralizer ((P:Subgroup G):Set G)
  rw [←same]
  intro z hz
  obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  exact (((Commute.refl x).pow_right _).zpow_right j).symm.eq

/-- A cyclic Sylow subgroup admitting Burnside transfer gives the entire
root set as a normal subgroup for every multiple of its index. -/
theorem cyclic_transfer {p n : ℕ} [Fact p.Prime] (P : Sylow p G) [cy : IsCyclic P]
    (norm : Subgroup.normalizer (P:Set G) ≤ Subgroup.centralizer (P:Set G)) (index_dvd : P.index∣n) :
    ∃ H : Subgroup G,H.Normal ∧ ∀ x : G,x∈H ↔ x^n=1 := by
  classical
  let f := MonoidHom.transferSylow P norm
  let K := f.ker
  have comp : K.IsComplement' (P:Subgroup G) := MonoidHom.ker_transferSylow_isComplement' P norm
  have kc : Nat.card K=P.index := comp.index_eq_card.symm
  have qeq : G ⧸ K ≃* P := comp.symm.QuotientMulEquiv
  letI : IsCyclic (G ⧸ K) := isCyclic_of_surjective qeq.symm.toMonoidHom qeq.symm.surjective
  letI : CommGroup (G ⧸ K) := { (inferInstance : Group (G ⧸ K)) with mul_comm := mul_comm' }
  have cop : (Nat.card K).Coprime (Nat.card (G ⧸ K)) := by
    rw [kc,Nat.card_congr qeq.toEquiv]
    exact P.card_coprime_index.symm
  have dk : Nat.card K ∣ n := kc.symm ▸ index_dvd
  obtain ⟨t,ht⟩ := dk
  let g := (powMonoidHom (α:=G ⧸ K) t).comp (QuotientGroup.mk' K)
  refine ⟨g.ker,inferInstance,fun a => ?_⟩
  change (QuotientGroup.mk' K a)^t=1 ↔ a^n=1
  rw [ht,mul_comm (Nat.card K) t]
  exact (lift_hall K t cop a).symm

/-- For the smallest prime divisor p of |G|, the elements killed by
|G|/p always form a normal subgroup, regardless of the number of roots. -/
theorem min_prime_index (n p : ℕ) (prime : p.Prime) (size : Nat.card G=p*n)
    (least : (Nat.card G).minFac=p) : ∃ H : Subgroup G,H.Normal ∧ ∀ x : G,x∈H ↔ x^n=1 := by
  classical
  by_cases trivial : ∀ x : G,x^n=1
  · exact ⟨⊤,inferInstance,fun x => iff_of_true (Subgroup.mem_top _) (trivial _)⟩
  push_neg at trivial
  obtain ⟨x,hx⟩ := trivial
  obtain ⟨P,cy,_⟩ := cyclic_sylow prime size x hx
  letI : Fact p.Prime := ⟨prime⟩
  apply cyclic_transfer P (cy.normalizer_le_centralizer least)
  exact (prime.coprime_iff_not_dvd.mpr P.not_dvd_index).symm.dvd_of_dvd_mul_left
    (size ▸ (P : Subgroup G).index_dvd_card)
private abbrev Bad (T : Type) [Group T] (n : ℕ) := {x : T // x^n≠1}

private theorem balance (T : Type) [Group T] [Finite T] (n : ℕ) :
    Nat.card (Bad T n) + {x : T | x^n=1}.ncard = Nat.card T := by
  classical
  letI := Fintype.ofFinite T
  change Nat.card {x:T // ¬x^n=1} + Nat.card {x:T // x^n=1} = Nat.card T
  simp only [Nat.card_eq_fintype_card]
  have h := Fintype.card_subtype_compl (fun x:T => x^n=1)
  have le := Fintype.card_subtype_le (fun x:T => x^n=1)
  omega

private theorem local_bound {n p : ℕ} (positive : 0<p) (size : Nat.card G=p*n)
    (T : Subgroup G) : p*Nat.card (Bad T n) ≤ (p-1)*Nat.card T := by
  have d : Nat.card T ∣ p*n := size ▸ T.card_subgroup_dvd_card
  have div := Nat.dvd_gcd d (dvd_mul_left (Nat.card T) p)
  rw [Nat.gcd_mul_left] at div
  have pos := Nat.gcd_pos_of_pos_right n (Nat.card_pos (α:=T))
  have large := Nat.le_of_dvd (Nat.mul_pos positive pos) div
  letI : Nonempty {x:T // x^n=1} := ⟨⟨1,one_pow _⟩⟩
  have rootpos : 0 < {x:T | x^n=1}.ncard := Nat.card_pos (α:={x:T // x^n=1})
  have roots := Nat.le_of_dvd rootpos (FrobeniusCount.frobenius_gcd T n)
  have bal := balance T n
  have pred : p-1+1=p := Nat.sub_add_cancel positive
  nlinarith only [large,Nat.mul_le_mul_left p roots,congrArg (fun a:ℕ => p*a) bal,
    congrArg (fun a:ℕ => a*Nat.card T) pred]

/-- At a prime-index exponent, equality in Frobenius's bound forces
a cyclic Sylow subgroup centralized by its normalizer. -/
theorem prime_index_structure {n p : ℕ} (prime : p.Prime) (size : Nat.card G=p*n)
    (count : {x:G | x^n=1}.ncard=n) :
    ∃ P : Sylow p G, IsCyclic P ∧ Subgroup.normalizer (P:Set G) ≤ Subgroup.centralizer (P:Set G) := by
  classical
  letI : Fact p.Prime := ⟨prime⟩
  letI := Fintype.ofFinite (Sylow p G)
  have bal := balance G n
  rw [count] at bal
  have pn : 0<n := by
    refine Nat.pos_of_dvd_of_pos ?_ (Nat.card_pos (α:=G))
    rw [size];exact dvd_mul_left _ _
  have pr := prime.two_le
  have pred : p-1+1=p := Nat.sub_add_cancel prime.pos
  have positive : 0<Nat.card (Bad G n) := by nlinarith [Nat.mul_le_mul_right n pr]
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp positive).1
  obtain ⟨P,cy,_⟩ := cyclic_sylow prime size x.val x.2
  let C (Q : Sylow p G) := Subgroup.centralizer (Q:Set G)
  let N (Q : Sylow p G) := Subgroup.normalizer (Q:Set G)
  have mass (Q : Sylow p G) : Nat.card (Sylow p G)*Nat.card (N Q)=Nat.card G := by
    rw [Q.card_eq_index_normalizer]
    exact (N Q).index_mul_card
  have same (Q : Sylow p G) : Nat.card (N Q)=Nat.card (N P) :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos ((mass Q).trans (mass P).symm)
  by_contra none
  have strict (Q : Sylow p G) : Nat.card (C Q)<Nat.card (N Q) := by
    by_contra! h
    have eq := Subgroup.eq_of_le_of_card_ge (Subgroup.centralizer_le_normalizer (Q:Set G)) h
    have cyc := isCyclic_of_surjective (P.equiv Q).toMonoidHom (P.equiv Q).surjective
    exact none ⟨Q,cyc,eq.ge⟩
  let f (z : Σ Q:Sylow p G,Bad (C Q) n) : Bad G n :=
    ⟨z.2.val.val,fun h => z.2.2 (Subtype.ext h)⟩
  have onto : Function.Surjective f := by
    intro a
    obtain ⟨Q,_,mem⟩ := cyclic_sylow prime size a.val a.2
    exact ⟨⟨Q,⟨⟨a.val,mem⟩,fun h => a.2 (congrArg Subtype.val h)⟩⟩,rfl⟩
  have cover := Nat.card_le_card_of_surjective f onto
  rw [Nat.card_sigma] at cover
  have point (Q : Sylow p G) : p*Nat.card (Bad (C Q) n) < (p-1)*Nat.card (N P) := by
    rw [←same Q]
    exact (local_bound prime.pos size (C Q)).trans_lt (Nat.mul_lt_mul_of_pos_left (strict Q) (by omega))
  have sum := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun Q _ => point Q)
  rw [←Finset.mul_sum,Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,←Nat.card_eq_fintype_card] at sum
  have full : Nat.card (Sylow p G)*((p-1)*Nat.card (N P))=(p-1)*Nat.card G := by
    rw [←mass P];ac_rfl
  rw [full] at sum
  have impossible := (Nat.mul_le_mul_left p cover).trans_lt sum
  nlinarith only [impossible,congrArg (fun a:ℕ=>p*a) bal,congrArg (fun a:ℕ=>a*Nat.card G) pred,size]

/-- For every prime p, if exactly |G|/p elements are killed by |G|/p,
they form a normal subgroup of index p. -/
theorem prime_index {n p : ℕ} (prime : p.Prime) (size : Nat.card G=p*n)
    (count : {x:G | x^n=1}.ncard=n) :
    ∃ H : Subgroup G,H.Normal ∧ ∀ x : G,x∈H ↔ x^n=1 := by
  letI : Fact p.Prime := ⟨prime⟩
  obtain ⟨P,cy,norm⟩ := prime_index_structure prime size count
  apply cyclic_transfer P norm
  exact (prime.coprime_iff_not_dvd.mpr P.not_dvd_index).symm.dvd_of_dvd_mul_left
    (size ▸ (P : Subgroup G).index_dvd_card)

end FrobeniusIndex

namespace FrobeniusRadical
variable {G : Type} [Group G] [Finite G]

private theorem elementary_inside (N : Subgroup G) [N.Normal] [Group.IsSolvable N] (ne : N≠⊥) :
    ∃ (K : Subgroup G) (p e : ℕ), K.Normal ∧ K≤N ∧ p.Prime ∧ 1<Nat.card K ∧
      Nat.card K=p^e ∧ ∀ x : K,x^p=1 := by
  classical
  letI : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp ((Subgroup.one_lt_card_iff_ne_bot N).2 ne)
  obtain ⟨D,p,e,characteristic,prime,large,ord,exp⟩ := FrobeniusHall.characteristic_prime_power (G:=N)
  letI := characteristic
  let K := D.map N.subtype
  have card : Nat.card K=Nat.card D := Subgroup.card_map_of_injective N.subtype_injective
  refine ⟨K,p,e,inferInstance,fun _ ⟨y,_,ey⟩ => ey ▸ y.property,prime,card ▸ large,card.trans ord,?_⟩
  intro x
  obtain ⟨y,hy,ey⟩ := x.property
  apply Subtype.ext
  change x.val^p=1
  rw [←ey,←map_pow]
  have kill : y^p=1 := congrArg Subtype.val (exp (⟨y,hy⟩ : D))
  rw [kill,map_one]

/-- A normal subgroup killed by n has order dividing n under extremal
root count. Its quotient again has extremal count at n/|K|. -/
theorem quotient_killed {n : ℕ} (dv : n∣Nat.card G) (count : {x : G | x^n=1}.ncard=n)
    (K : Subgroup G) [K.Normal] (kill : ∀ x : K,x^n=1) :
    Nat.card K∣n ∧ n/Nat.card K∣Nat.card (G ⧸ K) ∧
    {x : G ⧸ K | x^(n/Nat.card K)=1}.ncard=n/Nat.card K := by
  let r := Nat.card K
  let s := n.gcd r
  let t := n/s
  have size := Subgroup.card_eq_card_quotient_mul_card_subgroup K
  rw [size] at dv
  have ts : t*s=n := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have np : 0<n := Nat.pos_of_dvd_of_pos dv (Nat.mul_pos Nat.card_pos Nat.card_pos)
  have tp : 0<t := by by_contra! z;rw [Nat.eq_zero_of_le_zero z,zero_mul] at ts;omega
  have rd : s∣r := Nat.gcd_dvd_right ..
  have sr : s≤r := Nat.le_of_dvd Nat.card_pos rd
  have exp (x : K) : x^s=1 :=
    orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (kill x)) (orderOf_dvd_natCard x))
  have td : t∣Nat.card (G ⧸ K) := FrobeniusHall.cancel_gcd dv Nat.card_pos
  have low := FrobeniusCount.lower_bound (G ⧸ K) t td
  have upper := FrobeniusHall.all_lifts K exp t
  rw [ts] at upper
  change r*{x : G ⧸ K | x^t=1}.ncard≤{x : G | x^n=1}.ncard at upper
  rw [count] at upper
  have eq : s=r := by
    have cmp := (Nat.mul_le_mul_left r low).trans upper
    rw [←ts,mul_comm t s] at cmp
    exact le_antisymm sr (Nat.le_of_mul_le_mul_right cmp tp)
  have qt : {x : G ⧸ K | x^t=1}.ncard=t := by
    apply le_antisymm _ low
    apply Nat.le_of_mul_le_mul_left (c:=r) _ Nat.card_pos
    rwa [←ts,eq,mul_comm t r] at upper
  have tr : n/r=t := by dsimp [t];rw [eq]
  refine ⟨?_,?_,?_⟩
  · change r∣n
    exact eq ▸ (show s∣n from Nat.gcd_dvd_left ..)
  · change n/r ∣ Nat.card (G ⧸ K)
    rwa [tr]
  · change {x : G ⧸ K | x^(n/r)=1}.ncard=n/r
    rwa [tr]

/-- A normal subgroup coprime to the exponent preserves the extremal
count at the same exponent in the quotient. -/
theorem quotient_coprime {n : ℕ} (dv : n∣Nat.card G) (count : {x : G | x^n=1}.ncard=n)
    (K : Subgroup G) [K.Normal] (cop : (Nat.card K).Coprime n) :
    n∣Nat.card (G ⧸ K) ∧ {x : G ⧸ K | x^n=1}.ncard=n := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K] at dv
  have hd := cop.symm.dvd_of_dvd_mul_right dv
  exact ⟨hd,le_antisymm ((FrobeniusHall.coprime_lifts K n cop).trans_eq count)
    (FrobeniusCount.lower_bound (G ⧸ K) n hd)⟩

private theorem can_descend_of_solvable {n : ℕ} (N : Subgroup G) [N.Normal] [Group.IsSolvable N]
    (ne : N≠⊥) : ∃ K : Subgroup G, K.Normal ∧ K≠⊥ ∧ K≤N ∧
    ((Nat.card K).Coprime n ∨ ∀ x : K,x^n=1) := by
  obtain ⟨K,p,e,normal,sub,prime,large,ord,exp⟩ := elementary_inside N ne
  refine ⟨K,normal,(Subgroup.one_lt_card_iff_ne_bot K).1 large,sub,?_⟩
  by_cases h : p∣n
  · exact Or.inr (fun x=>orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (exp x)).trans h))
  · exact Or.inl (ord ▸ (prime.coprime_iff_not_dvd.mpr h).pow_left e)

private theorem quotient_step {n : ℕ} (dv : n∣Nat.card G) (count : {x : G | x^n=1}.ncard=n)
    (K : Subgroup G) [K.Normal] (non : K≠⊥)
    (kind : (Nat.card K).Coprime n ∨ ∀ x : K,x^n=1)
    (solve : ∀ m : ℕ, Nat.card (G ⧸ K)<Nat.card G → m∣Nat.card (G ⧸ K) →
        {x : G ⧸ K | x^m=1}.ncard=m → ∃ H : Subgroup (G ⧸ K), Nat.card H=m) :
    ∃ H : Subgroup G, Nat.card H=n := by
  have large := (Subgroup.one_lt_card_iff_ne_bot K).mpr non
  have pos := Nat.card_pos (α:=G ⧸ K)
  have small : Nat.card (G ⧸ K)<Nat.card G := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K];nlinarith
  rcases kind with cop|kill
  · obtain ⟨d,c⟩ := quotient_coprime dv count K cop
    obtain ⟨H,h⟩ := solve n small d c
    obtain ⟨L,hl⟩ := (FrobeniusHall.lift_order K H).2 (h.symm ▸ cop)
    exact ⟨L,hl.trans h⟩
  · obtain ⟨d,quot,ct⟩ := quotient_killed dv count K kill
    obtain ⟨H,h⟩ := solve _ small quot ct
    obtain ⟨L,l⟩ := (FrobeniusHall.lift_order K H).1
    exact ⟨L,by rw [l,h,Nat.div_mul_cancel d]⟩

end FrobeniusRadical

namespace FrobeniusRadical
/-- The extremal Frobenius property, expressed by the existence of a subgroup
of the required order. Its elements exhaust the roots by Lagrange's theorem. -/
private abbrev Extremal (G : Type) [Group G] := ∀ n : ℕ, n∣Nat.card G →
  {x : G | x^n=1}.ncard=n → ∃ H : Subgroup G, Nat.card H=n

private theorem card_of_roots {G : Type} [Group G] {n : ℕ} (count : {g : G | g^n=1}.ncard=n)
    {D : Subgroup G} (h : ∀ g, g∈D ↔ g^n=1) : Nat.card D=n := by
  have ds : (D:Set G)={x:G|x^n=1} := Set.ext h
  change Nat.card (D:Set G)=n
  rw [Nat.card_coe_set_eq,ds,count]

private theorem equiv_transfer {G Q : Type} [Group G] [Group Q] (e : G ≃* Q) (good : Extremal Q) :
    Extremal G := by
  intro n div count
  have eq := Nat.card_congr e.toEquiv
  have same : {x:G | x^n=1}.ncard={x:Q | x^n=1}.ncard := FrobeniusCount.count_iso e n
  obtain ⟨H,h⟩ := good n (eq ▸ div) (same ▸ count)
  exact ⟨H.map e.symm.toMonoidHom,(Subgroup.card_map_of_injective e.symm.injective).trans h⟩

/-- The extremal Frobenius property lifts along every surjection with
solvable kernel, irrespective of the primes shared by kernel and quotient. -/
theorem solvable_extension (G Q : Type) [Group G] [Group Q] [Finite G] [Finite Q]
    (f : G →* Q) (onto : Function.Surjective f) [Group.IsSolvable f.ker]
    (good : Extremal Q) : Extremal G := by
  classical
  by_cases faithful : f.ker=⊥
  · exact equiv_transfer (MulEquiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp faithful,onto⟩) good
  intro n dv ct
  obtain ⟨K,normal,non,sub,kind⟩ := can_descend_of_solvable (n:=n) f.ker faithful
  letI := normal
  let g := QuotientGroup.lift K f sub
  have onto' : Function.Surjective g := QuotientGroup.lift_surjective_of_surjective K f onto sub
  haveI : Group.IsSolvable g.ker := by
    dsimp only [g]
    rw [QuotientGroup.ker_lift]
    exact Group.isSolvable_of_surjective ((QuotientGroup.mk' K).subgroupMap_surjective f.ker)
  have small : Nat.card (G ⧸ K)<Nat.card G := by
    have := (Subgroup.one_lt_card_iff_ne_bot K).2 non
    have := Nat.card_pos (α:=G ⧸ K)
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K];nlinarith
  apply quotient_step dv ct K non kind
  intro m _ div count
  exact solvable_extension (G ⧸ K) Q g onto' good m div count
termination_by Nat.card G

private theorem divisors_sixty : ∀ k : Fin 61, k.val∣60 →
    k.val=1 ∨ k.val=60 ∨ (60/k.val).Prime ∨
    (∃ p e : Fin 6, p.val.Prime ∧ k.val=p.val^e.val) ∨
    (∃ p q : Fin 6, p.val.Prime ∧ q.val.Prime ∧ p≠q ∧ k.val=p.val*q.val) := by decide +kernel

/-- Every group of order sixty satisfies the extremal Frobenius property. -/
theorem order_sixty (G : Type) [Group G] [Finite G] (card : Nat.card G=60) : Extremal G := by
  classical
  intro n dv ct
  have dvd : n∣60 := card ▸ dv
  have le := Nat.le_of_dvd (by decide : 0<60) dvd
  rcases divisors_sixty ⟨n,by omega⟩ dvd with one|all|idx|power|semi
  · exact ⟨⊥,by simpa using one.symm⟩
  · exact ⟨⊤,by simpa using card.trans all.symm⟩
  · obtain ⟨H,_,h⟩ := FrobeniusIndex.prime_index idx (by rw [card,Nat.div_mul_cancel dvd]) ct
    exact ⟨H,card_of_roots ct h⟩
  · obtain ⟨p,e,hp,eq⟩ := power
    letI : Fact p.val.Prime := ⟨hp⟩
    change n=p.val^e.val at eq
    rw [eq] at dv ⊢
    exact Sylow.exists_subgroup_card_pow_prime p.val dv
  · obtain ⟨p,q,hp,hq,ne,eq⟩ := semi
    change n=p.val*q.val at eq
    rw [eq] at dv ct ⊢
    obtain ⟨H,h⟩ := SemiprimeRoots.frobenius_semiprime hp hq (fun h=>ne (Fin.ext h)) dv ct
    exact ⟨H,card_of_roots ct h⟩
end FrobeniusRadical

namespace FrobeniusRadical
private theorem roots_gcd (G : Type) [Group G] [Finite G] (n : ℕ) :
    {x : G | x^n=1} = {x : G | x^(n.gcd (Nat.card G))=1} := by
  ext x
  change x^n=1 ↔ x^_=1
  simp only [←orderOf_dvd_iff_pow_eq_one,Nat.dvd_gcd_iff,orderOf_dvd_natCard,and_true]

/-- If both factors satisfy the extremal Frobenius property, so does their
direct product, even when their orders share primes. -/
theorem direct_product (G Q : Type) [Group G] [Group Q] [Finite G] [Finite Q]
    (left : Extremal G) (right : Extremal Q) : Extremal (G × Q) := by
  intro n dv ct
  let a := n.gcd (Nat.card G)
  let b := n.gcd (Nat.card Q)
  let S := {x : G | x^a=1}
  let T := {x : Q | x^b=1}
  have eq : {z : G×Q | z^n=1}=S ×ˢ T := by
    dsimp only [S,T,a,b]
    rw [←roots_gcd G n,←roots_gcd Q n]
    ext z
    exact Prod.ext_iff
  have ad : a∣Nat.card G := Nat.gcd_dvd_right .. 
  have bd : b∣Nat.card Q := Nat.gcd_dvd_right ..
  have u : a≤S.ncard := FrobeniusCount.lower_bound G a ad
  have v : b≤T.ncard := FrobeniusCount.lower_bound Q b bd
  have ap : 0<a := Nat.gcd_pos_of_pos_right n Nat.card_pos
  have bp : 0<b := Nat.gcd_pos_of_pos_right n Nat.card_pos
  rw [Nat.card_prod] at dv
  have div : n∣a*b := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr dv
  rw [eq,Set.ncard_prod] at ct
  have ab : a*b=n := le_antisymm ((Nat.mul_le_mul u v).trans_eq ct)
    (Nat.le_of_dvd (Nat.mul_pos ap bp) div)
  have hS : S.ncard=a := by
    apply le_antisymm _ u
    apply Nat.le_of_mul_le_mul_right (c:=b) _ bp
    exact (Nat.mul_le_mul_left S.ncard v).trans (ct.trans ab.symm).le
  have hT : T.ncard=b := by
    rw [hS,←ab] at ct
    exact Nat.eq_of_mul_eq_mul_left ap ct
  obtain ⟨A,ha⟩ := left a ad hS
  obtain ⟨B,hb⟩ := right b bd hT
  refine ⟨A.prod B,?_⟩
  rw [Nat.card_congr (A.prodEquiv B).toEquiv,Nat.card_prod,ha,hb,ab]

/-- Every finite direct power of a group of order sixty has the property. -/
theorem powers_of_sixty (Q : Type) [Group Q] [Finite Q] (card : Nat.card Q=60) (r : ℕ) :
    Extremal (Fin r → Q) := by
  induction r with
  | zero =>
    intro n d _
    have one : Nat.card (Fin 0 → Q)=1 := Nat.card_unique
    rw [one] at d
    exact ⟨⊥,by simp [Nat.dvd_one.mp d]⟩
  | succ r ih =>
    let e : (Fin (r+1) → Q) ≃* Q × (Fin r → Q) :=
      { (Fin.consEquiv (fun _ : Fin (r+1) => Q)).symm with map_mul' := fun _ _ => rfl }
    exact equiv_transfer e
      (direct_product Q (Fin r → Q) (order_sixty Q card) ih)

/-- For any solvable extension of a finite power of a group of order sixty,
exactly n roots of xⁿ=1 form a characteristic subgroup of order n. -/
theorem sixty_extension_roots {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q]
    (card : Nat.card Q=60) (r : ℕ) (f : G →* (Fin r → Q)) (onto : Function.Surjective f)
    [Group.IsSolvable f.ker] (n : ℕ) (dv : n∣Nat.card G) (ct : {g : G | g^n=1}.ncard=n) :
    ∃ H : Subgroup G, H.Characteristic ∧ Nat.card H=n ∧ ∀ x : G,x∈H ↔ x^n=1 := by
  obtain ⟨H,h⟩ := solvable_extension G _ f onto (powers_of_sixty Q card r) n dv ct
  have sub : (H : Set G) ⊆ {x : G | x^n=1} := fun _ hx =>
    orderOf_dvd_iff_pow_eq_one.mp (h ▸ H.orderOf_dvd_natCard hx)
  have eq := Set.eq_of_subset_of_ncard_le sub (by rw [ct,←Nat.card_coe_set_eq];exact h.ge)
  have mem (x : G) : x∈H ↔ x^n=1 := Set.ext_iff.mp eq x
  refine ⟨H,?_,h,mem⟩
  constructor
  intro φ
  ext x
  change φ x∈H ↔ x∈H
  rw [mem,mem,←map_pow,φ.map_eq_one_iff]

end FrobeniusRadical

namespace FrobeniusAction
open MulAction
private abbrev Bad (T : Type) [Group T] (n : ℕ) := {x : T // x^n≠1}

private def forget {G X : Type} [Group G] [MulAction G X] {n : ℕ}
    (z : Σ x : X,Bad (stabilizer G x) n) : Bad G n :=
  ⟨z.2.val.val,fun h=>z.2.2 (Subtype.ext h)⟩

private theorem forget_surjective {G X : Type} [Group G] [MulAction G X] {n : ℕ}
    (cover : ∀ g : G, g^n≠1 → ∃ x : X,g • x=x) : Function.Surjective (forget (G:=G) (X:=X) (n:=n)) := by
  intro g
  obtain ⟨x,h⟩ := cover g.val g.2
  exact ⟨⟨x,⟨⟨g.val,h⟩,fun eq=>g.2 (congrArg Subtype.val eq)⟩⟩,rfl⟩

private theorem orbit_mass {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [IsPretransitive G X] (x : X) :
    Nat.card X*Nat.card (stabilizer G x)=Nat.card G := by
  classical
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite X
  have h := card_orbit_mul_card_stabilizer_eq_card_group G x
  simp only [←Nat.card_eq_fintype_card] at h
  rwa [orbit_eq_univ,Nat.card_coe_set_eq,Set.ncard_univ] at h

private theorem incidence_bound {G X : Type} [Group G] [Finite G] [Fintype X] [Nonempty X]
    [MulAction G X] [IsPretransitive G X] {n r : ℕ} (rp : 0<r) (size : Nat.card G=r*n) :
    Nat.card (Σ x : X,Bad (stabilizer G x) n) ≤ (r-1)*n := by
  classical
  let x := Classical.arbitrary X
  have mx := orbit_mass (G:=G) x
  have same (y : X) : Nat.card (stabilizer G y)=Nat.card (stabilizer G x) :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos ((orbit_mass (G:=G) y).trans mx.symm)
  have bound (y : X) : r*Nat.card (Bad (stabilizer G y) n) ≤ (r-1)*Nat.card (stabilizer G x) := by
    rw [←same y]
    exact FrobeniusIndex.local_bound rp size (stabilizer G y)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun y _=>bound y)
  rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,←Nat.card_eq_fintype_card] at sum
  have product : Nat.card X*((r-1)*Nat.card (stabilizer G x))=(r-1)*Nat.card G := by rw [←mx];ring
  rw [product] at sum
  rw [Nat.card_sigma]
  apply Nat.le_of_mul_le_mul_left (c:=r) _ rp
  calc
    _ ≤ (r-1)*Nat.card G := sum
    _ = _ := by rw [size];ring

private theorem bad_bound {G X : Type} [Group G] [Finite G] [Fintype X] [Nonempty X]
    [MulAction G X] [IsPretransitive G X] {n r : ℕ} (rp : 0<r) (size : Nat.card G=r*n)
    (count : {g : G | g^n=1}.ncard=n) :
    Nat.card (Σ x : X,Bad (stabilizer G x) n) ≤ Nat.card (Bad G n) := by
  have bound := incidence_bound (X:=X) rp size
  have bal := FrobeniusIndex.balance G n
  rw [count,size] at bal
  have pred : r-1+1=r := Nat.sub_add_cancel rp
  exact bound.trans (by nlinarith only [bal,congrArg (fun z : ℕ=>z*n) pred])

/-- In a finite transitive action, if every element not killed by n has a
fixed point and exactly n elements are killed by n, each such fixed point is unique. -/
theorem unique_fixed {G X : Type} [Group G] [Finite G] [Finite X] [Nonempty X] [MulAction G X]
    [IsPretransitive G X] {n : ℕ} (dv : n∣Nat.card G) (count : {g : G | g^n=1}.ncard=n)
    (cover : ∀ g : G, g^n≠1 → ∃ x : X,g • x=x) :
    ∀ g : G, g^n≠1 → ∃! x : X,g • x=x := by
  classical
  letI := Fintype.ofFinite X
  let r := Nat.card G/n
  have size : Nat.card G=r*n := (Nat.div_mul_cancel dv).symm
  have rp : 0<r := by
    apply Nat.pos_of_ne_zero
    intro h
    exact (Nat.card_pos (α:=G)).ne' (by simpa only [h,zero_mul] using size)
  let f := forget (G:=G) (X:=X) (n:=n)
  have onto := forget_surjective cover
  have equal := le_antisymm (bad_bound (X:=X) rp size count) (Nat.card_le_card_of_surjective f onto)
  letI := Fintype.ofFinite (Σ x : X,Bad (stabilizer G x) n)
  letI := Fintype.ofFinite (Bad G n)
  have inj := ((Fintype.bijective_iff_surjective_and_card f).2 ⟨onto,by
    simpa only [←Nat.card_eq_fintype_card] using equal⟩).1
  intro g bad
  obtain ⟨x,hx⟩ := cover g bad
  refine ⟨x,hx,?_⟩
  intro y hy
  let flag (a : X) (h : g • a=a) : Σ a : X,Bad (stabilizer G a) n :=
    ⟨a,⟨⟨g,h⟩,fun eq=>bad (congrArg Subtype.val eq)⟩⟩
  exact congrArg Sigma.fst (inj (show f (flag y hy)=f (flag x hx) from rfl))
/-- If all elements not killed by n fix a point, the action degree divides n
and is coprime to |G|/n. Every stabilizer contains precisely n/|X| roots. -/
theorem stabilizer_count {G X : Type} [Group G] [Finite G] [Finite X] [Nonempty X]
    [MulAction G X] [IsPretransitive G X] {n : ℕ} (dv : n∣Nat.card G)
    (count : {g : G | g^n=1}.ncard=n) (cover : ∀ g : G, g^n≠1 → ∃ x : X,g • x=x) :
    Nat.card X∣n ∧ (Nat.card X).Coprime (Nat.card G/n) ∧
      ∀ x : X, {g : stabilizer G x | g^n=1}.ncard=n/Nat.card X := by
  classical
  letI := Fintype.ofFinite X
  let r := Nat.card G/n
  let d := Nat.card X
  have dp : 0<d := Nat.card_pos
  have size : Nat.card G=r*n := (Nat.div_mul_cancel dv).symm
  have rp : 0<r := by
    apply Nat.pos_of_ne_zero
    intro h
    exact (Nat.card_pos (α:=G)).ne' (by simpa only [h,zero_mul] using size)
  let T := stabilizer G (Classical.arbitrary X)
  let s := Nat.card T
  have ms : d*s=Nat.card G := orbit_mass _
  have same (x : X) : Nat.card (stabilizer G x)=s :=
    Nat.eq_of_mul_eq_mul_left dp ((orbit_mass (G:=G) x).trans ms.symm)
  let b (x : X) := Nat.card (Bad (stabilizer G x) n)
  let R (x : X) := {g : stabilizer G x | g^n=1}.ncard
  have balance (x : X) : b x+R x=s := (FrobeniusIndex.balance (stabilizer G x) n).trans (same x)
  have localBound (x : X) : r*b x≤(r-1)*s :=
    (FrobeniusIndex.local_bound rp size (stabilizer G x)).trans_eq (congrArg ((r-1)*·) (same x))
  have total := Nat.card_le_card_of_surjective _ (forget_surjective cover)
  rw [Nat.card_sigma] at total
  have globalBalance := FrobeniusIndex.balance G n
  rw [count] at globalBalance
  have pred : r-1+1=r := Nat.sub_add_cancel rp
  have localEq (x : X) : r*b x=(r-1)*s := by
    by_contra neq
    have less := Finset.sum_lt_sum (s:=Finset.univ) (fun y _=>localBound y)
      ⟨x,Finset.mem_univ _,lt_of_le_of_ne (localBound x) neq⟩
    rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,←Nat.card_eq_fintype_card] at less
    change r*(∑ y,b y)<d*((r-1)*s) at less
    change Nat.card (Bad G n)≤∑ y,b y at total
    have cap := (Nat.mul_le_mul_left r total).trans_lt less
    have rhs : d*((r-1)*s)=(r-1)*Nat.card G := by rw [←ms];ring
    rw [rhs] at cap
    nlinarith only [cap,size,congrArg (fun z:ℕ=>r*z) globalBalance,congrArg (fun z:ℕ=>z*Nat.card G) pred]
  have sc (x : X) : s=r*R x := by
    nlinarith only [localEq x,congrArg (fun z:ℕ=>r*z) (balance x),congrArg (fun z:ℕ=>z*s) pred]
  have dc (x : X) : d*R x=n := by
    apply Nat.eq_of_mul_eq_mul_left rp
    calc r*(d*R x)=d*(r*R x) := by ring
         _=r*n := by rw [←sc x,ms,size]
  let a := Classical.arbitrary X
  have ap : 0<R a := by
    letI : Nonempty {g : stabilizer G a // g^n=1} := ⟨⟨1,one_pow _⟩⟩
    exact Nat.card_pos (α:={g : stabilizer G a // g^n=1})
  refine ⟨⟨R a,(dc a).symm⟩,?_,?_⟩
  · have lower := Nat.le_of_dvd ap (FrobeniusCount.frobenius_gcd (stabilizer G a) n)
    rw [same a,sc a,←dc a,Nat.gcd_mul_right] at lower
    change d.Coprime r
    change d.gcd r=1
    have le : d.gcd r≤1 := Nat.le_of_mul_le_mul_right (c:=R a) (by simpa using lower) ap
    exact le_antisymm le (Nat.gcd_pos_of_pos_left r dp)
  · intro x
    change R x=n/d
    rw [←dc x,Nat.mul_div_cancel_left _ dp]

end FrobeniusAction

namespace FrobeniusFusion
open MulAction
variable {G : Type} [Group G] [Finite G]

private theorem commutes_unique {n : ℕ} (dv : n∣Nat.card G) (ct : {g:G | g^n=1}.ncard=n)
    (y : G) (cover : ∀ g : G,g^n≠1 → ∃ u : G,Commute g (u*y*u⁻¹))
    {g : G} (bad : g^n≠1) (u v : G)
    (hu : Commute g (u*y*u⁻¹)) (hv : Commute g (v*y*v⁻¹)) : u*y*u⁻¹=v*y*v⁻¹ := by
  letI : Finite (ConjAct G) := Finite.of_equiv G ConjAct.toConjAct.toEquiv
  let X := orbit (ConjAct G) y
  let point (a : G) : X := ⟨a*y*a⁻¹,⟨ConjAct.toConjAct a,rfl⟩⟩
  letI : Nonempty X := ⟨point 1⟩
  have fixed (a b : G) (h : Commute a (b*y*b⁻¹)) : ConjAct.toConjAct a • point b=point b := by
    apply Subtype.ext
    exact (mul_inv_eq_iff_eq_mul).2 h.eq
  have total (a : ConjAct G) (ha : a^n≠1) : ∃ x : X,a • x=x := by
    obtain ⟨u,hu⟩ := cover (ConjAct.ofConjAct a) ha
    exact ⟨point u,fixed _ _ hu⟩
  obtain ⟨x,_,unique⟩ := FrobeniusAction.unique_fixed (G:=ConjAct G) dv ct total (ConjAct.toConjAct g) bad
  exact congrArg Subtype.val ((unique _ (fixed _ _ hu)).trans (unique _ (fixed _ _ hv)).symm)

private theorem cyclic_torsion {K : Type} [Group K] [Finite K] [IsCyclic K] {p : ℕ}
    (prime : p.Prime) {z y : K} (oz : orderOf z=p) (kill : y^p=1) : y∈Subgroup.zpowers z := by
  classical
  letI := Fintype.ofFinite K
  let H := Subgroup.zpowers z
  have size : Nat.card H=p := (Nat.card_zpowers z).trans oz
  have sub : (H:Set K) ⊆ {x:K | x^p=1} := fun _ hx=>
    orderOf_dvd_iff_pow_eq_one.mp (size ▸ H.orderOf_dvd_natCard hx)
  have upper : {x:K | x^p=1}.ncard≤p := by
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_ofPred]
    exact IsCyclic.card_pow_eq_one_le (α:=K) prime.pos
  have eq := Set.eq_of_subset_of_ncard_le sub (upper.trans (by rw [←Nat.card_coe_set_eq];exact size.ge))
  exact Set.ext_iff.mp eq _ |>.mpr kill

private theorem prime_part {n p k : ℕ} (prime : p.Prime) (size : Nat.card G=p^k*n)
    (g : G) (bad : g^n≠1) : p∣orderOf g := by
  by_contra absent
  have cop := (prime.coprime_iff_not_dvd.mpr absent).pow_left k
  exact bad (orderOf_dvd_iff_pow_eq_one.mp (cop.symm.dvd_of_dvd_mul_left (size ▸ orderOf_dvd_natCard g)))

/-- If the index of the exponent is a power of p and a Sylow p-subgroup
is cyclic, every element not killed by n centralizes a conjugate of each
p-torsion element of that Sylow subgroup. -/
private theorem cyclic_cover {n p k : ℕ} [hp : Fact p.Prime] (size : Nat.card G=p^k*n)
    (P : Sylow p G) [IsCyclic P] (y : P) (kill : y^p=1) (g : G) (bad : g^n≠1) :
    ∃ u : G,Commute g (u*(y:G)*u⁻¹) := by
  let z := g^(orderOf g/p)
  have oz : orderOf z=p := orderOf_pow_orderOf_div (orderOf_pos _).ne' (prime_part hp.out size g bad)
  have pg : IsPGroup p (Subgroup.zpowers z) :=
    IsPGroup.of_card (n:=1) (by rw [Nat.card_zpowers,oz,pow_one])
  obtain ⟨Q,hQ⟩ := pg.exists_le_sylow
  have zQ : z∈Q := hQ (Subgroup.mem_zpowers z)
  obtain ⟨u,h⟩ := MulAction.exists_smul_eq G P Q
  subst Q
  let e := P.equivSMul u
  letI : IsCyclic (u • P : Sylow p G) := isCyclic_of_surjective e.toMonoidHom e.surjective
  let Z : (u • P : Sylow p G) := ⟨z,zQ⟩
  have Zo : orderOf Z=p := (Subgroup.orderOf_coe Z).symm.trans oz
  have mem := cyclic_torsion hp.out Zo (y:=e y) (by rw [←map_pow,kill,map_one])
  obtain ⟨j,ej⟩ := Subgroup.mem_zpowers_iff.mp mem
  have E : z^j=u*(y:G)*u⁻¹ := congrArg Subtype.val ej
  exact ⟨u,E ▸ (((Commute.refl g).pow_right _).zpow_right j)⟩


/-- A coprime-order automorphism of an abelian p-group which fixes its
elements killed by p fixes the whole group. -/
private theorem rigid {A : Type} [CommGroup A] {p m : ℕ} (P : IsPGroup p A)
    (co : m.Coprime p) (φ : MulAut A) (period : φ^m=1) (tors : ∀ y : A,y^p=1 → φ y=y) :
    φ=1 := by
  have finite_level (k : ℕ) (x : A) (kill : x^(p^k)=1) : φ x=x := by
    induction k generalizing x with
    | zero => simp only [pow_zero,pow_one] at kill;subst x;exact map_one _
    | succ k ih =>
      have lower : (x^p)^(p^k)=1 := by rw [←pow_mul,←pow_succ'];exact kill
      have fixed := ih (x^p) lower
      let d := φ x / x
      have dp : d^p=1 := by dsimp [d];rw [div_pow,←map_pow,fixed,div_self']
      have df := tors d dp
      have step (i : ℕ) : (φ^i) x=d^i*x := by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [pow_succ' φ,MulAut.mul_apply,ih,map_mul,map_pow,df,pow_succ]
          rw [mul_assoc,show d*x=φ x by simp [d]]
      have dm : d^m=1 := by
        have h := step m
        rw [period] at h
        exact mul_right_cancel (show d^m*x=1*x by simpa using h.symm)
      have div := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one dm) (orderOf_dvd_of_pow_eq_one dp)
      rw [co.gcd_eq_one] at div
      exact div_eq_one.mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp div))
  ext x
  obtain ⟨k,hk⟩ := P x
  exact finite_level k x hk

/-- Fixing the p-torsion suffices to centralize an abelian Sylow subgroup. -/
private theorem normalizer_rigid {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G) [IsMulCommutative P]
    (fixed : ∀ g : G,g∈Subgroup.normalizer (P:Set G) → ∀ y : P,y^p=1 → Commute g (y:G)) :
    Subgroup.normalizer (P:Set G)≤Subgroup.centralizer (P:Set G) := by
  classical
  let S : Subgroup G := P
  let N := Subgroup.normalizer (S:Set G)
  let f := S.normalizerMonoidHom
  let m := f.ker.index
  have sub : S≤Subgroup.centralizer (S:Set G) := Subgroup.le_centralizer_iff_isMulCommutative.mpr inferInstance
  have md : m∣P.index := by
    change S.normalizerMonoidHom.ker.index∣S.index
    rw [Subgroup.normalizerMonoidHom_ker]
    exact (Subgroup.relIndex_dvd_of_le_left N sub).trans (Subgroup.relIndex_dvd_index_of_le S.le_normalizer)
  have cop : m.Coprime p := (hp.out.coprime_iff_not_dvd.mpr (fun d=>P.not_dvd_index (d.trans md))).symm
  intro g hg
  let a : N := ⟨g,hg⟩
  let φ := f a
  have per : φ^m=1 := by
    change (f a)^m=1
    rw [←map_pow];exact f.ker.pow_index_mem a
  have tors (y : P) (kill : y^p=1) : φ y=y := by
    apply Subtype.ext
    change g*(y:G)*g⁻¹=(y:G)
    exact mul_inv_eq_iff_eq_mul.mpr (fixed g hg y kill).eq
  letI : CommGroup P := { (inferInstance : Group P) with mul_comm := mul_comm' }
  have eq := rigid P.2 cop φ per tors
  have mem : a∈S.normalizerMonoidHom.ker := eq
  rw [Subgroup.normalizerMonoidHom_ker] at mem
  exact mem

/-- At every prime-power index, a cyclic Sylow subgroup and extremal root
count force Burnside's normal-complement condition. -/
theorem prime_power_structure {n p k : ℕ} [hp : Fact p.Prime] (hk : 0<k) (size : Nat.card G=p^k*n)
    (ct : {g:G | g^n=1}.ncard=n) (P : Sylow p G) [IsCyclic P] :
    Subgroup.normalizer (P:Set G)≤Subgroup.centralizer (P:Set G) := by
  classical
  have idv : P.index∣n := ((hp.out.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left k).symm.dvd_of_dvd_mul_left
    (size ▸ (P:Subgroup G).index_dvd_card)
  have dv : n∣Nat.card G := size ▸ dvd_mul_left n (p^k)
  have np := Nat.pos_of_dvd_of_pos dv (Nat.card_pos (α:=G))
  obtain ⟨t,gen⟩ := IsCyclic.exists_generator (α:=P)
  have bad : (t:G)^n≠1 := by
    intro kill
    have ord := orderOf_dvd_of_pow_eq_one (show t^n=1 from Subtype.ext kill)
    rw [orderOf_eq_card_of_forall_mem_zpowers gen] at ord
    have d := P.card_coprime_index.symm.mul_dvd_of_dvd_of_dvd idv ord
    rw [Subgroup.index_mul_card,size] at d
    have le := Nat.le_of_dvd np d
    have big := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow hk.ne' hp.out.one_lt) np
    omega
  apply normalizer_rigid P
  intro g hg y kill
  let φ := (P:Subgroup G).normalizerMonoidHom ⟨g,hg⟩
  have cover := cyclic_cover size P y kill
  have one : Commute (t:G) (1*(y:G)*1⁻¹) := by
    simpa only [one_mul,inv_one,mul_one] using (show Commute (t:G) (y:G) from congrArg Subtype.val (mul_comm' t y))
  have two : Commute (t:G) (g*(y:G)*g⁻¹) := by
    exact congrArg Subtype.val (mul_comm' t (φ y))
  have eq := commutes_unique dv ct (y:G) cover bad g 1 two one
  apply mul_inv_eq_iff_eq_mul.mp
  simpa using eq

/-- For a cyclic Sylow p-subgroup, the full extremal Frobenius conjecture
holds for every exponent whose index is any power of p. -/
theorem prime_power_index {n p k : ℕ} [hp : Fact p.Prime] (size : Nat.card G=p^k*n)
    (ct : {g:G | g^n=1}.ncard=n) (P : Sylow p G) [IsCyclic P] :
    ∃ H : Subgroup G,H.Normal ∧ ∀ x : G,x∈H ↔ x^n=1 := by
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · simp only [pow_zero,one_mul] at size
    exact ⟨⊤,inferInstance,fun x=>iff_of_true (Subgroup.mem_top _)
      (size ▸ (pow_card_eq_one' (x:=x)))⟩
  · apply FrobeniusIndex.cyclic_transfer P (prime_power_structure pos size ct P)
    exact ((hp.out.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left k).symm.dvd_of_dvd_mul_left
      (size ▸ (P:Subgroup G).index_dvd_card)
end FrobeniusFusion

namespace FrobeniusFusion
variable {G : Type} [Group G] [Finite G]

/-- A cyclic quotient by a normal Hall subgroup gives exactly n roots
for each divisor n of the group order containing the order of the kernel. -/
theorem exact_hall_cyclic (K : Subgroup G) [K.Normal] [IsCyclic (G ⧸ K)]
    (cop : (Nat.card K).Coprime (Nat.card (G ⧸ K))) {n : ℕ}
    (dv : n∣Nat.card G) (dk : Nat.card K∣n) : {g:G | g^n=1}.ncard=n := by
  classical
  obtain ⟨t,rfl⟩ := dk
  have kp := Nat.card_pos (α:=K)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K,mul_comm (Nat.card K) t] at dv
  have td : t∣Nat.card (G ⧸ K) := Nat.dvd_of_mul_dvd_mul_right kp dv
  have tp := Nat.pos_of_dvd_of_pos td (Nat.card_pos (α:=G ⧸ K))
  letI := Fintype.ofFinite (G ⧸ K)
  let T := {x : G ⧸ K | x^t=1}
  have tc : T.ncard=t := by
    apply le_antisymm _ (FrobeniusCount.lower_bound _ _ td)
    rw [Set.ncard_eq_toFinset_card']
    change {x : G ⧸ K | x^t=1}.toFinset.card≤t
    rw [Set.toFinset_ofPred]
    exact IsCyclic.card_pow_eq_one_le (α:=G ⧸ K) tp
  have eq : {g:G | g^(Nat.card K*t)=1}=QuotientGroup.mk ⁻¹' T := by
    ext g
    rw [mul_comm (Nat.card K) t]
    exact FrobeniusIndex.lift_hall K t cop g
  rw [eq,←Nat.card_coe_set_eq,QuotientGroup.card_preimage_mk,Nat.card_coe_set_eq,tc]

/-- For cyclic Sylow p-subgroups, equality at any positive prime-power
index is equivalent to the normalizer centralizing the Sylow subgroup. -/
theorem count_iff_normalizer {p k n : ℕ} [hp : Fact p.Prime] (hk : 0<k)
    (size : Nat.card G=p^k*n) (P : Sylow p G) [IsCyclic P] :
    {g:G | g^n=1}.ncard=n ↔ Subgroup.normalizer (P:Set G)≤Subgroup.centralizer (P:Set G) := by
  refine ⟨fun ct=>prime_power_structure hk size ct P,?_⟩
  intro norm
  let f := MonoidHom.transferSylow P norm
  let K := f.ker
  have comp : K.IsComplement' (P:Subgroup G) := MonoidHom.ker_transferSylow_isComplement' P norm
  have kc : Nat.card K=P.index := comp.index_eq_card.symm
  have qeq : G ⧸ K ≃* P := comp.symm.QuotientMulEquiv
  letI : IsCyclic (G ⧸ K) := isCyclic_of_surjective qeq.symm.toMonoidHom qeq.symm.surjective
  apply exact_hall_cyclic K
  · rw [kc,Nat.card_congr qeq.toEquiv];exact P.card_coprime_index.symm
  · exact size ▸ dvd_mul_left n (p^k)
  · rw [kc]
    exact ((hp.out.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left k).symm.dvd_of_dvd_mul_left
      (size ▸ (P:Subgroup G).index_dvd_card)

/-- Extremality at one positive p-power index forces extremality at every
positive p-power index for the same cyclic Sylow subgroup. -/
theorem simultaneous_indices {p i j n m : ℕ} [Fact p.Prime] (hi : 0 < i) (hj : 0 < j)
    (sn : Nat.card G=p^i*n) (sm : Nat.card G=p^j*m) (P : Sylow p G) [IsCyclic P] :
    {g:G | g^n=1}.ncard=n ↔ {g:G | g^m=1}.ncard=m :=
  (count_iff_normalizer hi sn P).trans (count_iff_normalizer hj sm P).symm
end FrobeniusFusion

namespace FrobeniusLines
open Subgroup
variable {G : Type} [Group G] [Finite G]

/-- Any two order-p subgroups are conjugate, expressed on generators. -/
private abbrev oneClass (G : Type) [Group G] (p : ℕ) :=
  ∀ x y : G,orderOf x=p → orderOf y=p → ∃ u : G,u*x*u⁻¹∈zpowers y

private theorem conjugate_cover {p k n : ℕ} [hp : Fact p.Prime] (size : Nat.card G=p^k*n)
    (cl : oneClass G p) (x : G) (ox : orderOf x=p) (g : G) (bad : g^n≠1) :
    ∃ u : G, Commute g (u*x*u⁻¹) := by
  let y := g^(orderOf g/p)
  have oy : orderOf y=p := orderOf_pow_orderOf_div (orderOf_pos _).ne' (FrobeniusFusion.prime_part hp.out size g bad)
  obtain ⟨u,hu⟩ := cl x y ox oy
  obtain ⟨i,eq⟩ := Subgroup.mem_zpowers_iff.mp hu
  exact ⟨u,eq ▸ (((Commute.refl g).pow_right _).zpow_right i)⟩

/-- If all order-p subgroups are conjugate, each nonroot centralizes
exactly one order-p subgroup at an extremal prime-power index. -/
theorem unique_line {p k n : ℕ} [hp : Fact p.Prime] (size : Nat.card G=p^k*n)
    (ct : {g:G | g^n=1}.ncard=n) (cl : oneClass G p) {g : G} (bad : g^n≠1)
    {x y : G} (ox : orderOf x=p) (oy : orderOf y=p) (gx : Commute g x) (gy : Commute g y) :
    x∈zpowers y := by
  obtain ⟨u,hu⟩ := cl x y ox oy
  obtain ⟨i,eq⟩ := Subgroup.mem_zpowers_iff.mp hu
  have gu : Commute g (u*x*u⁻¹) := eq ▸ gy.zpow_right i
  have g1 : Commute g (1*x*1⁻¹) := by simpa using gx
  have same := FrobeniusFusion.commutes_unique (size ▸ dvd_mul_left n (p^k)) ct x
    (conjugate_cover size cl x ox) bad u 1 gu g1
  simpa using (same ▸ hu : 1*x*1⁻¹∈zpowers y)

private theorem rank_bound (p k : ℕ) : ∀ (A : Type) [CommGroup A] [Finite A],
    Nat.card (powMonoidHom (α:=A) p).ker ≤ p → (∀ a : A,a^(p^k)=1) → Nat.card A≤p^k := by
  induction k with
  | zero =>
    intro A _ _ _ exp
    haveI : Subsingleton A := ⟨fun x y=>by simpa using (exp x).trans (exp y).symm⟩
    simp [Nat.card_unique]
  | succ k ih =>
    intro A _ _ small exp
    let f := powMonoidHom (α:=A) p
    let R := f.range
    let h := powMonoidHom (α:=R) p
    let emb (x : h.ker) : f.ker := ⟨x.val.val,congrArg Subtype.val x.2⟩
    have dim : Nat.card h.ker≤p := (Nat.card_le_card_of_injective emb
      (fun _ _ e=>Subtype.ext (Subtype.ext (congrArg (fun z : f.ker=>z.val) e)))).trans small
    have killed (a : R) : a^(p^k)=1 := by
      obtain ⟨x,hx⟩ := a.2
      apply Subtype.ext
      change (a:A)^(p^k)=1
      rw [←hx]
      change (x^p)^(p^k)=1
      rw [←pow_mul,←pow_succ'];exact exp x 
    have bound := ih R dim killed
    rw [←f.ker.card_mul_index,Subgroup.index_ker,pow_succ,mul_comm (p^k) p]
    exact Nat.mul_le_mul small bound

/-- A finite abelian p-group with at most p elements killed by p is cyclic. -/
private theorem cyclic_of_rank_one {p : ℕ} [Fact p.Prime] {A : Type} [CommGroup A] [Finite A]
    (pg : IsPGroup p A) (small : Nat.card (powMonoidHom (α:=A) p).ker≤p) : IsCyclic A := by
  obtain ⟨k,eq⟩ := isPGroup_iff_exponent_eq_pow.mp pg
  obtain ⟨x,ox⟩ := Monoid.exists_orderOf_eq_exponent (G:=A) Monoid.ExponentExists.of_finite
  apply isCyclic_of_card_le_orderOf x
  rw [ox,eq]
  exact rank_bound p k A small (fun a=>eq ▸ Monoid.pow_exponent_eq_one a)

private theorem sylow_nonroot {n p k : ℕ} [hp : Fact p.Prime] (pos : 0<k) (size : Nat.card G=p^k*n)
    (ct : {g:G | g^n=1}.ncard=n) (P : Sylow p G) : ∃ t : P,t^n≠1 := by
  classical
  have dv : n∣Nat.card G := size ▸ dvd_mul_left n (p^k)
  have np := Nat.pos_of_dvd_of_pos dv (Nat.card_pos (α:=G))
  obtain ⟨g,bad⟩ : ∃ g:G,g^n≠1 := by
    by_contra! all
    have same : {g:G | g^n=1}=Set.univ := Set.eq_univ_of_forall all
    rw [same,Set.ncard_univ,size] at ct
    have h := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow pos.ne' hp.out.one_lt) np
    omega
  have idv : P.index∣n := ((hp.out.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left k).symm.dvd_of_dvd_mul_left
    (size ▸ (P:Subgroup G).index_dvd_card)
  obtain ⟨s,hs⟩ := idv
  let z := g^P.index
  have kill : z^(Nat.card P)=1 := by
    dsimp [z];rw [←pow_mul,Subgroup.index_mul_card,pow_card_eq_one']
  have badz : z^n≠1 := by
    intro yes
    have co := P.card_coprime_index.coprime_dvd_left (orderOf_dvd_of_pow_eq_one kill)
    have div := co.dvd_of_dvd_mul_left (hs ▸ orderOf_dvd_of_pow_eq_one yes)
    apply bad
    rw [hs,pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp div
  have pgroup : IsPGroup p (zpowers z) := by
    apply IsPGroup.of_card_dvd_pow (n:=(Nat.card G).factorization p)
    rw [Nat.card_zpowers,←P.card_eq_multiplicity]
    exact orderOf_dvd_of_pow_eq_one kill
  obtain ⟨Q,hQ⟩ := pgroup.exists_le_sylow
  let v : Q := ⟨z,hQ (Subgroup.mem_zpowers z)⟩
  let e := P.equiv Q
  refine ⟨e.symm v,?_⟩
  intro h
  have h' := congrArg e h
  rw [map_pow,map_one,e.apply_symm_apply] at h'
  exact badz (congrArg Subtype.val h')

/-- An extremal positive p-power index forbids any nontrivial action of
the normalizer of an order-p subgroup on that subgroup, provided all such
subgroups are conjugate. The Sylow subgroups may be nonabelian. -/
theorem line_normalizer {p k n : ℕ} [hp : Fact p.Prime] (pos : 0<k) (size : Nat.card G=p^k*n)
    (ct : {g:G | g^n=1}.ncard=n) (cl : oneClass G p) (y : G) (oy : orderOf y=p) :
    Subgroup.normalizer (zpowers y:Set G)≤Subgroup.centralizer (zpowers y:Set G) := by
  let P : Sylow p G := default
  obtain ⟨t,bt⟩ := sylow_nonroot pos size ct P
  have bad : (t:G)^n≠1 := fun h=>bt (Subtype.ext h)
  let cover := conjugate_cover size cl y oy
  obtain ⟨u,hu⟩ := cover t bad
  intro w hw
  have mem := ((Subgroup.mem_normalizer_iff.mp hw) y).mp (Subgroup.mem_zpowers y)
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp mem
  let e := MulAut.conj u
  have val : e (w*y*w⁻¹)=(u*w)*y*(u*w)⁻¹ := by simp [e,MulAut.conj_apply,mul_assoc]
  have hu' : Commute (t:G) (e y) := hu
  have h2 : Commute (t:G) ((u*w)*y*(u*w)⁻¹) := by
    rw [←val,←hj,map_zpow]
    exact hu'.zpow_right j
  have eq := FrobeniusFusion.commutes_unique (size ▸ dvd_mul_left n (p^k)) ct y cover bad (u*w) u h2 hu
  have fixes : w*y*w⁻¹=y := e.injective (val.trans eq)
  have cw : Commute w y := mul_inv_eq_iff_eq_mul.mp fixes
  intro z hz
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  exact (cw.zpow_right i).symm.eq

/-- When order-p subgroups form one conjugacy class, extremality at any
positive p-power index forces each abelian Sylow p-subgroup to be cyclic. -/
theorem abelian_rigidity {p k n : ℕ} [hp : Fact p.Prime] (pos : 0<k) (size : Nat.card G=p^k*n)
    (ct : {g:G | g^n=1}.ncard=n) (cl : oneClass G p) (P : Sylow p G) [IsMulCommutative P] :
    IsCyclic P := by
  letI : CommGroup P := { (inferInstance : Group P) with mul_comm := mul_comm' }
  obtain ⟨t,bad⟩ := sylow_nonroot pos size ct P
  have bad' : (t:G)^n≠1 := fun h=>bad (Subtype.ext h)
  let y := t^(orderOf t/p)
  have dp : p∣orderOf t := by
    rw [←Subgroup.orderOf_coe t]
    exact FrobeniusFusion.prime_part hp.out size t bad'
  have oy : orderOf y=p := orderOf_pow_orderOf_div (orderOf_pos _).ne' dp
  apply cyclic_of_rank_one P.2
  let E := (powMonoidHom (α:=P) p).ker
  have sub : E≤zpowers y := by
    intro x hx
    by_cases one : x=1
    · rw [one];exact Subgroup.one_mem _
    have ox : orderOf x=p := orderOf_eq_prime (show x^p=1 from hx) one
    have line := unique_line size ct cl bad' ((Subgroup.orderOf_coe x).trans ox) ((Subgroup.orderOf_coe y).trans oy)
      (show Commute (t:G) x from congrArg Subtype.val (mul_comm t x))
      (show Commute (t:G) y from congrArg Subtype.val (mul_comm t y))
    obtain ⟨i,h⟩ := Subgroup.mem_zpowers_iff.mp line
    exact Subgroup.mem_zpowers_iff.mpr ⟨i,Subtype.ext h⟩
  exact (Subgroup.card_le_of_le sub).trans (by rw [Nat.card_zpowers,oy])
/-- The extremal roots form a normal subgroup at all p-power indices
if the Sylow subgroup is abelian and the order-p subgroups are conjugate. -/
theorem abelian_index {p k n : ℕ} [Fact p.Prime] (size : Nat.card G=p^k*n)
    (ct : {g:G | g^n=1}.ncard=n) (cl : oneClass G p) (P : Sylow p G) [IsMulCommutative P] :
    ∃ H : Subgroup G,H.Normal ∧ ∀ x : G,x∈H ↔ x^n=1 := by
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · simp only [pow_zero,one_mul] at size
    exact ⟨⊤,inferInstance,fun x=>iff_of_true (Subgroup.mem_top _) (size ▸ (pow_card_eq_one' (x:=x)))⟩
  · letI := abelian_rigidity pos size ct cl P
    exact FrobeniusFusion.prime_power_index size ct P
end FrobeniusLines

namespace FrobeniusDensity
open MulAction Subgroup

/-- If every element outside the n-th roots fixes at least m points in
a transitive action, their number times m is bounded by |G|-n. -/
theorem fixed_point_bound {G X : Type} [Group G] [Finite G] [Finite X] [Nonempty X]
    [MulAction G X] [IsPretransitive G X] {n m : ℕ} (dv : n∣Nat.card G)
    (fixed : ∀ g : G,g^n≠1 → m≤Nat.card {x : X // g • x=x}) :
    m*(Nat.card G-{g:G | g^n=1}.ncard)≤Nat.card G-n := by
  classical
  letI := Fintype.ofFinite X
  let B := FrobeniusAction.Bad G n
  letI := Fintype.ofFinite B
  let J := Σ x : X,FrobeniusAction.Bad (stabilizer G x) n
  let F (g : B) := {x : X // g.val • x=x}
  let e : (Σ g : B,F g) ≃ J := {
    toFun := fun ⟨g,x⟩=>⟨x.val,⟨⟨g.val,x.2⟩,fun h=>g.2 (congrArg Subtype.val h)⟩⟩
    invFun := fun ⟨x,g⟩=>⟨⟨g.val.val,fun h=>g.2 (Subtype.ext h)⟩,⟨x,g.val.2⟩⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  let r := Nat.card G/n
  have size : Nat.card G=r*n := (Nat.div_mul_cancel dv).symm
  have rp : 0<r := by
    apply Nat.pos_of_ne_zero
    intro zz
    rw [zz,zero_mul] at size
    exact (Nat.card_pos (α:=G)).ne' size
  have cap := FrobeniusAction.incidence_bound (X:=X) rp size
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun (g : B) _=>fixed g.val g.2)
  change ∑ _g : B,m≤∑ g : B,Nat.card (F g) at sum
  rw [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,←Nat.card_eq_fintype_card,
    ←Nat.card_sigma,Nat.card_congr e] at sum
  have bal := FrobeniusIndex.balance G n
  have bad : Nat.card G-{g:G | g^n=1}.ncard=Nat.card B := by change _=Nat.card (FrobeniusIndex.Bad G n);omega
  have pred : r-1+1=r := Nat.sub_add_cancel rp
  have sub : Nat.card G-n=(r-1)*n := by
    have eq := congrArg (fun z : ℕ=>z*n) pred
    rw [add_mul,one_mul,←size] at eq
    omega
  rw [bad,sub,mul_comm]
  exact sum.trans cap

/-- Each conjugate of y inside its own cyclic subgroup supplies another
fixed point for every element centralizing a conjugate of y. -/
theorem fusion_bound {G : Type} [Group G] [Finite G] {n : ℕ} (dv : n∣Nat.card G) (y : G)
    (cover : ∀ g : G,g^n≠1 → ∃ u : G,Commute g (u*y*u⁻¹)) :
    Nat.card {z : zpowers y // IsConj y (z:G)} * (Nat.card G-{g:G | g^n=1}.ncard) ≤ Nat.card G-n := by
  classical
  letI : Finite (ConjAct G) := Finite.of_equiv G ConjAct.toConjAct.toEquiv
  let X := orbit (ConjAct G) y
  letI : Nonempty X := ⟨⟨y,mem_orbit_self _⟩⟩
  apply fixed_point_bound (G:=ConjAct G) (X:=X) dv
  intro a ba
  let g := ConjAct.ofConjAct a
  obtain ⟨u,hu⟩ := cover g ba
  let e := MulAut.conj u
  let S := {z : zpowers y // IsConj y (z:G)}
  let point (z : S) : X := ⟨e (z.val:G),ConjAct.mem_orbit_conjAct.mpr
    (z.2.trans (isConj_iff.mpr ⟨u,rfl⟩)).symm⟩
  have isfixed (z : S) : a • point z=point z := by
    apply Subtype.ext
    apply mul_inv_eq_iff_eq_mul.mpr
    obtain ⟨j,eq⟩ := Subgroup.mem_zpowers_iff.mp z.val.2
    change g*e (z.val:G)=e (z.val:G)*g
    rw [←eq,map_zpow]
    exact (hu.zpow_right j).eq
  let f (z : S) : {x : X // a • x=x} := ⟨point z,isfixed z⟩
  exact Nat.card_le_card_of_injective f (fun z w h=>Subtype.ext (Subtype.ext
    (e.injective (congrArg (fun v : {x : X // a • x=x}=>v.val.val) h))))

/-- If all elements of order p form one conjugacy class, the proportion
of nonroots is at most (1 - n/|G|)/(p-1) for every p-power index. -/
theorem prime_class_bound {G : Type} [Group G] [Finite G] {p k n : ℕ} [hp : Fact p.Prime]
    (size : Nat.card G=p^k*n) (all : ∀ x y : G,orderOf x=p → orderOf y=p → IsConj x y)
    (y : G) (oy : orderOf y=p) :
    (p-1)*(Nat.card G-{g:G | g^n=1}.ncard)≤Nat.card G-n := by
  classical
  have cl : FrobeniusLines.oneClass G p := by
    intro v w ov ow
    obtain ⟨u,eq⟩ := isConj_iff.mp (all v w ov ow)
    exact ⟨u,eq ▸ Subgroup.mem_zpowers w⟩
  have estimate := fusion_bound (size ▸ dvd_mul_left n (p^k)) y (FrobeniusLines.conjugate_cover size cl y oy)
  let H := zpowers y
  have card : Nat.card H=p := (Nat.card_zpowers y).trans oy
  have iffne (z : H) : IsConj y (z:G) ↔ z≠1 := by
    constructor
    · rintro h rfl
      have e : orderOf y=orderOf (1:G) := congrArg orderOf (isConj_one_left.mp h)
      rw [oy,orderOf_one] at e;exact hp.out.ne_one e
    · intro nz
      apply all y z oy
      have kill : (z:G)^p=1 := orderOf_dvd_iff_pow_eq_one.mp (card ▸ H.orderOf_dvd_natCard z.2)
      exact orderOf_eq_prime kill (fun eq=>nz (Subtype.ext eq))
  have eq : Nat.card {z : H // IsConj y (z:G)}=p-1 := by
    letI := Fintype.ofFinite H
    simp_rw [iffne]
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,←Nat.card_eq_fintype_card,card]
    simp
  rwa [←eq]
end FrobeniusDensity

namespace FrobeniusExact
open Subgroup
variable {G : Type} [Group G] [Finite G]

private theorem same_line {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G) [IsCyclic P]
    {x z : G} (ox : orderOf x=p) (oz : orderOf z=p) (xz : Commute x z) : x∈zpowers z := by
  let A := zpowers x
  let B := zpowers z
  have pg (w : G) (ow : orderOf w=p) : IsPGroup p (zpowers w) :=
    IsPGroup.of_card (n:=1) (by rw [Nat.card_zpowers,ow,pow_one])
  have sub : A≤Subgroup.normalizer (B:Set G) := by
    apply le_trans _ (Subgroup.centralizer_le_normalizer (B:Set G))
    apply Subgroup.zpowers_le.mpr
    intro b hb
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    exact (xz.zpow_right j).symm.eq
  obtain ⟨Q,hQ⟩ := ((pg x ox).to_sup_of_normal_right' (pg z oz) sub).exists_le_sylow
  letI : IsCyclic Q := isCyclic_of_surjective (P.equiv Q).toMonoidHom (P.equiv Q).surjective
  let X : Q := ⟨x,hQ ((show A≤A⊔B from le_sup_left) (Subgroup.mem_zpowers x))⟩
  let Z : Q := ⟨z,hQ ((show B≤A⊔B from le_sup_right) (Subgroup.mem_zpowers z))⟩
  have line := FrobeniusFusion.cyclic_torsion hp.out ((Subgroup.orderOf_coe Z).symm.trans oz) (y:=X)
    (show X^p=1 from Subtype.ext (orderOf_dvd_iff_pow_eq_one.mp (ox ▸ dvd_refl p)))
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp line
  exact Subgroup.mem_zpowers_iff.mpr ⟨j,congrArg Subtype.val hj⟩

private theorem commuting_count {p n k : ℕ} [hp : Fact p.Prime] (P : Sylow p G) [IsCyclic P]
    (size : Nat.card G=p^k*n) {g : G} (bad : g^n≠1) :
    Nat.card {x : G // orderOf x=p ∧ Commute g x}=p-1 := by
  classical
  let z := g^(orderOf g/p)
  have oz : orderOf z=p := orderOf_pow_orderOf_div (orderOf_pos _).ne' (FrobeniusFusion.prime_part hp.out size g bad)
  let L := zpowers z
  have card : Nat.card L=p := (Nat.card_zpowers z).trans oz
  let e : {x:G // orderOf x=p ∧ Commute g x} ≃ {u:L // u≠1} := {
    toFun := fun ⟨x,ox,hx⟩ => ⟨⟨x,same_line P ox oz ((hx.symm).pow_right _)⟩,fun h=>
      hp.out.ne_one (ox.symm.trans (orderOf_eq_one_iff.mpr (congrArg Subtype.val h)))⟩
    invFun := fun u=>⟨u.val.val,by
      apply And.intro
      · apply orderOf_eq_prime _ (fun h=>u.2 (Subtype.ext h))
        exact orderOf_dvd_iff_pow_eq_one.mp (card ▸ L.orderOf_dvd_natCard u.val.2)
      · obtain ⟨j,eq⟩ := Subgroup.mem_zpowers_iff.mp u.val.2
        exact eq ▸ (((Commute.refl g).pow_right _).zpow_right j)⟩
    left_inv := by rintro ⟨v,h1,h2⟩;rfl
    right_inv := fun _=>rfl }
  letI := Fintype.ofFinite L
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,←Nat.card_eq_fintype_card,card]
  simp

/-- A central order-p element in a cyclic Sylow p-subgroup forces its
normalizer to centralize it. -/
theorem central_torsion {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G) [IsCyclic P]
    (y : P) (oy : orderOf y=p) (central : (y:G)∈Subgroup.center G) :
    Subgroup.normalizer (P:Set G)≤Subgroup.centralizer (P:Set G) := by
  apply FrobeniusFusion.normalizer_rigid P
  intro g _ x kill
  obtain ⟨i,eq⟩ := Subgroup.mem_zpowers_iff.mp (FrobeniusFusion.cyclic_torsion hp.out oy kill)
  have comm : Commute g (y:G) := Subgroup.mem_center_iff.mp central g
  exact (congrArg Subtype.val eq) ▸ comm.zpow_right i

private theorem local_count {p n k : ℕ} [hp : Fact p.Prime] (P : Sylow p G) [IsCyclic P]
    (size : Nat.card G=p^k*n) (x : G) (ox : orderOf x=p) :
    p^k*Nat.card (FrobeniusIndex.Bad (Subgroup.centralizer {x}) n) =
      (p^k-1)*Nat.card (Subgroup.centralizer {x}) := by
  let C := Subgroup.centralizer ({x}:Set G)
  have pg : IsPGroup p (zpowers x) := IsPGroup.of_card (n:=1) (by rw [Nat.card_zpowers,ox,pow_one])
  obtain ⟨Q,hQ⟩ := pg.exists_le_sylow
  letI : IsCyclic Q := isCyclic_of_surjective (P.equiv Q).toMonoidHom (P.equiv Q).surjective
  let y : Q := ⟨x,hQ (Subgroup.mem_zpowers x)⟩
  have le : (Q:Subgroup G)≤C := by
    intro a ha
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact congrArg Subtype.val (mul_comm' (⟨a,ha⟩:Q) y)
  let S := Q.subtype le
  let e := Subgroup.subgroupOfEquivOfLe le
  letI : IsCyclic S := isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  let z : S := e.symm y
  have oz : orderOf z=p := (e.symm.orderOf_eq y).trans ((Subgroup.orderOf_coe y).symm.trans ox)
  have center : (z:C)∈Subgroup.center C := by
    apply Subgroup.mem_center_iff.mpr
    intro w
    apply Subtype.ext
    exact Subgroup.mem_centralizer_singleton_iff.mp w.2
  have norm := central_torsion S z oz center
  have idv : C.index∣Q.index := Subgroup.index_dvd_of_le le
  have co : (p^k).Coprime C.index := ((hp.out.coprime_iff_not_dvd.mpr (fun h=>Q.not_dvd_index (h.trans idv))).pow_left k)
  have d : C.index∣n := co.symm.dvd_of_dvd_mul_left (size ▸ C.index_dvd_card)
  obtain ⟨s,es⟩ := d
  have localSize : Nat.card C=p^k*s := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H:=C)))
    rw [Subgroup.index_mul_card,size,es];ring
  have exactCount : {w:C | w^s=1}.ncard=s := by
    rcases Nat.eq_zero_or_pos k with rfl|kp
    · simp only [pow_zero,one_mul] at localSize
      rw [show {w:C | w^s=1}=Set.univ from Set.eq_univ_of_forall fun w=>localSize ▸ pow_card_eq_one' (x:=w),
        Set.ncard_univ,localSize]
    · exact (FrobeniusFusion.count_iff_normalizer kp localSize S).mpr norm
  have same : {w:C | w^n=1}={w:C | w^s=1} := by
    ext w
    simp only [Set.mem_setOf_eq,←orderOf_dvd_iff_pow_eq_one]
    constructor
    · intro hk
      have a := Nat.dvd_gcd hk (orderOf_dvd_natCard w)
      rw [es,localSize,Nat.gcd_mul_right,co.symm.gcd_eq_one] at a
      simpa using a
    · exact fun h=>h.trans (es ▸ dvd_mul_left s C.index)
  have bal := FrobeniusIndex.balance C n
  rw [same,exactCount] at bal
  change p^k*Nat.card (FrobeniusIndex.Bad C n)=(p^k-1)*Nat.card C
  have pred : p^k-1+1=p^k := Nat.sub_add_cancel (Nat.pow_pos hp.out.pos)
  nlinarith only [congrArg (fun t : ℕ=>p^k*t) bal,congrArg (fun t : ℕ=>t*Nat.card C) pred,localSize]

private abbrev classes (G : Type) [Group G] (p : ℕ) : Set (ConjClasses G) :=
  {c | ∃ x : G,orderOf x=p ∧ ConjClasses.mk x=c}

private theorem order_conj {x y : G} (h : IsConj x y) : orderOf x=orderOf y := by
  obtain ⟨u,eq⟩ := isConj_iff.mp h
  exact ((MulAut.conj u).orderOf_eq x).symm.trans (congrArg orderOf eq)

private theorem centralizer_sum (p : ℕ) [Fintype G] :
    ∑ᶠ x : {x:G // orderOf x=p},Nat.card (Subgroup.centralizer ({x.val}:Set G)) =
      (classes G p).ncard*Nat.card G := by
  classical
  let T := {x:G // orderOf x=p}
  letI := Fintype.ofFinite (ConjClasses G)
  letI := Fintype.ofFinite T
  let C (x : G) := Subgroup.centralizer ({x}:Set G)
  let h (z : T) := ConjClasses.mk z.val
  change (∑ᶠ z : T,Nat.card (C z.val))=_
  rw [finsum_eq_sum_of_fintype,←Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=Finset.univ)
    (g:=h) (by simp) (fun z : T=>Nat.card (C z.val))]
  have fiber (c : ConjClasses G) : (∑ z ∈ Finset.univ.filter (fun z : T=>h z=c),Nat.card (C z.val)) =
      if c ∈ classes G p then Nat.card G else 0 := by
    by_cases yes : c∈classes G p
    · obtain ⟨a,oa,rfl⟩ := yes
      let S := Finset.univ.filter (fun z : T=>h z=ConjClasses.mk a)
      let e : {z : T // h z=ConjClasses.mk a} ≃ (ConjClasses.mk a).carrier := {
        toFun := fun z=>⟨z.val.val,ConjClasses.mem_carrier_iff_mk_eq.mpr z.2⟩
        invFun := fun z=>⟨⟨z.val,(order_conj (ConjClasses.mk_eq_mk_iff_isConj.mp
          (ConjClasses.mem_carrier_iff_mk_eq.mp z.2))).trans oa⟩,ConjClasses.mem_carrier_iff_mk_eq.mp z.2⟩
        left_inv := fun _=>rfl
        right_inv := fun _=>rfl }
      have sc : S.card=(C a).index := by
        rw [←FrobeniusCount.class_index a,←Nat.card_coe_set_eq]
        calc
          _ = Nat.card {z : T // h z=ConjClasses.mk a} := by rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
          _ = _ := Nat.card_congr e
      rw [if_pos (show ConjClasses.mk a∈classes G p from ⟨a,oa,rfl⟩)]
      calc
        _ = ∑ _z ∈ S,Nat.card (C a) := by
          apply Finset.sum_congr rfl
          intro z hz
          obtain ⟨u,eq⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (Finset.mem_filter.mp hz).2)
          have ec : (MulAut.conj u) z.val=a := eq
          rw [←ec]
          exact Nat.card_congr (FrobeniusCount.central_conj (MulAut.conj u) z.val).toEquiv
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,sc,Subgroup.index_mul_card]
    · rw [if_neg yes]
      apply Finset.sum_eq_zero
      intro z hz
      exact (yes ⟨z.val,z.2,(Finset.mem_filter.mp hz).2⟩).elim
  simp_rw [fiber]
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Set.ncard_eq_toFinset_card']
  congr 1
  apply congrArg Finset.card
  ext q;simp

/-- Exact root count at all p-power indices with cyclic Sylow p-subgroup.
The only additional datum is the number of conjugacy classes of order-p
elements; it is independent of the chosen exponent. -/
theorem exact_count {p k n : ℕ} [hp : Fact p.Prime] (P : Sylow p G) [IsCyclic P]
    (size : Nat.card G=p^k*n) :
    (p-1)*(Nat.card G-{g:G | g^n=1}.ncard) =
      (classes G p).ncard*(Nat.card G-n) := by
  classical
  letI := Fintype.ofFinite G
  let T := {x:G // orderOf x=p}
  let B := FrobeniusIndex.Bad G n
  letI := Fintype.ofFinite T
  letI := Fintype.ofFinite B
  let C (x : T) := Subgroup.centralizer ({x.val}:Set G)
  let L (g : B) := {x : G // orderOf x=p ∧ Commute g.val x}
  let J (z : T) := FrobeniusIndex.Bad (C z) n
  let e : (Σ g : B,L g) ≃ (Σ z : T,J z) := {
    toFun := fun ⟨g,x⟩=>⟨⟨x.val,x.2.1⟩,⟨⟨g.val,Subgroup.mem_centralizer_singleton_iff.mpr x.2.2.eq⟩,
      fun h=>g.2 (congrArg Subtype.val h)⟩⟩
    invFun := fun ⟨x,g⟩=>⟨⟨g.val.val,fun h=>g.2 (Subtype.ext h)⟩,⟨x.val,x.2,
      Subgroup.mem_centralizer_singleton_iff.mp g.val.2⟩⟩
    left_inv := by rintro ⟨⟨g,b⟩,⟨x,ox,c⟩⟩;rfl
    right_inv := fun _=>rfl }
  have global : (p-1)*Nat.card B=∑ z : T,Nat.card (J z) := by
    have h := Nat.card_congr e
    rw [Nat.card_sigma,Nat.card_sigma] at h
    have same (g : B) : Nat.card (L g)=p-1 := commuting_count P size g.2
    simpa only [same,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,←Nat.card_eq_fintype_card,
      mul_comm (Nat.card B) (p-1)] using h
  have sum := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun (z : T) _=>local_count P size z.val z.2)
  change (∑ z : T,p^k*Nat.card (J z))=∑ z : T,(p^k-1)*Nat.card (C z) at sum
  have mass : ∑ z : T,Nat.card (C z)=(classes G p).ncard*Nat.card G := by
    simpa only [finsum_eq_sum_of_fintype] using (centralizer_sum (G:=G) p)
  rw [←Finset.mul_sum,←Finset.mul_sum,←global,mass] at sum
  have bal := FrobeniusIndex.balance G n
  have bad : Nat.card G-{g:G | g^n=1}.ncard=Nat.card B := by dsimp [B];omega
  have pos : 0<p^k := Nat.pow_pos hp.out.pos
  have pr : p^k-1+1=p^k := Nat.sub_add_cancel pos
  have cut : Nat.card G-n=(p^k-1)*n := by
    have h := congrArg (fun v : ℕ=>v*n) pr
    rw [add_mul,one_mul,←size] at h
    omega
  rw [bad,cut]
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [sum,size]
  ring

/-- Integer form of the cyclic Sylow count: at index pᵏ, subtract n
times the number of prime-order classes times 1+p+⋯+p^(k-1). -/
theorem geometric_count {p k n : ℕ} [hp : Fact p.Prime] (P : Sylow p G) [IsCyclic P]
    (size : Nat.card G=p^k*n) :
    {g:G | g^n=1}.ncard+(classes G p).ncard*(∑ i ∈ Finset.range k,p^i)*n=Nat.card G := by
  have h := exact_count P size
  have pos : 0<p-1 := Nat.sub_pos_of_lt hp.out.one_lt
  have cut : Nat.card G-n=(p^k-1)*n := by rw [size,Nat.sub_mul,one_mul]
  rw [cut,←geom_sum_mul_of_one_le hp.out.one_le] at h
  have eq := Nat.eq_of_mul_eq_mul_left pos
    (h.trans (show (classes G p).ncard*((∑ i ∈ Finset.range k,p^i)*(p-1)*n)=
      (p-1)*((classes G p).ncard*(∑ i ∈ Finset.range k,p^i)*n) by ring))
  have bal := FrobeniusIndex.balance G n
  omega

/-- A single multiplication of the exponent by p adds exactly n roots
per conjugacy class of elements of order p. -/
theorem successive_counts {p k n : ℕ} [hp : Fact p.Prime] (P : Sylow p G) [IsCyclic P]
    (size : Nat.card G=p^(k+1)*n) :
    {g:G | g^(p*n)=1}.ncard={g:G | g^n=1}.ncard+(classes G p).ncard*n := by
  have high := geometric_count P size
  have low := geometric_count (k:=k) (n:=p*n) P (by rw [size,pow_succ];ring)
  rw [Finset.sum_range_succ'] at high
  simp_rw [pow_succ' p] at high
  rw [←Finset.mul_sum,pow_zero] at high
  nlinarith only [high,low]

/-- When the index is a prime p, every finite group has an explicit root
count. A noncyclic Sylow subgroup gives all |G| roots; otherwise subtract
n for each conjugacy class of order-p elements. -/
theorem prime_index_count {p n : ℕ} [hp : Fact p.Prime] (P : Sylow p G) (size : Nat.card G=p*n) :
    (IsCyclic P → {g:G | g^n=1}.ncard+(classes G p).ncard*n=Nat.card G) ∧
    (¬IsCyclic P → {g:G | g^n=1}=Set.univ) := by
  constructor
  · intro cy
    letI := cy
    simpa using geometric_count (k:=1) P (by simpa using size)
  · intro non
    apply Set.eq_univ_of_forall
    intro x
    by_contra bad
    obtain ⟨Q,cy,_⟩ := FrobeniusIndex.cyclic_sylow hp.out size x bad
    letI := cy
    exact non (isCyclic_of_surjective (Q.equiv P).toMonoidHom (Q.equiv P).surjective)

end FrobeniusExact

namespace FrobeniusSquare
open Subgroup
open scoped Classical
variable {G : Type} [Group G] [Finite G]

/-- A central kernel of order coprime to n preserves the exact n-root count. -/
theorem central_quotient (K : Subgroup G) [K.Normal] (central : K≤center G)
    {n : ℕ} (cop : (Nat.card K).Coprime n) :
    {x:G | x^n=1}.ncard={x:G ⧸ K | x^n=1}.ncard := by
  apply le_antisymm _ (FrobeniusHall.coprime_lifts K n cop)
  let f := QuotientGroup.mk' K
  let F : {x:G // x^n=1} → {x:G ⧸ K // x^n=1} :=
    fun x=>⟨f x.val,by rw [←map_pow,x.2,map_one]⟩
  apply Nat.card_le_card_of_injective F
  intro x y eq
  have image : f x.val=f y.val := congrArg Subtype.val eq
  let a := x.val⁻¹*y.val
  have mem : a∈K := (QuotientGroup.eq_one_iff a).mp (by
    change f (x.val⁻¹*y.val)=1
    rw [map_mul,map_inv,image,inv_mul_cancel])
  have com : Commute x.val a := (Subgroup.mem_center_iff.mp (central mem) x.val)
  have prod : x.val*a=y.val := by simp [a]
  have pow : a^n=1 := by
    have e := y.2
    rwa [←prod,com.mul_pow,x.2,one_mul] at e
  have oa := Nat.eq_one_of_dvd_coprimes cop (K.orderOf_dvd_natCard mem) (orderOf_dvd_of_pow_eq_one pow)
  rw [orderOf_eq_one_iff.mp oa,mul_one] at prod
  exact Subtype.ext prod

private abbrev C (x : G) := centralizer ({x}:Set G)
private def generator (x : G) : C x := ⟨x,mem_centralizer_singleton_iff.mpr rfl⟩
private abbrev K (x : G) := zpowers (generator x)
private theorem central_gen (x : G) : K x≤center (C x) := by
  apply zpowers_le_of_mem
  rw [mem_center_iff]
  intro y
  exact Subtype.ext (mem_centralizer_singleton_iff.mp y.2)
private instance (x : G) : (K x).Normal := by
  constructor
  intro a ha u
  rw [(mem_center_iff.mp (central_gen x ha) u),mul_assoc,mul_inv_cancel, mul_one]
  exact ha
private abbrev Q (x : G) := C x ⧸ K x

private theorem filtered_count [Fintype G] {a m : ℕ} (cop : a.Coprime m) :
    {x:G | x^(a*m)=1}.ncard=
      ∑ x:G, if x^a=1 then {y:C x | y^m=1}.ncard else 0 := by
  classical
  have h := FrobeniusCount.root_count (G:=G) a m cop
  rw [finsum_eq_sum_of_fintype] at h
  rw [←Finset.sum_filter]
  rw [h]
  exact (Finset.sum_subtype (Finset.univ.filter (fun x:G=>x^a=1)) (by simp) (fun x=>{y:C x | y^m=1}.ncard)).symm

private theorem layer [Fintype G] {p k m : ℕ} [hp : Fact p.Prime] (cop : p.Coprime m) :
    {x:G | x^(p^(k+1)*m)=1}.ncard={x:G | x^(p^k*m)=1}.ncard+
      ∑ x:G, if orderOf x=p^(k+1) then {y:Q x | y^m=1}.ncard else 0 := by
  classical
  rw [filtered_count (cop.pow_left _),filtered_count (cop.pow_left _),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases top : orderOf x=p^(k+1)
  · have low : x^(p^k)≠1 := by
      intro h
      have d := orderOf_dvd_of_pow_eq_one h
      rw [top] at d
      exact (pow_lt_pow_right₀ hp.out.one_lt (Nat.lt_succ_self k)).not_ge
        (Nat.le_of_dvd (Nat.pow_pos hp.out.pos) d)
    have high : x^(p^(k+1))=1 := top ▸ pow_orderOf_eq_one x
    have card : Nat.card (K x)=p^(k+1) := by
      rw [Nat.card_zpowers,←Subgroup.orderOf_coe];exact top
    simp only [if_pos high,if_neg low,if_pos top,zero_add]
    exact central_quotient (K x) (central_gen x) (card ▸ cop.pow_left _)
  · rw [if_neg top,add_zero]
    by_cases h : x^(p^(k+1))=1
    · obtain ⟨j,le,d⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one h)
      have lt : j≤k := by by_contra! no;exact top (by rw [d,show j=k+1 by omega])
      have sm : x^(p^k)=1 := orderOf_dvd_iff_pow_eq_one.mp (d ▸ pow_dvd_pow p lt)
      simp only [if_pos h,if_pos sm]
    · have sm : x^(p^k)≠1 := fun e=>h (by rw [pow_succ,pow_mul,e,one_pow])
      simp only [if_neg h,if_neg sm]
/-- When the group order divides p*m with p coprime to m, its m-root
count can be read from the order and the number of order-p classes. -/
private noncomputable def weight (H : Type) [Group H] (p : ℕ) : ℕ :=
  if p∣Nat.card H then Nat.card H - (FrobeniusExact.classes H p).ncard*(Nat.card H/p) else Nat.card H

private theorem local_weight (H : Type) [Group H] [Finite H] {m p : ℕ} [hp : Fact p.Prime]
    (dv : Nat.card H∣p*m) (cop : p.Coprime m) :
    {x:H | x^m=1}.ncard=weight H p := by
  classical
  unfold weight
  split_ifs with div
  · obtain ⟨t,size⟩ := div
    have dt : t∣m := (Nat.mul_dvd_mul_iff_left hp.out.pos).mp (size ▸ dv)
    have pos : t≠0 := by intro e;rw [e,mul_zero] at size;exact Nat.card_pos.ne' size
    have npt : ¬p∣t := fun h=>hp.out.coprime_iff_not_dvd.mp cop (h.trans dt)
    let P : Sylow p H := default
    have pcard : Nat.card P=p := by
      rw [P.card_eq_multiplicity,size,Nat.factorization_mul hp.out.ne_zero pos,
        Finsupp.add_apply,hp.out.factorization_self,Nat.factorization_eq_zero_of_not_dvd npt]
      simp
    letI : IsCyclic P := isCyclic_of_prime_card pcard
    have eq := (FrobeniusExact.prime_index_count P size).1 inferInstance
    have same : {x:H | x^m=1}={x:H | x^t=1} := by
      ext x
      change x^m=1 ↔ x^t=1
      rw [←orderOf_dvd_iff_pow_eq_one,←orderOf_dvd_iff_pow_eq_one]
      constructor
      · intro dm
        exact ((cop.symm.coprime_dvd_left dm).dvd_of_dvd_mul_left (size ▸ orderOf_dvd_natCard x))
      · exact fun h=>h.trans dt
    rw [same,show Nat.card H/p=t by rw [size,Nat.mul_div_cancel_left _ hp.out.pos]]
    omega
  · have dl : Nat.card H∣m := (hp.out.coprime_iff_not_dvd.mpr div).symm.dvd_of_dvd_mul_left dv
    have all : {x:H | x^m=1}=Set.univ := Set.eq_univ_of_forall fun x=>
      orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard x).trans dl)
    rw [all,Set.ncard_univ]

/-- Full formula for a p²-index exponent in any finite group. The local
weights involve only conjugacy-class counts in centralizer quotients of
elements of order p^(k+1), and are free of power-equation counts. -/
theorem square_index_count [Fintype G] {m p k : ℕ} [hp : Fact p.Prime]
    (size : Nat.card G=p^(k+2)*m) (cop : p.Coprime m) (P : Sylow p G) :
    {x:G | x^(p^k*m)=1}.ncard +
      (∑ x:G, if orderOf x=p^(k+1) then weight (Q x) p else 0) +
      (if IsCyclic P then (FrobeniusExact.classes G p).ncard*(p^(k+1)*m) else 0)=Nat.card G := by
  classical
  have w (x : G) (ord : orderOf x=p^(k+1)) : {y:Q x | y^m=1}.ncard=weight (Q x) p := by
    apply local_weight _ _ cop
    have card : Nat.card (K x)=p^(k+1) := by
      rw [Nat.card_zpowers,←Subgroup.orderOf_coe];exact ord
    have order := Subgroup.card_eq_card_quotient_mul_card_subgroup (K x)
    have dv := (C x).card_subgroup_dvd_card
    apply (Nat.mul_dvd_mul_iff_right (Nat.pow_pos hp.out.pos : 0<p^(k+1))).mp
    change Nat.card (Q x)*p^(k+1)∣p*m*p^(k+1)
    rw [←card,←order]
    convert dv using 1 <;> rw [size,card,pow_succ p (k+1)] <;> ring
  have lay := layer (G:=G) (k:=k) cop
  have sums : (∑ x:G, if orderOf x=p^(k+1) then {y:Q x | y^m=1}.ncard else 0)=
      ∑ x:G, if orderOf x=p^(k+1) then weight (Q x) p else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    split_ifs with h
    · exact w x h
    · rfl
  rw [sums] at lay
  rw [←lay]
  have top := FrobeniusExact.prime_index_count (n:=p^(k+1)*m) P (by rw [size,pow_succ p (k+1)];ring)
  split_ifs with cy
  · exact top.1 cy
  · rw [top.2 cy,Set.ncard_univ,add_zero]

/-- At square index and with a noncyclic Sylow subgroup, each conjugacy
class of order p^(k+1) accounts for at most p*m missing roots. -/
theorem class_bound [Fintype G] {m p k : ℕ} [hp : Fact p.Prime]
    (size : Nat.card G=p^(k+2)*m) (cop : p.Coprime m) (P : Sylow p G) (nc : ¬IsCyclic P) :
    Nat.card G ≤ {x:G | x^(p^k*m)=1}.ncard+
      (FrobeniusExact.classes G (p^(k+1))).ncard*(p*m) := by
  classical
  let d := p^(k+1)
  let W (x:G) := weight (Q x) p
  let S := Finset.univ.filter (fun x:G=>orderOf x=d)
  have bound (x:G) (h : x∈S) : W x*d≤Nat.card (C x) := by
    have dcard : Nat.card (K x)=d := by
      rw [Nat.card_zpowers,←Subgroup.orderOf_coe];exact (Finset.mem_filter.mp h).2
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (K x),dcard]
    apply Nat.mul_le_mul_right
    change weight (Q x) p ≤ Nat.card (Q x)
    dsimp only [weight]
    split_ifs <;> omega
  have mass : ∑ x∈S,Nat.card (C x)=(FrobeniusExact.classes G d).ncard*Nat.card G := by
    have v := FrobeniusExact.centralizer_sum (G:=G) d
    rw [finsum_eq_sum_of_fintype] at v
    exact (Finset.sum_subtype S (by simp [S]) (fun x:G=>Nat.card (C x))).trans v
  have total : (∑ x∈S,W x) ≤ (FrobeniusExact.classes G d).ncard*(p*m) := by
    apply (Nat.mul_le_mul_right_iff (Nat.pow_pos hp.out.pos : 0<p^(k+1))).mp
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ x∈S,Nat.card (C x) := Finset.sum_le_sum bound
      _ = _ := by rw [mass,size,pow_succ p (k+1)];dsimp only [d];ring
  have formula := square_index_count size cop P
  rw [if_neg nc,add_zero,←Finset.sum_filter] at formula
  change _+(∑ x∈S,W x)=_ at formula
  rw [←formula]
  exact Nat.add_le_add_left total _

/-- In the extremal case there must be enough distinct conjugacy classes
of elements generating cyclic subgroups of index p in Sylow subgroups. -/
theorem extremal_classes [Fintype G] {m p k : ℕ} [hp : Fact p.Prime]
    (size : Nat.card G=p^(k+2)*m) (cop : p.Coprime m) (P : Sylow p G) (nc : ¬IsCyclic P)
    (count : {x:G | x^(p^k*m)=1}.ncard=p^k*m) :
    p^k*(p^2-1)≤(FrobeniusExact.classes G (p^(k+1))).ncard*p := by
  have h := class_bound size cop P nc
  have mp : 0 < m := by by_contra! e;rw [show m=0 by omega,mul_zero] at size;exact Nat.card_pos.ne' size
  rw [count,size] at h
  have bound : p^k*p^2≤p^k+(FrobeniusExact.classes G (p^(k+1))).ncard*p := by
    apply (Nat.mul_le_mul_right_iff mp).mp
    simpa only [pow_add,Nat.add_mul,Nat.mul_assoc] using h
  have cut := Nat.sub_add_cancel (Nat.pow_pos hp.out.pos : 0<p^2)
  have decomp : p^k*(p^2-1)+p^k=p^k*p^2 := by
    simpa only [Nat.succ_eq_add_one,zero_add,Nat.mul_add,mul_one] using congrArg (fun x:ℕ=>p^k*x) cut
  omega

end FrobeniusSquare

namespace FrobeniusFour
open Subgroup
variable {G : Type} [Group G] [Finite G]

private theorem sylow_card (P : Sylow 2 G) {m : ℕ} (odd : Odd m) (size : Nat.card G=4*m) :
    Nat.card P=4 := by
  have mp : m≠0 := by intro e;rw [e,mul_zero] at size;exact Nat.card_pos.ne' size
  have nd := Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr odd)
  rw [P.card_eq_multiplicity,size,Nat.factorization_mul (by decide) mp,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd,add_zero]
  change 2^((2^2:ℕ).factorization 2)=4
  rw [Nat.factorization_pow_self Nat.prime_two]
  norm_num


private theorem conjugate_into {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G)
    {x : G} (ox : orderOf x=p) : ∃ y : P,y≠1 ∧ IsConj (y:G) x := by
  have pg : IsPGroup p (zpowers x) := IsPGroup.of_card (n:=1) (by rw [Nat.card_zpowers,ox,pow_one])
  obtain ⟨Q,hQ⟩ := pg.exists_le_sylow
  obtain ⟨u,rfl⟩ := MulAction.exists_smul_eq G P Q
  let e := P.equivSMul u
  let z : (u • P : Sylow p G) := ⟨x,hQ (mem_zpowers _)⟩
  let y := e.symm z
  have yes : e y=z := e.apply_symm_apply _
  have eq : u*(y:G)*u⁻¹=x := congrArg Subtype.val yes
  refine ⟨y,?_,isConj_iff.mpr ⟨u,eq⟩⟩
  intro hy
  change e y=z at yes
  rw [hy,map_one] at yes
  have one : (1:G)=x := congrArg Subtype.val yes
  rw [←one,orderOf_one] at ox
  exact hp.out.ne_one ox.symm

/-- An odd-period automorphism of a four-element group which moves x
cycles all three nonidentity elements. -/
private theorem orbit_four {A : Type} [Group A] [Finite A] (card : Nat.card A=4)
    (φ : MulAut A) {m : ℕ} (odd : Odd m) (period : φ^m=1) {x : A} (move : φ x≠x) :
    ∀ y : A,y≠1 → y=x ∨ y=φ x ∨ y=φ (φ x) := by
  classical
  letI := Fintype.ofFinite A
  have nx : x≠1 := by intro h;exact move (by simp [h])
  have ny : φ x≠1 := fun h=>nx (φ.map_eq_one_iff.mp h)
  have nz : φ (φ x)≠1 := fun h=>ny (φ.map_eq_one_iff.mp h)
  have sep : φ (φ x)≠φ x := fun h=>move (φ.injective h)
  have neq : φ (φ x)≠x := by
    intro twice
    have fix (j : ℕ) : (φ^(2*j)) x=x := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.mul_succ,pow_add,pow_two];change (φ^(2*j)) (φ (φ x))=x;rw [twice,ih]
    obtain ⟨j,ej⟩ := odd
    rw [ej,pow_succ'] at period
    have e := congrArg (fun f:MulAut A=>f x) period
    change φ ((φ^(2*j)) x)=x at e
    exact move (by simpa [fix j] using e)
  let S : Finset A := {1,x,φ x,φ (φ x)}
  have full : S=Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [←Nat.card_eq_fintype_card,card]
    simp [S,nx.symm,ny.symm,nz.symm,move.symm,neq.symm,sep.symm]
  intro y yn
  have mem : y∈S := full ▸ Finset.mem_univ y
  simpa [S,yn] using mem

/-- When a Sylow 2-subgroup has four elements, either its normalizer
centralizes it or all involutions of the group are conjugate. -/
private theorem fusion_alternative (P : Sylow 2 G) (card : Nat.card P=4) :
    normalizer (P:Set G)≤centralizer (P:Set G) ∨ (FrobeniusExact.classes G 2).ncard≤1 := by
  classical
  letI : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=2) (by simpa using card)
  by_cases fixed : normalizer (P:Set G)≤centralizer (P:Set G)
  · exact Or.inl fixed
  right
  obtain ⟨g,hg,nc⟩ := Set.not_subset.mp fixed
  let S : Subgroup G := P
  let f := S.normalizerMonoidHom
  let φ := f ⟨g,hg⟩
  let m := f.ker.index
  have sub : S≤centralizer (S:Set G) := le_centralizer_iff_isMulCommutative.mpr inferInstance
  have md : m∣P.index := by
    change S.normalizerMonoidHom.ker.index∣S.index
    rw [Subgroup.normalizerMonoidHom_ker]
    exact (Subgroup.relIndex_dvd_of_le_left _ sub).trans (Subgroup.relIndex_dvd_index_of_le S.le_normalizer)
  have odd : Odd m := Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr
    fun d=>P.not_dvd_index (d.trans md))
  have period : φ^m=1 := by change (f _) ^m=1;rw [←map_pow];exact f.ker.pow_index_mem _
  obtain ⟨x,move⟩ : ∃ x:P,φ x≠x := by
    by_contra! all
    apply nc
    have eq : φ=1 := MulEquiv.ext all
    have ker : (⟨g,hg⟩:normalizer (S:Set G))∈f.ker := eq
    rwa [show f.ker=S.normalizerMonoidHom.ker from rfl,normalizerMonoidHom_ker] at ker
  have step (y:P) : IsConj (y:G) ((φ y:P):G) := isConj_iff.mpr ⟨g,rfl⟩
  have same (y:P) (hy:y≠1) : IsConj (x:G) (y:G) := by
    rcases orbit_four card φ odd period move y hy with rfl|rfl|rfl
    · exact IsConj.refl _
    · exact step _
    · exact (step x).trans (step (φ x))
  apply Set.ncard_le_one_iff_subsingleton.mpr
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  obtain ⟨u,nu,hu⟩ := conjugate_into P ha
  obtain ⟨v,nv,hv⟩ := conjugate_into P hb
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr (((same u nu).trans hu).symm.trans ((same v nv).trans hv))

/-- Frobenius' subgroup conclusion for every odd exponent of index four. -/
theorem odd_index_four {m : ℕ} (odd : Odd m) (size : Nat.card G=4*m)
    (count : {x:G | x^m=1}.ncard=m) :
    ∃ H : Subgroup G,H.Normal ∧ ∀ x:G,x∈H ↔ x^m=1 := by
  classical
  letI := Fintype.ofFinite G
  let P : Sylow 2 G := default
  have card := sylow_card P odd size
  by_cases cy : IsCyclic P
  · letI := cy
    exact FrobeniusFusion.prime_power_index (p:=2) (k:=2) (by simpa using size) count P
  obtain norm|one := fusion_alternative P card
  · let H := (MonoidHom.transferSylow P norm).ker
    have cc := MonoidHom.ker_transferSylow_isComplement' P norm
    have hcard : Nat.card H=m := by
      have v := (P:Subgroup G).index_mul_card
      rw [card,size] at v
      change Nat.card H=m
      rw [show Nat.card H=P.index from cc.index_eq_card.symm]
      omega
    have sub : (H:Set G)⊆{x:G | x^m=1} := fun x hx=>orderOf_dvd_iff_pow_eq_one.mp
      (hcard ▸ H.orderOf_dvd_natCard hx)
    have eq := Set.eq_of_subset_of_ncard_le sub (by rw [count,←Nat.card_coe_set_eq];exact hcard.symm.le)
    exact ⟨H,inferInstance,Set.ext_iff.mp eq⟩
  · have v := FrobeniusSquare.extremal_classes (k:=0) (m:=m) (p:=2) (by simpa using size)
      (Nat.coprime_two_left.mpr odd) P cy (by simpa using count)
    norm_num at v
    omega
/-- Odd exponents always have an odd number of roots in a finite group. -/
theorem odd_root_count {m : ℕ} (odd : Odd m) : Odd {x:G | x^m=1}.ncard := by
  classical
  letI := Fintype.ofFinite G
  let T := {H:Subgroup G // IsCyclic H ∧ Nat.card H∣m}
  letI := Fintype.ofFinite T
  let bot : T := ⟨⊥,inferInstance,by simp⟩
  have single : (Finset.univ.filter fun H:T=>Odd (Nat.card H.val).totient)={bot} := by
    ext H
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Nat.odd_totient_iff]
    constructor
    · rintro (one|two)
      · apply Subtype.ext
        change H.val=⊥
        by_contra diff
        have := (Subgroup.one_lt_card_iff_ne_bot H.val).mpr diff
        omega
      · exact False.elim (Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr odd)
          (two ▸ H.2.2))
    · rintro rfl
      left;simp [bot]
  rw [SemiprimeRoots.totient_count,finsum_eq_sum_of_fintype]
  change Odd (∑ H:T,(Nat.card H.val).totient)
  rw [Finset.odd_sum_iff_odd_card_odd,single,Finset.card_singleton]
  decide

/-- If the order is four times an odd m, the m-roots either form a normal
subgroup of order m, or there are exactly 3m of them and they are not a subgroup. -/
theorem odd_index_four_dichotomy {m : ℕ} (odd : Odd m) (size : Nat.card G=4*m) :
    ({x:G | x^m=1}.ncard=m ∧ ∃ H : Subgroup G,H.Normal ∧ ∀ x:G,x∈H ↔ x^m=1) ∨
    ({x:G | x^m=1}.ncard=3*m ∧ ¬∃ H : Subgroup G,∀ x:G,x∈H ↔ x^m=1) := by
  classical
  have pos : 0 < m := by by_contra! e;rw [show m=0 by omega,mul_zero] at size;exact Nat.card_pos.ne' size
  have div : m∣Nat.card G := size ▸ dvd_mul_left m 4
  obtain ⟨j,eq⟩ := FrobeniusCount.frobenius G m div
  have smaller : j≤4 := by
    apply (Nat.mul_le_mul_left_iff pos).mp
    rw [←eq,mul_comm m 4,←size]
    exact Set.ncard_le_card _
  have parity := odd_root_count (G:=G) odd
  rw [eq,Nat.odd_mul] at parity
  have which : j=1 ∨ j=3 := by obtain ⟨s,hs⟩ := parity.2;omega
  rcases which with rfl|rfl
  · rw [mul_one] at eq
    exact Or.inl ⟨eq,odd_index_four odd size eq⟩
  · right
    rw [mul_comm] at eq
    refine ⟨eq,?_⟩
    rintro ⟨H,mem⟩
    have hc : Nat.card H=3*m := by
      have hs : (H:Set G)={x:G | x^m=1} := Set.ext mem
      change Nat.card (H:Set G)=3*m
      rw [Nat.card_coe_set_eq,hs,eq]
    have dvd : 3*m∣4*m := hc ▸ size ▸ H.card_subgroup_dvd_card
    have := (Nat.mul_dvd_mul_iff_right pos).mp dvd
    omega

end FrobeniusFour

namespace FrobeniusAbelianFour
open Subgroup FrobeniusSquare
open scoped Classical
variable {G : Type} [Group G] [Finite G]

private theorem card_sylow {m p t : ℕ} [hp : Fact p.Prime] (co : p.Coprime m)
    (sz : Nat.card G=p^t*m) (P : Sylow p G) : Nat.card P=p^t := by
  have nz : m≠0 := by intro e;rw [e,mul_zero] at sz;exact Nat.card_pos.ne' sz
  rw [P.card_eq_multiplicity,sz,Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero) nz,
    Finsupp.add_apply,Nat.factorization_pow_self hp.out,
    Nat.factorization_eq_zero_of_not_dvd (hp.out.coprime_iff_not_dvd.mp co),add_zero]

private theorem contained {p t : ℕ} [Fact p.Prime] {x : G} (ord : orderOf x=p^t) :
    ∃ P : Sylow p G,x∈P := by
  have pg : IsPGroup p (zpowers x) := IsPGroup.of_card (n:=t) (by rwa [Nat.card_zpowers])
  obtain ⟨P,le⟩ := pg.exists_le_sylow
  exact ⟨P,le (mem_zpowers x)⟩

private theorem odd_half {H : Type} [Group H] [Finite H] {t m : ℕ} (odd : Odd m)
    (size : Nat.card H=2*t) (dt : t∣m) : {x:H | x^m=1}.ncard=t := by
  have post : 0<t := by by_contra! h;rw [show t=0 by omega,mul_zero] at size;exact Nat.card_pos.ne' size
  have same : {x:H | x^m=1}={x:H | x^t=1} := by
    ext x
    change x^m=1 ↔ x^t=1
    rw [←orderOf_dvd_iff_pow_eq_one,←orderOf_dvd_iff_pow_eq_one]
    constructor
    · exact fun h=>((Nat.coprime_two_right.mpr odd).coprime_dvd_left h).dvd_of_dvd_mul_left
        (size ▸ orderOf_dvd_natCard x)
    · exact fun h=>h.trans dt
  have div : t∣Nat.card H := size ▸ dvd_mul_left t 2
  obtain ⟨j,eq⟩ := FrobeniusCount.frobenius H t div
  have small : j≤2 := by
    apply (Nat.mul_le_mul_left_iff post).mp
    rw [←eq,mul_comm t 2,←size];exact Set.ncard_le_card _
  have par := FrobeniusFour.odd_root_count (G:=H) odd
  rw [same,eq,Nat.odd_mul] at par
  obtain ⟨v,hv⟩ := par.2
  rw [same,eq,show j=1 by omega,mul_one]

private theorem local_mass {m k : ℕ} (odd : Odd m) (size : Nat.card G=2^(k+2)*m)
    (P : Sylow 2 G) [IsMulCommutative P] (x : G) (ox : orderOf x=2^(k+1)) :
    weight (Q x) 2 * 2^(k+2)=Nat.card (C x) := by
  obtain ⟨S,hx⟩ := contained ox
  letI : IsMulCommutative S := ⟨⟨fun a b=>by
    apply (S.equiv P).injective
    simpa only [map_mul] using mul_comm' ((S.equiv P) a) ((S.equiv P) b)⟩⟩
  have sC : (S:Subgroup G)≤C x := by
    intro z hz
    exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val (mul_comm' (⟨z,hz⟩:S) ⟨x,hx⟩))
  have sc := card_sylow (Nat.coprime_two_left.mpr odd) size S
  have sd : 2^(k+2) ∣ Nat.card (C x) := sc ▸ card_dvd_of_le sC
  obtain ⟨t,ct⟩ := sd
  have dt : t∣m := (Nat.mul_dvd_mul_iff_left (by positivity : 0<2^(k+2))).mp
    (ct ▸ size ▸ (C x).card_subgroup_dvd_card)
  have kc : Nat.card (K x)=2^(k+1) := by rw [Nat.card_zpowers,←Subgroup.orderOf_coe];exact ox
  have qc : Nat.card (Q x)=2*t := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0<2^(k+1))
    rw [←kc,←Subgroup.card_eq_card_quotient_mul_card_subgroup,ct,kc,pow_succ 2 (k+1)];ring
  have dv : Nat.card (Q x)∣2*m := qc ▸ Nat.mul_dvd_mul_left 2 dt
  rw [←local_weight _ dv (Nat.coprime_two_left.mpr odd),odd_half odd qc dt,ct,mul_comm]

/-- For an abelian noncyclic Sylow 2-subgroup at index four, each
conjugacy class of order 2^(k+1) contributes exactly m missing roots. -/
theorem exact_count [Fintype G] {m k : ℕ} (odd : Odd m) (size : Nat.card G=2^(k+2)*m)
    (P : Sylow 2 G) [IsMulCommutative P] (nc : ¬IsCyclic P) :
    {x:G | x^(2^k*m)=1}.ncard+(FrobeniusExact.classes G (2^(k+1))).ncard*m=Nat.card G := by
  classical
  let S := Finset.univ.filter (fun x:G=>orderOf x=2^(k+1))
  let W (x:G) := weight (Q x) 2
  have mass : ∑ x∈S,Nat.card (C x)=(FrobeniusExact.classes G (2^(k+1))).ncard*Nat.card G := by
    have v := FrobeniusExact.centralizer_sum (G:=G) (2^(k+1))
    rw [finsum_eq_sum_of_fintype] at v
    exact (Finset.sum_subtype S (by simp [S]) (fun x:G=>Nat.card (C x))).trans v
  have total : (∑ x∈S,W x)=(FrobeniusExact.classes G (2^(k+1))).ncard*m := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0<2^(k+2))
    rw [Finset.sum_mul]
    calc
      _ = ∑ x∈S,Nat.card (C x) := Finset.sum_congr rfl fun x hx=>local_mass odd size P x (Finset.mem_filter.mp hx).2
      _ = _ := by rw [mass,size];ring
  have h := square_index_count size (Nat.coprime_two_left.mpr odd) P
  rw [if_neg nc,add_zero,←Finset.sum_filter] at h
  change _+(∑ x∈S,W x)=_ at h
  rwa [total] at h

private theorem class_le_sylow {p t : ℕ} [Fact p.Prime] (P : Sylow p G) :
    (FrobeniusExact.classes G (p^t)).ncard≤{a:P | orderOf a=p^t}.ncard := by
  let F (y : {a:P // orderOf a=p^t}) : FrobeniusExact.classes G (p^t) :=
    ⟨ConjClasses.mk (y.val:G),y.val,((Subgroup.orderOf_coe y.val).trans y.2),rfl⟩
  apply Nat.card_le_card_of_surjective F
  rintro ⟨_,x,ord,rfl⟩
  obtain ⟨S,mem⟩ := contained ord
  obtain ⟨u,rfl⟩ := MulAction.exists_smul_eq G P S
  let e := P.equivSMul u
  let z : (u • P : Sylow p G) := ⟨x,mem⟩
  let y := e.symm z
  have ordy : orderOf y=p^t := by
    rw [show orderOf y=orderOf z from e.symm.orderOf_eq z,←Subgroup.orderOf_coe];exact ord
  refine ⟨⟨y,ordy⟩,Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨u,?_⟩))⟩
  exact congrArg Subtype.val (e.apply_symm_apply z)

private theorem kernel_lower {A : Type} [CommGroup A] [Finite A] {p k : ℕ} [hp : Fact p.Prime]
    (pg : IsPGroup p A) (nc : ¬IsCyclic A) (pos : 0<k) {x : A} (ord : orderOf x=p^(k+1)) :
    p^(k+1)≤Nat.card (powMonoidHom (α:=A) (p^k)).ker := by
  classical
  let K := (powMonoidHom (α:=A) (p^k)).ker
  obtain ⟨j,card⟩ := (pg.to_subgroup K).exists_card_eq
  suffices k<j by rw [show (powMonoidHom (α:=A) (p^k)).ker=K from rfl,card];exact Nat.pow_le_pow_right hp.out.pos this
  by_contra! lo
  have small : Nat.card K≤p^k := card.trans_le (Nat.pow_le_pow_right hp.out.pos lo)
  have div : p^k∣orderOf x := ord ▸ pow_dvd_pow p (Nat.le_succ k)
  let y := x^(orderOf x/(p^k))
  have oy : orderOf y=p^k := orderOf_pow_orderOf_div (orderOf_pos _).ne' div
  let z : K := ⟨y,orderOf_dvd_iff_pow_eq_one.mp oy.dvd⟩
  letI : IsCyclic K := isCyclic_of_card_le_orderOf z (by rw [←Subgroup.orderOf_coe];exact small.trans_eq oy.symm)
  let B := (powMonoidHom (α:=A) p).ker
  let f (a : B) : {b:K // b^p=1} :=
    ⟨⟨a.val,FrobeniusCount.kills (x:=a.val) a.2 (dvd_pow_self p pos.ne')⟩,Subtype.ext a.2⟩
  have b := Nat.card_le_card_of_injective f (fun _ _ h=>Subtype.ext (congrArg (fun b:{b:K // b^p=1}=>b.val.val) h))
  letI := Fintype.ofFinite K
  have tor : Nat.card {b:K // b^p=1}≤p := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact IsCyclic.card_pow_eq_one_le hp.out.pos
  exact nc (FrobeniusLines.cyclic_of_rank_one pg (b.trans tor))

private theorem few_maximal (P : Sylow 2 G) [IsMulCommutative P] {k : ℕ} (pos : 0<k)
    (sc : Nat.card P=2^(k+2)) (nc : ¬IsCyclic P) :
    {a:P | orderOf a=2^(k+1)}.ncard≤2^(k+1) := by
  classical
  letI : CommGroup P := { (inferInstance : Group P) with mul_comm := mul_comm' }
  let B := {a:P | orderOf a=2^(k+1)}
  by_cases e : B.Nonempty
  · obtain ⟨x,hx⟩ := e
    have low := kernel_lower P.2 nc pos (x:=x) hx
    let K := (powMonoidHom (α:=P) (2^k)).ker
    have dis : Disjoint B (K:Set P) := Set.disjoint_left.mpr (by
      intro a ha hit
      have div := orderOf_dvd_of_pow_eq_one (show a^(2^k)=1 from hit)
      rw [show orderOf a=2^(k+1) from ha] at div
      exact (pow_lt_pow_right₀ (by decide : 1<(2:ℕ)) (Nat.lt_succ_self k)).not_ge
        (Nat.le_of_dvd (by positivity) div))
    have bound := Set.ncard_le_card (B ∪ (K:Set P))
    rw [Set.ncard_union_eq dis] at bound
    change B.ncard+Nat.card K≤Nat.card P at bound
    rw [sc,pow_succ 2 (k+1)] at bound
    change 2^(k+1)≤Nat.card K at low
    change B.ncard≤2^(k+1)
    omega
  · rw [show {a:P | orderOf a=2^(k+1)}=∅ from Set.not_nonempty_iff_eq_empty.mp e,Set.ncard_empty];exact Nat.zero_le _

/-- At even exponent and index four, a noncyclic abelian Sylow 2-subgroup
forces at least twice the extremal number of roots. -/
theorem twice_lower [Fintype G] {k m : ℕ} (pos : 0<k) (odd : Odd m) (size : Nat.card G=2^(k+2)*m)
    (P : Sylow 2 G) [IsMulCommutative P] (nc : ¬IsCyclic P) :
    2*(2^k*m)≤{x:G | x^(2^k*m)=1}.ncard := by
  have bound := (class_le_sylow (t:=k+1) P).trans (few_maximal P pos (card_sylow (Nat.coprime_two_left.mpr odd) size P) nc)
  have scaled := Nat.mul_le_mul_right m bound
  have eq := exact_count odd size P nc
  rw [size,pow_succ 2 (k+1),pow_succ] at eq
  rw [pow_succ] at scaled
  nlinarith only [scaled,eq]

/-- Frobenius' subgroup conclusion at index four whenever the Sylow
2-subgroup is abelian, for both odd and even exponents. -/
theorem index_four {n : ℕ} (size : Nat.card G=4*n) (ct : {x:G | x^n=1}.ncard=n)
    (P : Sylow 2 G) [IsMulCommutative P] :
    ∃ H : Subgroup G,H.Normal ∧ ∀ x:G,x∈H ↔ x^n=1 := by
  classical
  letI := Fintype.ofFinite G
  by_cases cy : IsCyclic P
  · letI := cy
    exact FrobeniusFusion.prime_power_index (p:=2) (k:=2) (by simpa using size) ct P
  by_cases odd : Odd n
  · exact FrobeniusFour.odd_index_four odd size ct
  have nz : n≠0 := by intro h;rw [h,mul_zero] at size;exact Nat.card_pos.ne' size
  let k := n.factorization 2
  let m := ordCompl[2] n
  have eq : 2^k*m=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have om : Odd m := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two nz)
  have hk : 0<k := Nat.prime_two.factorization_pos_of_dvd nz (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp odd))
  have sz : Nat.card G=2^(k+2)*m := by rw [size,←eq,pow_add];ring
  have bad := twice_lower hk om sz P cy
  rw [eq,ct] at bad
  omega

end FrobeniusAbelianFour

namespace FrobeniusNonabelianSquare
open Subgroup FrobeniusSquare
open scoped Classical
variable {G : Type} [Group G] [Finite G]

private theorem local_regular {m p k : ℕ} [hp : Fact p.Prime] (co : p.Coprime m)
    (size : Nat.card G=p^(k+2)*m) (P : Sylow p G) (nc : ¬IsMulCommutative P)
    (x : G) (ox : orderOf x=p^(k+1)) : ¬p∣Nat.card (Q x) := by
  classical
  intro div
  obtain ⟨y,oy⟩ := exists_prime_orderOf_dvd_card' (G:=Q x) p div
  let T := zpowers y
  let f := QuotientGroup.mk' (K x)
  let H := T.comap f
  have ti : Nat.card T=p := (Nat.card_zpowers _).trans oy
  have hi : H.index=T.index := T.index_comap_of_surjective (QuotientGroup.mk'_surjective _)
  have kc : Nat.card (K x)=p^(k+1) := by rw [Nat.card_zpowers,←Subgroup.orderOf_coe];exact ox
  have hc : Nat.card H=p^(k+2) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H:=T)))
    rw [←hi,H.index_mul_card,Subgroup.card_eq_card_quotient_mul_card_subgroup (K x),kc,
      show Nat.card (C x ⧸ K x)=T.index*Nat.card T from T.index_mul_card.symm,ti,hi,pow_succ p (k+1)]
    ring
  let φ : H →* T := (f.comp H.subtype).codRestrict T fun h=>h.2
  have cent : φ.ker≤center H := by
    intro h hh
    have mem : h.val∈K x := (QuotientGroup.eq_one_iff h.val).mp (congrArg Subtype.val hh)
    apply mem_center_iff.mpr
    intro a
    exact Subtype.ext (mem_center_iff.mp (central_gen x mem) a.val)
  letI : IsMulCommutative H := φ.isMulCommutative_of_isCyclic_of_ker_le_center cent
  let D := H.map (C x).subtype
  let e := H.equivMapOfInjective (C x).subtype Subtype.coe_injective
  have dc : Nat.card D=p^(k+2) := (Nat.card_congr e.toEquiv).symm.trans hc
  have pg : IsPGroup p D := IsPGroup.of_card dc
  obtain ⟨S,le⟩ := pg.exists_le_sylow
  have same : D=(S:Subgroup G) := Subgroup.eq_of_le_of_card_ge le
    ((FrobeniusAbelianFour.card_sylow co size S).trans dc.symm).le
  let iso : H ≃* P := e.trans ((MulEquiv.subgroupCongr same).trans (S.equiv P))
  apply nc
  exact ⟨⟨fun a b=>iso.symm.injective (by simpa only [map_mul] using mul_comm' (iso.symm a) (iso.symm b))⟩⟩

/-- For nonabelian Sylow p-subgroups at index p², the exact count uses
only the number of conjugacy classes of order p^(k+1) elements in G. -/
theorem exact_count [Fintype G] {m p k : ℕ} [hp : Fact p.Prime] (co : p.Coprime m)
    (size : Nat.card G=p^(k+2)*m) (P : Sylow p G) (nc : ¬IsMulCommutative P) :
    {x:G | x^(p^k*m)=1}.ncard+(FrobeniusExact.classes G (p^(k+1))).ncard*(p*m)=Nat.card G := by
  classical
  let S := Finset.univ.filter (fun x:G=>orderOf x=p^(k+1))
  let W (x:G) := weight (Q x) p
  have loc (x:G) (hx:x∈S) : W x*p^(k+1)=Nat.card (C x) := by
    have ox := (Finset.mem_filter.mp hx).2
    have card : Nat.card (K x)=p^(k+1) := by rw [Nat.card_zpowers,←Subgroup.orderOf_coe];exact ox
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (K x),card]
    simp only [W,weight,if_neg (local_regular co size P nc x ox)]
  have mass : ∑ x∈S,Nat.card (C x)=(FrobeniusExact.classes G (p^(k+1))).ncard*Nat.card G := by
    have v := FrobeniusExact.centralizer_sum (G:=G) (p^(k+1))
    rw [finsum_eq_sum_of_fintype] at v
    exact (Finset.sum_subtype S (by simp [S]) (fun x:G=>Nat.card (C x))).trans v
  have total : (∑ x∈S,W x)=(FrobeniusExact.classes G (p^(k+1))).ncard*(p*m) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.out.pos : 0<p^(k+1))
    rw [Finset.sum_mul]
    calc
      _ = ∑ x∈S,Nat.card (C x) := Finset.sum_congr rfl loc
      _ = _ := by rw [mass,size,pow_succ p (k+1)];ring
  have h := square_index_count size co P
  rw [if_neg (fun cy:IsCyclic P=>nc cy.isMulCommutative),add_zero,←Finset.sum_filter] at h
  change _+(∑ x∈S,W x)=_ at h
  rwa [total] at h
private def classMap {p t : ℕ} (P : Sylow p G) (c : FrobeniusExact.classes P t) :
    FrobeniusExact.classes G t :=
  ⟨ConjClasses.map (P:Subgroup G).subtype c.val,by
    obtain ⟨y,oy,hy⟩ := c.2
    exact ⟨y,(Subgroup.orderOf_coe y).trans oy,hy ▸ rfl⟩⟩

private theorem onto {p j : ℕ} [Fact p.Prime] (P : Sylow p G) :
    Function.Surjective (classMap (t:=p^j) P) := by
  rintro ⟨_,x,ord,rfl⟩
  obtain ⟨S,mem⟩ := FrobeniusAbelianFour.contained ord
  obtain ⟨u,rfl⟩ := MulAction.exists_smul_eq G P S
  let e := P.equivSMul u
  let z : (u • P : Sylow p G) := ⟨x,mem⟩
  let y := e.symm z
  have oy : orderOf y=p^j := by rw [show orderOf y=orderOf z from e.symm.orderOf_eq z,←Subgroup.orderOf_coe];exact ord
  refine ⟨⟨ConjClasses.mk y,y,oy,rfl⟩,Subtype.ext ?_⟩
  apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  exact isConj_iff.mpr ⟨u,congrArg Subtype.val (e.apply_symm_apply z)⟩

private theorem internal_count {p k : ℕ} [hp : Fact p.Prime] (P : Sylow p G)
    (card : Nat.card P=p^(k+2)) (nc : ¬IsMulCommutative P) :
    {x:P | x^(p^k)=1}.ncard+(FrobeniusExact.classes P (p^(k+1))).ncard*p=Nat.card P := by
  classical
  letI := Fintype.ofFinite P
  let S : Sylow p P := default
  have sz : Nat.card P=p^(k+2)*1 := by simpa using card
  have sc := FrobeniusAbelianFour.card_sylow (Nat.coprime_one_right _) sz S
  have same : (S:Subgroup P)=⊤ := Subgroup.eq_top_of_card_eq _ (sc.trans card.symm)
  have iso := (MulEquiv.subgroupCongr same).trans Subgroup.topEquiv
  have non : ¬IsMulCommutative S := by
    intro comm
    letI := comm
    apply nc
    exact ⟨⟨fun a b=>iso.symm.injective (by simpa only [map_mul] using mul_comm' (iso.symm a) (iso.symm b))⟩⟩
  convert! exact_count (Nat.coprime_one_right _) sz S non using 1 <;> simp only [mul_one] <;> first | (with_unfolding_all rfl) | congr 2

/-- At a square-prime index, the global root count is at least the
Sylow root count multiplied by its prime-to-p index. -/
theorem compare_sylow [Fintype G] {m p k : ℕ} [hp : Fact p.Prime] (co : p.Coprime m)
    (size : Nat.card G=p^(k+2)*m) (P : Sylow p G) (nc : ¬IsMulCommutative P) :
    {y:P | y^(p^k)=1}.ncard*m≤{x:G | x^(p^k*m)=1}.ncard := by
  have card := FrobeniusAbelianFour.card_sylow co size P
  have pre := internal_count P card nc
  have global := exact_count co size P nc
  have a : (FrobeniusExact.classes G (p^(k+1))).ncard≤(FrobeniusExact.classes P (p^(k+1))).ncard :=
    Nat.card_le_card_of_surjective _ (onto P)
  rw [←card,←pre,add_mul,mul_assoc] at size
  rw [size] at global
  have h := Nat.mul_le_mul_right (p*m) a
  omega

/-- Global extremality forces local extremality and forbids fusion:
two Sylow conjugacy classes of order p^(k+1) never merge in G. -/
theorem extremal_sylow [Fintype G] {m p k : ℕ} [hp : Fact p.Prime] (co : p.Coprime m)
    (size : Nat.card G=p^(k+2)*m) (P : Sylow p G) (nc : ¬IsMulCommutative P)
    (ct : {x:G | x^(p^k*m)=1}.ncard=p^k*m) :
    {y:P | y^(p^k)=1}.ncard=p^k ∧
    ∀ a b:P, orderOf a=p^(k+1) → orderOf b=p^(k+1) → IsConj (a:G) (b:G) → IsConj a b := by
  classical
  have mp : 0 < m := by by_contra! h;rw [show m=0 by omega,mul_zero] at size;exact Nat.card_pos.ne' size
  have card := FrobeniusAbelianFour.card_sylow co size P
  have le := compare_sylow co size P nc
  rw [ct] at le
  have low := FrobeniusCount.lower_bound P (p^k) (card ▸ pow_dvd_pow p (by omega : k≤k+2))
  have eq := ((Nat.mul_le_mul_right_iff mp).mp le).antisymm low
  refine ⟨eq,?_⟩
  have pg := internal_count P card nc
  have big := exact_count co size P nc
  rw [ct,size,←card,←pg,eq,add_mul,mul_assoc] at big
  have same := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hp.out.pos mp) (Nat.add_left_cancel big)
  let F := classMap (t:=p^(k+1)) P
  have inj : Function.Injective F :=
    ((Nat.bijective_iff_surjective_and_card F).mpr ⟨onto P,same.symm⟩).1
  intro a b oa ob conj
  let u : FrobeniusExact.classes P (p^(k+1)) := ⟨ConjClasses.mk a,a,oa,rfl⟩
  let v : FrobeniusExact.classes P (p^(k+1)) := ⟨ConjClasses.mk b,b,ob,rfl⟩
  have e : F u=F v := Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.mpr conj)
  exact ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val (inj e))

/-- In a noncyclic group of order p^(k+2), extremal p^k-torsion is a
central cyclic subgroup: every element outside it has a p-th power
generating it. -/
theorem extremal_kernel {A : Type} [Group A] [Finite A] {p k : ℕ} [hp : Fact p.Prime]
    (card : Nat.card A=p^(k+2)) (nc : ¬IsCyclic A) (ct : {y:A | y^(p^k)=1}.ncard=p^k) :
    ∃ H : Subgroup A, IsCyclic H ∧ Nat.card H=p^k ∧ H≤center A ∧
      (∀ a:A, a∈H ↔ a^(p^k)=1) ∧ ∀ a:A, a∉H → H=zpowers (a^p) := by
  classical
  let R := {y:A | y^(p^k)=1}
  have ord (a:A) (h:a∉R) : orderOf a=p^(k+1) := by
    obtain ⟨j,le,eq⟩ := (Nat.dvd_prime_pow hp.out).mp (card ▸ orderOf_dvd_natCard a)
    by_cases lo : j≤k
    · exact (h (orderOf_dvd_iff_pow_eq_one.mp (eq ▸ pow_dvd_pow p lo))).elim
    by_cases top : j=k+2
    · exact (nc (isCyclic_of_card_le_orderOf a (by rw [card,eq,top]))).elim
    rwa [show j=k+1 by omega] at eq
  have same (a:A) (h:a∉R) : (zpowers (a^p):Set A)=R := by
    have d : p∣orderOf a := ord a h ▸ dvd_pow_self p (Nat.succ_ne_zero _)
    have op : orderOf (a^p)=p^k := by rw [orderOf_pow_of_dvd hp.out.ne_zero d,ord a h,pow_succ,Nat.mul_div_cancel _ hp.out.pos]
    have cc : Nat.card (zpowers (a^p))=p^k := (Nat.card_zpowers _).trans op
    apply Set.eq_of_subset_of_ncard_le (ht:=Set.toFinite R)
    · intro z hz
      exact orderOf_dvd_iff_pow_eq_one.mp (cc ▸ (zpowers (a^p)).orderOf_dvd_natCard hz)
    · change R.ncard≤(zpowers (a^p):Set A).ncard
      rw [←Nat.card_coe_set_eq (s:=(zpowers (a^p):Set A))]
      exact ct.trans cc.symm |>.le
  obtain ⟨a,ha⟩ : ∃ a:A,a∉R := by
    by_contra! all
    have e : R=Set.univ := Set.eq_univ_of_forall all
    change R.ncard=p^k at ct
    rw [e,Set.ncard_univ,card] at ct
    exact (pow_lt_pow_right₀ hp.out.one_lt (by omega : k<k+2)).ne ct.symm
  let H := zpowers (a^p)
  have eq : (H:Set A)=R := same a ha
  have cc : Nat.card H=p^k := by
    change Nat.card (H:Set A)=_;rw [Nat.card_coe_set_eq,eq];exact ct
  have gen (b:A) (nb:b∉H) : H=zpowers (b^p) :=
    SetLike.coe_injective (eq.trans (same b (eq ▸ nb)).symm)
  refine ⟨H,inferInstance,cc,?_,Set.ext_iff.mp eq,gen⟩
  intro z hz
  apply mem_center_iff.mpr
  intro b
  by_cases hb : b∈H
  · exact congrArg Subtype.val (mul_comm' (⟨b,hb⟩:H) ⟨z,hz⟩)
  · rw [gen b hb] at hz
    obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp hz
    exact (((Commute.refl b).pow_right p).zpow_right i).eq

private theorem collect {A : Type} [Group A] (a b h:A) (central : h∈center A)
    (swap : b*a=a*b*h) :
    (∀ j:ℕ,b^j*a=a*b^j*h^j) ∧ ∀ j:ℕ,(a*b)^j=a^j*b^j*h^(j.choose 2) := by
  have comm (x:A) (i:ℕ) : h^i*x=x*h^i := ((Commute.symm (mem_center_iff.mp central x : Commute x h)).pow_left i).eq
  have first (j:ℕ) : b^j*a=a*b^j*h^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ = b^j*(b*a) := by rw [pow_succ,mul_assoc]
        _ = (b^j*a)*b*h := by rw [swap];group
        _ = a*b^j*(h^j*b)*h := by rw [ih];group
        _ = _ := by rw [comm,pow_succ,pow_succ];group
  refine ⟨first,?_⟩
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = a^j*b^j*(h^(j.choose 2)*(a*b)) := by rw [pow_succ,ih];group
      _ = a^j*(b^j*a)*b*h^(j.choose 2) := by rw [comm];group
      _ = a^j*a*b^j*(h^j*b)*h^(j.choose 2) := by rw [first];group
      _ = _ := by rw [comm,pow_succ a,pow_succ b,Nat.choose_succ_succ',Nat.choose_one_right,pow_add];group

/-- For a nonabelian Sylow subgroup at index p², equality can occur only
when the Sylow subgroup has order eight and the local exponent is two. -/
theorem exceptional [Fintype G] {m p k : ℕ} [hp : Fact p.Prime] (co : p.Coprime m)
    (size : Nat.card G=p^(k+2)*m) (P : Sylow p G) (nc : ¬IsMulCommutative P)
    (ct : {x:G | x^(p^k*m)=1}.ncard=p^k*m) : p=2 ∧ k=1 := by
  classical
  let A := ↥(P:Subgroup G)
  have card : Nat.card A=p^(k+2) := FrobeniusAbelianFour.card_sylow co size P
  have hk : 0<k := by
    by_contra! h
    rw [show k=0 by omega,zero_add] at card
    exact nc (IsPGroup.isMulCommutative_of_card_eq_prime_sq card)
  have loc := (extremal_sylow co size P nc ct).1
  have ncy : ¬IsCyclic A := fun h=>nc h.isMulCommutative
  obtain ⟨H,cy,hc,cen,mem,gen⟩ := extremal_kernel card ncy loc
  letI := cy
  letI : H.Normal := by
    constructor
    intro a ha u
    rw [mem_center_iff.mp (cen ha) u,mul_assoc,mul_inv_cancel,mul_one];exact ha
  have part (a:A) : a^p∈H := by
    by_cases ha:a∈H
    · exact H.pow_mem ha _
    · rw [gen a ha];exact mem_zpowers _
  have qc : Nat.card (A ⧸ H)=p^2 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.out.pos : 0<p^k)
    rw [←hc,←Subgroup.card_eq_card_quotient_mul_card_subgroup,card,hc,pow_add,mul_comm]
  letI : IsMulCommutative (A ⧸ H) := IsPGroup.isMulCommutative_of_card_eq_prime_sq qc
  have primepower : p^k=2 := by
    by_contra ne
    have binom := hp.out.dvd_choose_pow (by decide : 2≠0) (Ne.symm ne)
    have additive (a b:A) : (a*b)^(p^k)=a^(p^k)*b^(p^k) := by
      let h := (a*b)⁻¹*(b*a)
      have hh : h∈H := (QuotientGroup.eq_one_iff h).mp (by
        let f := QuotientGroup.mk' H
        change f ((a*b)⁻¹*(b*a))=1
        rw [map_mul,map_inv,map_mul,map_mul,mul_comm' (f b) (f a),inv_mul_cancel])
      have swap : b*a=a*b*h := (mul_inv_cancel_left (a*b) (b*a)).symm
      obtain ⟨first,formula⟩ := collect a b h (cen hh) swap
      have killed : h^p=1 := by
        have eq := first p
        rw [←mem_center_iff.mp (cen (part b)) a] at eq
        exact mul_eq_left.mp eq.symm
      rw [formula,FrobeniusCount.kills killed binom,mul_one]
    let f : A →* A := { toFun:=fun x=>x^(p^k),map_one':=one_pow _,map_mul':=additive }
    have ker : f.ker=H := SetLike.ext fun x=>(mem x).symm
    let S := {y:H // y^p=1}
    have image (x:A) : f x∈H := by
      obtain ⟨j,ej⟩ := dvd_pow_self p hk.ne'
      change x^(p^k)∈H
      rw [ej,pow_mul];exact H.pow_mem (part x) _
    let i (x:f.range) : S := ⟨⟨x.val,by obtain ⟨a,ha⟩:=x.2;exact ha ▸ image a⟩,by
      apply Subtype.ext
      obtain ⟨a,ha⟩ := x.2
      change x.val^p=1
      rw [←ha];change (a^(p^k))^p=1
      rw [←pow_mul,mul_comm,pow_mul];exact (mem _).mp (part a)⟩
    have bound := Nat.card_le_card_of_injective i
      (fun _ _ h=>Subtype.ext (congrArg (fun x:S=>x.val.val) h))
    letI := Fintype.ofFinite H
    have tor : Nat.card S≤p := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype];exact IsCyclic.card_pow_eq_one_le hp.out.pos
    have total := Nat.mul_le_mul_left (p^k) (bound.trans tor)
    rw [←Subgroup.index_ker,←hc,←ker,f.ker.card_mul_index,card] at total
    rw [ker,hc,←pow_succ] at total
    exact (pow_lt_pow_right₀ hp.out.one_lt (by omega : k+1<k+2)).not_ge total
  have dvd : p∣2 := primepower ▸ dvd_pow_self p hk.ne'
  have p2 := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp dvd
  refine ⟨p2,?_⟩
  exact Nat.pow_right_injective hp.out.one_lt (by change p^k=p^1;rw [primepower,pow_one,p2])

/-- A homomorphism out of a subgroup which identifies ambient conjugates
restricts the transfer to the index-th power of that homomorphism. -/
private theorem transfer_restrict {B : Type} [CommGroup B] (S : Subgroup G) (f : S →* B)
    (fusion : ∀ a b:S,IsConj (a:G) (b:G) → f a=f b) (a:S) :
    MonoidHom.transfer f (a:G)=(f a)^S.index := by
  classical
  let O := MulAction.orbitRel.Quotient (zpowers (a:G)) (G ⧸ S)
  letI := Fintype.ofFinite O
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot,
    Subgroup.index_eq_sum_minimalPeriod S (a:G),←Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro q _
  let j := Function.minimalPeriod ((a:G) • ·) q.out
  rw [←map_pow]
  apply fusion
  exact (isConj_iff.mpr ⟨q.out.out⁻¹,by simp [j]⟩).symm

/-- Frobenius' subgroup conclusion at square-prime index whenever the
Sylow p-subgroup is nonabelian. The transfer onto the abelian quotient
of order p² has a kernel of exactly the desired order. -/
theorem subgroup [Fintype G] {m p k : ℕ} [hp : Fact p.Prime] (co : p.Coprime m)
    (size : Nat.card G=p^(k+2)*m) (P : Sylow p G) (nc : ¬IsMulCommutative P)
    (ct : {x:G | x^(p^k*m)=1}.ncard=p^k*m) :
    ∃ N:Subgroup G,N.Normal ∧ ∀ x:G,x∈N ↔ x^(p^k*m)=1 := by
  classical
  let A := ↥(P:Subgroup G)
  have card : Nat.card A=p^(k+2) := FrobeniusAbelianFour.card_sylow co size P
  obtain ⟨loc,high⟩ := extremal_sylow co size P nc ct
  have ncy : ¬IsCyclic A := fun h=>nc h.isMulCommutative
  obtain ⟨H,cy,hc,cen,mem,gen⟩ := extremal_kernel card ncy loc
  letI : H.Normal := by
    constructor
    intro a ha u
    rw [mem_center_iff.mp (cen ha) u,mul_assoc,mul_inv_cancel,mul_one];exact ha
  have qc : Nat.card (A ⧸ H)=p^2 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.out.pos : 0<p^k)
    rw [←hc,←Subgroup.card_eq_card_quotient_mul_card_subgroup,card,hc,pow_add,mul_comm]
  letI : CommGroup (A ⧸ H) := IsPGroup.commGroupOfCardEqPrimeSq (p:=p) qc
  let f := QuotientGroup.mk' H
  have fusion (a b:A) (h:IsConj (a:G) (b:G)) : f a=f b := by
    have ord : orderOf a=orderOf b := (Subgroup.orderOf_coe a).symm.trans
      ((FrobeniusExact.order_conj h).trans (Subgroup.orderOf_coe b))
    by_cases lo : a∈H
    · have ao := orderOf_dvd_of_pow_eq_one ((mem a).mp lo)
      have hb : b∈H := (mem b).mpr (orderOf_dvd_iff_pow_eq_one.mp (ord ▸ ao))
      exact ((QuotientGroup.eq_one_iff a).mpr lo).trans ((QuotientGroup.eq_one_iff b).mpr hb).symm
    · obtain ⟨j,le,d⟩ := (Nat.dvd_prime_pow hp.out).mp (card ▸ orderOf_dvd_natCard a)
      have large : k<j := by by_contra! h;exact lo ((mem a).mpr (orderOf_dvd_iff_pow_eq_one.mp (d ▸ pow_dvd_pow p h)))
      have nottop : j≠k+2 := fun t=>ncy (isCyclic_of_card_le_orderOf a (by rw [card,d,t]))
      have oa : orderOf a=p^(k+1) := d.trans (by rw [show j=k+1 by omega])
      exact isConj_iff_eq.mp (f.map_isConj (high a b oa (ord ▸ oa) h))
  let F := MonoidHom.transfer f
  have cp : p.Coprime P.index := hp.out.coprime_iff_not_dvd.mpr P.not_dvd_index
  have pg : IsPGroup p (A ⧸ H) := IsPGroup.of_card qc
  have ontoF : Function.Surjective F := by
    intro b
    obtain ⟨v,hv⟩ := (pg.powEquiv cp).surjective b
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective H v
    refine ⟨(a:G),?_⟩
    rw [show F (a:G)=(f a)^P.index from transfer_restrict (P:Subgroup G) f fusion a,ha]
    exact hv
  let N := F.ker
  have index : N.index=p^2 := N.index_eq_card.trans
    ((Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective F ontoF).toEquiv).trans qc)
  have order : Nat.card N=p^k*m := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.out.pos : 0<p^2)
    rw [←index,N.index_mul_card,size,index,pow_add];ring
  have subset : (N:Set G)⊆{x:G | x^(p^k*m)=1} := fun x hx=>orderOf_dvd_iff_pow_eq_one.mp
    (order ▸ N.orderOf_dvd_natCard hx)
  have eq := Set.eq_of_subset_of_ncard_le subset (by rw [ct,←Nat.card_coe_set_eq];exact order.symm.le)
  exact ⟨N,inferInstance,Set.ext_iff.mp eq⟩

/-- The index-four case of the Frobenius subgroup conjecture, for
every finite group and every exponent of index four. -/
theorem index_four {n : ℕ} (size : Nat.card G=4*n) (ct : {x:G | x^n=1}.ncard=n) :
    ∃ N:Subgroup G,N.Normal ∧ ∀ x:G,x∈N ↔ x^n=1 := by
  classical
  letI := Fintype.ofFinite G
  let P : Sylow 2 G := default
  by_cases comm : IsMulCommutative P
  · letI := comm
    exact FrobeniusAbelianFour.index_four size ct P
  have nz : n≠0 := by intro e;rw [e,mul_zero] at size;exact Nat.card_pos.ne' size
  let k := n.factorization 2
  let m := ordCompl[2] n
  have eq : 2^k*m=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have sz : Nat.card G=2^(k+2)*m := by rw [size,←eq,pow_add];ring
  have co : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two nz
  exact eq ▸ subgroup co sz P comm (eq.symm ▸ ct)

end FrobeniusNonabelianSquare

namespace FrobeniusLocalFusion
open Subgroup
open scoped Classical
variable {G : Type} [Group G] [Finite G]

private theorem representative {p j : ℕ} [Fact p.Prime] (P:Sylow p G) (x:G) (ox:orderOf x=p^j) :
    ∃ a:P,IsConj (a:G) x := by
  obtain ⟨S,hx⟩ := FrobeniusAbelianFour.contained ox
  obtain ⟨u,rfl⟩ := MulAction.exists_smul_eq G P S
  let e := P.equivSMul u
  let z : (u • P : Sylow p G) := ⟨x,hx⟩
  exact ⟨e.symm z,isConj_iff.mpr ⟨u,congrArg Subtype.val (e.apply_symm_apply z)⟩⟩

private def mapClass {t:ℕ} (L:Subgroup G) (c:FrobeniusExact.classes L t) :
    FrobeniusExact.classes G t :=
  ⟨ConjClasses.map L.subtype c.val,by
    obtain ⟨y,oy,hy⟩ := c.2
    exact ⟨y,(Subgroup.orderOf_coe y).trans oy,hy ▸ rfl⟩⟩

/-- An overgroup of the normalizer of an abelian Sylow subgroup has
exactly the same fusion of elements of p-power order. -/
theorem normalizer_classes {p j : ℕ} [Fact p.Prime] (P:Sylow p G) [IsMulCommutative P]
    (L:Subgroup G) (hOver : normalizer (P:Set G)≤L) :
    Function.Bijective (mapClass (t:=p^j) L) := by
  have PL : (P:Subgroup G)≤L := (P:Subgroup G).le_normalizer.trans hOver
  let S := P.subtype PL
  have localRep (x:L) (ox:orderOf x=p^j) : ∃ y:S,IsConj (y:L) x :=
    representative S x ox
  constructor
  · rintro ⟨_,a,oa,rfl⟩ ⟨_,b,ob,rfl⟩ h
    obtain ⟨u,hu⟩ := localRep a oa
    obtain ⟨v,hv⟩ := localRep b ob
    have hab : IsConj (a:G) (b:G) := ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val h)
    have uv := ((L.subtype.map_isConj hu).trans hab).trans (L.subtype.map_isConj hv).symm
    obtain ⟨g,hg⟩ := isConj_iff.mp uv
    change g*(u.val:G)*g⁻¹=(v.val:G) at hg
    have inside : g⁻¹⁻¹*(u.val:G)*g⁻¹∈P := by rw [inv_inv,hg];exact v.2
    obtain ⟨n,hn,eq⟩ := P.conj_eq_normalizer_conj_of_mem (u.val:G) g⁻¹ u.2 inside
    have eq' : n⁻¹*(u.val:G)*n=(v.val:G) := by simpa only [inv_inv,hg] using eq.symm
    have near : IsConj u.val v.val := isConj_iff.mpr ⟨(⟨n,hOver hn⟩:L)⁻¹,Subtype.ext (by simpa using eq')⟩
    exact Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.mpr ((hu.symm.trans near).trans hv))
  · rintro ⟨_,x,ox,rfl⟩
    obtain ⟨a,ha⟩ := representative P x ox
    let y:L := ⟨a,PL a.2⟩
    have oy : orderOf y=p^j := (Subgroup.orderOf_coe y).symm.trans ((FrobeniusExact.order_conj ha).trans ox)
    exact ⟨⟨ConjClasses.mk y,y,oy,rfl⟩,Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.mpr ha)⟩

private theorem prime_to_part (T:Type) [Group T] [Finite T] {p t m:ℕ} [hp:Fact p.Prime]
    (co:p.Coprime m) (size:Nat.card T=p*t) (dt:t∣m) :
    {x:T|x^m=1}.ncard+(FrobeniusExact.classes T p).ncard*t=Nat.card T := by
  have cot := co.coprime_dvd_right dt
  let S:Sylow p T := default
  have card : Nat.card S=p := by
    simpa using FrobeniusAbelianFour.card_sylow (t:=1) cot (by simpa using size) S
  letI : IsCyclic S := isCyclic_of_prime_card card
  have same : {x:T | x^m=1}={x:T | x^t=1} := by
    ext x
    change x^m=1 ↔ x^t=1
    rw [←orderOf_dvd_iff_pow_eq_one,←orderOf_dvd_iff_pow_eq_one]
    exact ⟨fun dm=>(co.symm.coprime_dvd_left dm).dvd_of_dvd_mul_left (size ▸ orderOf_dvd_natCard x),
      fun h=>h.trans dt⟩
  rw [same]
  exact (FrobeniusExact.prime_index_count S size).1 inferInstance

/-- At p-adic valuation one, the proportion of p-regular elements in
any overgroup of a Sylow normalizer equals the proportion in the group. -/
theorem density_one {p t m : ℕ} [hp:Fact p.Prime] (co:p.Coprime m) (size:Nat.card G=p*t)
    (dt:t∣m) (P:Sylow p G) (L:Subgroup G) (hOver:normalizer (P:Set G)≤L) :
    {x:G | x^m=1}.ncard*Nat.card L={y:L | y^m=1}.ncard*Nat.card G := by
  have pc : Nat.card P=p := by
    simpa using FrobeniusAbelianFour.card_sylow (t:=1)
      (co.coprime_dvd_right dt) (by simpa using size) P
  letI : IsCyclic P := isCyclic_of_prime_card pc
  have pl := (P:Subgroup G).le_normalizer.trans hOver
  obtain ⟨s,sl⟩ := pc ▸ Subgroup.card_dvd_of_le pl
  have ds : s∣t := (Nat.mul_dvd_mul_iff_left hp.out.pos).mp (sl ▸ size ▸ L.card_subgroup_dvd_card)
  have classes : (FrobeniusExact.classes L p).ncard=(FrobeniusExact.classes G p).ncard := by
    simpa only [pow_one,Nat.card_coe_set_eq] using Nat.card_congr (Equiv.ofBijective _ (normalizer_classes (j:=1) P L hOver))
  have glob := prime_to_part G co size dt
  have sub := prime_to_part L co sl (ds.trans dt)
  rw [classes,sl] at sub
  rw [size] at glob
  rw [sl,size]
  nlinarith only [congrArg (fun z:ℕ=>z*(p*s)) glob,congrArg (fun z:ℕ=>z*(p*t)) sub]

/-- The roots in a normal abelian subgroup give a lower bound in the
whole group after multiplying the exponent by the subgroup index. -/
theorem normal_abelian_bound (A:Subgroup G) [A.Normal] [IsMulCommutative A] (s:ℕ) :
    {x:A | x^s=1}.ncard*A.index≤{x:G | x^(s*A.index)=1}.ncard := by
  letI : CommGroup A := { (inferInstance : Group A) with mul_comm := mul_comm' }
  let T := (powMonoidHom (α:=A) s).ker
  let K := T.map A.subtype
  have memK (x:G) : x∈K ↔ x∈A ∧ x^s=1 := by
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.2,congrArg Subtype.val (show a^s=1 from ha)⟩
    · rintro ⟨ha,hx⟩
      exact ⟨⟨x,ha⟩,Subtype.ext hx,rfl⟩
  letI : K.Normal := ⟨fun x hx g=>(memK _).mpr
    ⟨Subgroup.Normal.conj_mem inferInstance x ((memK x).mp hx).1 g,
     by rw [conj_pow,((memK x).mp hx).2];simp⟩⟩
  have d : A.index∣Nat.card (G ⧸ K) := Subgroup.index_dvd_of_le (fun x hx=>(memK x).mp hx |>.1)
  have bound := FrobeniusHall.all_lifts K (s:=s)
    (fun x=>Subtype.ext ((memK x).mp x.2).2) A.index
  have ck : Nat.card K={x:A | x^s=1}.ncard := by
    rw [show Nat.card K=Nat.card T from Subgroup.card_map_of_injective A.subtype_injective]
    exact Nat.card_coe_set_eq _
  calc
    _ = Nat.card K*A.index := by rw [ck]
    _ ≤ Nat.card K*{x:G ⧸ K | x^A.index=1}.ncard :=
      Nat.mul_le_mul_left _ (FrobeniusCount.lower_bound _ _ d)
    _ ≤ _ := by simpa only [mul_comm A.index s] using bound

private theorem central_image_count (K D:Subgroup G) [K.Normal] (sub:K≤D) (cen:K≤center G)
    {m:ℕ} (co:(Nat.card K).Coprime m) :
    {x:D | x^m=1}.ncard={z:D.map (QuotientGroup.mk' K) | z^m=1}.ncard := by
  let q := QuotientGroup.mk' K
  let f : D →* D.map q := (q.comp D.subtype).codRestrict _ (fun x=>⟨x.val,x.2,rfl⟩)
  have onto : Function.Surjective f := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have ker : f.ker=K.subgroupOf D := by
    ext x
    change f x=1 ↔ x.val∈K
    rw [←QuotientGroup.eq_one_iff x.val]
    exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
  have central : f.ker≤center D := by
    rw [ker]
    intro a ha
    exact mem_center_iff.mpr (fun b=>Subtype.ext (mem_center_iff.mp (cen ha) b.val))
  have kc : Nat.card f.ker=Nat.card K := ker ▸ Nat.card_congr (subgroupOfEquivOfLe sub).toEquiv
  exact (FrobeniusSquare.central_quotient _ central (kc ▸ co)).trans
    (FrobeniusCount.count_iso (QuotientGroup.quotientKerEquivOfSurjective f onto) _)

/-- Lift the density identity for the quotient through a central kernel of order coprime to m. -/
private theorem lift_density (K:Subgroup G) [K.Normal] (cen:K≤center G) {p m:ℕ} [hp:Fact p.Prime]
    (cop:(Nat.card K).Coprime m) (S:Sylow p G) (inside:K≤(S:Subgroup G))
    (D:Subgroup G) (hOver:normalizer (S:Set G)≤D)
    (quot:∀ T:Sylow p (G ⧸ K), T=S.mapSurjective (QuotientGroup.mk'_surjective K) →
      ∀ L:Subgroup (G ⧸ K),normalizer (T:Set (G ⧸ K))≤L →
      {x:G ⧸ K | x^m=1}.ncard={x:L | x^m=1}.ncard*L.index) :
    {x:G | x^m=1}.ncard={x:D | x^m=1}.ncard*D.index := by
  let q := QuotientGroup.mk' K
  let T := S.mapSurjective (QuotientGroup.mk'_surjective K)
  have ks : q.ker≤(S:Subgroup G) := by rwa [QuotientGroup.ker_mk']
  have sd := (S:Subgroup G).le_normalizer.trans hOver
  have kd := inside.trans sd
  have ov : normalizer (T:Set (G ⧸ K))≤D.map q := by
    have pre : (T:Subgroup (G ⧸ K)).comap q=S := Subgroup.comap_map_eq_self ks
    have eq := Subgroup.comap_normalizer_eq_of_surjective (T:Subgroup (G ⧸ K)) (QuotientGroup.mk'_surjective K)
    rw [pre] at eq
    intro w hw
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective K w
    exact ⟨g,hOver (eq ▸ (show g∈(normalizer (T:Set (G ⧸ K))).comap q from hw)),rfl⟩
  have eq := quot T rfl (D.map q) ov
  rw [FrobeniusSquare.central_quotient K cen cop,central_image_count K D kd cen cop,eq,
    Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective K) (ks.trans sd)]

/-- Quotienting by a central p-subgroup leaves the p-regular root counts
unchanged. If the quotient has a Sylow subgroup of order p, its
normalizer already determines the proportion of those roots. -/
theorem central_density (K:Subgroup G) [K.Normal] (cen:K≤center G) {p t m:ℕ} [hp:Fact p.Prime]
    (co:p.Coprime m) (cop:(Nat.card K).Coprime m) (size:Nat.card (G ⧸ K)=p*t)
    (dt:t∣m) (S:Sylow p G) (inside:K≤(S:Subgroup G))
    (D:Subgroup G) (hOver:normalizer (S:Set G)≤D) :
    {x:G | x^m=1}.ncard={x:D | x^m=1}.ncard*D.index := by
  apply lift_density K cen cop S inside D hOver
  intro T _ L ov
  have h := density_one co size dt T L ov
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=L))
  rw [mul_assoc,Subgroup.index_mul_card,h]

open FrobeniusSquare

private def Density (p a m:ℕ) := ∀ (G:Type) [Group G] [Finite G], Nat.card G∣p^a*m →
  ∀ (P:Sylow p G) [IsMulCommutative P] (L:Subgroup G), normalizer (P:Set G)≤L →
  ∀ k:ℕ,k≤a → {x:G | x^(p^k*m)=1}.ncard={x:L | x^(p^k*m)=1}.ncard*L.index

private theorem local_mass {m p k a:ℕ} [hp:Fact p.Prime] (co:p.Coprime m)
    (ih:Density p a m) (size:Nat.card G∣p^(a+1)*m) (P:Sylow p G) [IsMulCommutative P]
    (L:Subgroup G) (hOver:normalizer (P:Set G)≤L)
    (z:L) (hz:(z:G)∈P) (ord:orderOf (z:G)=p^(k+1)) :
    {a:C (z:G) | a^m=1}.ncard*(C (z:G)).index=
    {a:C z | a^m=1}.ncard*(C z).index*L.index := by
  let x:G := z
  let D := L.subgroupOf (C x)
  have pc : (P:Subgroup G)≤C x := fun g hg=>mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (mul_comm' (⟨g,hg⟩:P) ⟨x,hz⟩))
  let S := P.subtype pc
  have ki : K x≤(S:Subgroup (C x)) := zpowers_le_of_mem hz
  have kc : Nat.card (K x)=p^(k+1) := by rw [Nat.card_zpowers,←Subgroup.orderOf_coe];exact ord
  have qc : Nat.card (Q x)∣p^a*m := by
    apply (Nat.mul_dvd_mul_iff_left hp.out.pos).mp
    have factor : p*Nat.card (Q x)∣Nat.card (C x) := by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (K x),kc,mul_comm p]
      exact Nat.mul_dvd_mul_left _ (dvd_pow_self p (by omega : k+1≠0))
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
      factor.trans ((C x).card_subgroup_dvd_card.trans size)
  have ov : normalizer (S:Set (C x))≤D := by
    change normalizer (P.subgroupOf (C x):Set (C x))≤D
    rw [←Subgroup.subgroupOf_normalizer_eq pc]
    exact fun a ha=>hOver ha
  have mass := lift_density (K x) (central_gen x) (kc ▸ co.pow_left _) S ki D ov (by
    rintro T rfl L hNormal
    letI : IsMulCommutative S := ⟨⟨fun u v=>Subtype.ext (Subtype.ext
      (congrArg (fun y:P=>(y:G)) (mul_comm' (⟨u.val.val,u.2⟩:P) ⟨v.val.val,v.2⟩)))⟩⟩
    let q := QuotientGroup.mk' (K x)
    let T := S.mapSurjective (QuotientGroup.mk'_surjective (K x))
    haveI : IsMulCommutative T := by
      change IsMulCommutative ((S:Subgroup (C x)).map q)
      infer_instance
    simpa only [pow_zero,one_mul] using ih _ qc T L hNormal 0 (Nat.zero_le _))
  let e : C z ≃* D := {
    toFun := fun a=>⟨⟨a.val.val,mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (mem_centralizer_singleton_iff.mp a.2))⟩,a.val.2⟩
    invFun := fun a=>⟨⟨a.val.val,a.2⟩,mem_centralizer_singleton_iff.mpr
      (Subtype.ext (mem_centralizer_singleton_iff.mp a.val.2))⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl
    map_mul' := fun _ _=>rfl }
  have images : D.map (C x).subtype=(C z).map L.subtype := by
    ext a
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨(e.symm ⟨u,hu⟩).val,(e.symm ⟨u,hu⟩).2,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨(e ⟨u,hu⟩).val,(e ⟨u,hu⟩).2,rfl⟩
  have idx := congrArg Subgroup.index images
  rw [Subgroup.index_map_subtype,Subgroup.index_map_subtype] at idx
  change {a:C x | a^m=1}.ncard*(C x).index=_
  rw [mass,←show {a:C z | a^m=1}.ncard={a:D | a^m=1}.ncard from FrobeniusCount.count_iso e m,
    mul_assoc,idx,mul_assoc]

private noncomputable def classMass {d:ℕ} (m:ℕ) (c:FrobeniusExact.classes G d) : ℕ :=
  let a := c.2.choose
  {g:C a | g^m=1}.ncard*(C a).index

private theorem classMass_eq {d:ℕ} (m:ℕ) (c:FrobeniusExact.classes G d) (a:G)
    (eq:ConjClasses.mk a=c.val) : classMass m c={g:C a | g^m=1}.ncard*(C a).index := by
  let b := c.2.choose
  have bb : ConjClasses.mk b=c.val := c.2.choose_spec.2
  have conj := ConjClasses.mk_eq_mk_iff_isConj.mp (bb.trans eq.symm)
  have ix : (C b).index=(C a).index := by rw [←FrobeniusCount.class_index,←FrobeniusCount.class_index,bb,eq]
  change {g:C b | g^m=1}.ncard*_=_
  rw [ix,show {g:C b | g^m=1}.ncard={g:C a | g^m=1}.ncard from
    (FrobeniusCount.conjugate_properties conj 1 m).2.2]

private theorem mass_sum [Fintype G] (m d:ℕ) :
    (∑ x:G, if orderOf x=d then {a:C x | a^m=1}.ncard else 0)=
    ∑ᶠ c:FrobeniusExact.classes G d,classMass m c := by
  classical
  let T := {x:G // orderOf x=d}
  let B := FrobeniusExact.classes G d
  letI := Fintype.ofFinite T
  letI := Fintype.ofFinite B
  let h (x:T) : B := ⟨ConjClasses.mk x.val,x.val,x.2,rfl⟩
  let f (x:G) := {a:C x | a^m=1}.ncard
  let S := Finset.univ.filter (fun x:G=>orderOf x=d)
  rw [←Finset.sum_filter]
  change ∑ x∈S,f x=∑ᶠ c:B,classMass m c
  rw [Finset.sum_subtype S (show ∀ x:G,x∈S ↔ orderOf x=d by simp [S]) f,finsum_eq_sum_of_fintype]
  rw [←Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=Finset.univ)
    (g:=h) (by simp) (fun x:T=>f x.val)]
  apply Finset.sum_congr rfl
  intro c _
  obtain ⟨a,oa,ha⟩ := c.2
  rw [classMass_eq m c a ha]
  let V := Finset.univ.filter (fun x:T=>h x=c)
  let e : {z:T // h z=c} ≃ (ConjClasses.mk a).carrier := {
    toFun := fun z=>⟨z.val.val,ConjClasses.mem_carrier_iff_mk_eq.mpr
      ((congrArg Subtype.val z.2).trans ha.symm)⟩
    invFun := fun z=>⟨⟨z.val,(FrobeniusExact.order_conj (ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp z.2))).trans oa⟩,
      Subtype.ext ((ConjClasses.mem_carrier_iff_mk_eq.mp z.2).trans ha)⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  have sc : V.card=(C a).index := by
    rw [←FrobeniusCount.class_index a,←Nat.card_coe_set_eq]
    calc
      _ = Nat.card {z:T // h z=c} := by rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      _ = _ := Nat.card_congr e
  calc
    _ = ∑ _z ∈ V,f a := by
      apply Finset.sum_congr rfl
      intro z hz
      have eq := congrArg Subtype.val ((Finset.mem_filter.mp hz).2 : h z=c)
      exact (FrobeniusCount.conjugate_properties (ConjClasses.mk_eq_mk_iff_isConj.mp (eq.trans ha.symm)) 1 m).2.2
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,sc,mul_comm]

private theorem class_layer [Fintype G] {m p k:ℕ} [hp:Fact p.Prime] (co:p.Coprime m) :
    {x:G | x^(p^(k+1)*m)=1}.ncard={x:G | x^(p^k*m)=1}.ncard+
      ∑ᶠ c:FrobeniusExact.classes G (p^(k+1)),classMass m c := by
  classical
  rw [FrobeniusSquare.layer co,←mass_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with ox
  · have card : Nat.card (K x)=p^(k+1) := by rw [Nat.card_zpowers,←Subgroup.orderOf_coe];exact ox
    exact (FrobeniusSquare.central_quotient (K x) (central_gen x) (card ▸ co.pow_left _)).symm
  · rfl

private theorem density_down {p m a k:ℕ} [hp:Fact p.Prime] (co:p.Coprime m)
    (ih:Density p a m) (size:Nat.card G∣p^(a+1)*m) (P:Sylow p G) [IsMulCommutative P]
    (L:Subgroup G) (hOver:normalizer (P:Set G)≤L)
    (next:{x:G | x^(p^(k+1)*m)=1}.ncard={x:L | x^(p^(k+1)*m)=1}.ncard*L.index) :
    {x:G | x^(p^k*m)=1}.ncard={x:L | x^(p^k*m)=1}.ncard*L.index := by
  classical
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite L
  let d := p^(k+1)
  let S := P.subtype ((P:Subgroup G).le_normalizer.trans hOver)
  let e := Equiv.ofBijective _ (normalizer_classes (j:=k+1) P L hOver)
  have terms (c:FrobeniusExact.classes L d) : classMass m (e c)=classMass m c*L.index := by
    obtain ⟨a,oa,ha⟩ := c.2
    obtain ⟨b,hb⟩ := representative S a oa
    let z:L := b.val
    have eq : ConjClasses.mk z=c.val := (ConjClasses.mk_eq_mk_iff_isConj.mpr hb).trans ha
    have eqg : ConjClasses.mk (z:G)=(e c).val := congrArg (ConjClasses.map L.subtype) eq
    rw [classMass_eq m _ (z:G) eqg,classMass_eq m _ z eq]
    exact local_mass co ih size P L hOver z b.2
      ((Subgroup.orderOf_coe z).trans ((FrobeniusExact.order_conj hb).trans oa))
  have sums : (∑ᶠ c:FrobeniusExact.classes G d,classMass m c)=
      (∑ᶠ c:FrobeniusExact.classes L d,classMass m c)*L.index := by
    letI := Fintype.ofFinite (FrobeniusExact.classes G d)
    letI := Fintype.ofFinite (FrobeniusExact.classes L d)
    rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,←Equiv.sum_comp e,Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _=>terms c
  rw [class_layer (G:=G) co,class_layer (G:=L) co,Nat.add_mul] at next
  change _+(∑ᶠ c:FrobeniusExact.classes G d,classMass m c)=_ at next
  rw [sums] at next
  exact Nat.add_right_cancel next

private theorem full_density {e:ℕ} (size:Nat.card G∣e) (L:Subgroup G) :
    {x:G | x^e=1}.ncard={x:L | x^e=1}.ncard*L.index := by
  have full (B:Type) [Group B] [Finite B] (dv:Nat.card B∣e) :
      {x:B | x^e=1}=Set.univ := Set.eq_univ_of_forall (fun x=>orderOf_dvd_iff_pow_eq_one.mp
        ((orderOf_dvd_natCard x).trans dv))
  rw [full G size,full L (L.card_subgroup_dvd_card.trans size),Set.ncard_univ,Set.ncard_univ,L.card_mul_index]

/-- Removing a nonidentity p-element from its centralizer by quotient reduces
the p-part of the ambient order. Once all nonidentity class contributions
are known, recover successively the lower root counts, starting with the
full group at exponent p^a m. -/
private theorem density_induction {p m:ℕ} [hp:Fact p.Prime] (co:p.Coprime m) (a:ℕ) : Density p a m := by
  induction a with
  | zero =>
    intro B _ _ size P _ L _ k hk
    obtain rfl : k=0 := by omega
    exact full_density size L
  | succ a ih =>
    intro B _ _ size P _ L hNormal k hk
    have down (r:ℕ) (hr:r≤a+1) : {x:B | x^(p^(a+1-r)*m)=1}.ncard=
        {x:L | x^(p^(a+1-r)*m)=1}.ncard*L.index := by
      induction r with
      | zero => exact full_density size L
      | succ r prev =>
        apply density_down co ih size P L hNormal
        rw [show a+1-(r+1)+1=a+1-r by omega]
        exact prev (by omega)
    simpa only [Nat.sub_sub_self hk] using down (a+1-k) (by omega)

/-- For an abelian Sylow p-subgroup, every subgroup containing its normalizer
has exactly the ambient proportion of roots at every p-power level, provided
the exponent contains the whole prime-to-p part of the group order. -/
theorem abelian_density {p m:ℕ} [hp:Fact p.Prime] (co:p.Coprime m)
    (a:ℕ) (G:Type) [Group G] [Finite G] (size:Nat.card G∣p^a*m)
    (P:Sylow p G) [IsMulCommutative P] (L:Subgroup G) (hOver:normalizer (P:Set G)≤L)
    (k:ℕ) (hk:k≤a) :
    {x:G | x^(p^k*m)=1}.ncard={x:L | x^(p^k*m)=1}.ncard*L.index :=
  density_induction co a G size P L hOver k hk

/-- For prime-square index with abelian noncyclic Sylow subgroup, every
overgroup of the Sylow normalizer has the same proportion of roots. -/
theorem square_density {m p k:ℕ} [hp:Fact p.Prime] (co:p.Coprime m)
    (size:Nat.card G=p^(k+2)*m) (P:Sylow p G) [IsMulCommutative P] (nc:¬IsCyclic P)
    (L:Subgroup G) (hOver:normalizer (P:Set G)≤L) :
    {x:G | x^(p^k*m)=1}.ncard={z:L | z^(p^k*m)=1}.ncard*L.index := by
  exact abelian_density co (k+2) G size.dvd P L hOver k (by omega)

private theorem subgroup_eq_roots (D:Subgroup G) {m:ℕ} (size:Nat.card D=m)
    (count:{x:G | x^m=1}.ncard=m) : (D:Set G)={x:G | x^m=1} := by
  have sub : (D:Set G)⊆{x:G | x^m=1} := fun x hx=>orderOf_dvd_iff_pow_eq_one.mp
    (size ▸ D.orderOf_dvd_natCard hx)
  exact Set.eq_of_subset_of_ncard_le sub (by rw [count,←Nat.card_coe_set_eq];exact size.symm.le)

private theorem hall_centralizer (A:Subgroup G) [A.Normal] [IsMulCommutative A]
    (co:(Nat.card A).Coprime A.index) (count:{x:G | x^A.index=1}.ncard=A.index) :
    centralizer (A:Set G)=⊤ := by
  obtain ⟨D,comp⟩ := Subgroup.exists_right_complement'_of_coprime (N:=A) co
  have eq := subgroup_eq_roots D comp.symm.index_eq_card.symm count
  letI : D.Normal := ⟨fun x hx g=>by
    change g*x*g⁻¹∈(D:Set G)
    rw [eq]
    have h : x^A.index=1 := (Set.ext_iff.mp eq x).mp hx
    change (g*x*g⁻¹)^A.index=1
    simp [conj_pow,h]⟩
  have dcent : D≤centralizer (A:Set G) :=
    commutator_eq_bot_iff_le_centralizer.mp (le_antisymm ((commutator_le_inf D A).trans comp.symm.disjoint.eq_bot.le) bot_le)
  apply top_unique
  rw [←comp.sup_eq_top]
  exact sup_le (le_centralizer_iff_isMulCommutative.mpr inferInstance) dcent

private theorem torsion_lower {p k j:ℕ} [hp:Fact p.Prime] (pos:0<k) (hj:0<j)
    (P:Sylow p G) [IsMulCommutative P] (nc:¬IsCyclic P) (sc:Nat.card P=p^(k+j)) :
    p^(k+1)≤{a:P | a^(p^k)=1}.ncard := by
  letI : CommGroup P := { (inferInstance : Group P) with mul_comm := mul_comm' }
  by_cases ex : ∃ x:P,orderOf x=p^(k+1)
  · obtain ⟨x,ox⟩ := ex
    have h := FrobeniusAbelianFour.kernel_lower P.2 nc pos ox
    exact h.trans_eq (Nat.card_coe_set_eq {a:P | a^(p^k)=1})
  · have full : {a:P | a^(p^k)=1}=Set.univ := Set.eq_univ_of_forall (by
      intro a
      obtain ⟨j,_,oj⟩ := (Nat.dvd_prime_pow hp.out).mp (sc ▸ orderOf_dvd_natCard a)
      by_cases small : j≤k
      · exact orderOf_dvd_iff_pow_eq_one.mp (oj ▸ pow_dvd_pow p small)
      have d : p^(k+1)∣orderOf a := oj ▸ pow_dvd_pow p (by omega)
      exact (ex ⟨_,orderOf_pow_orderOf_div (orderOf_pos a).ne' d⟩).elim)
    rw [full,Set.ncard_univ]
    exact (Nat.pow_le_pow_right hp.out.pos (show k+1≤k+j by omega)).trans_eq sc.symm

private theorem sylow_index {m p j:ℕ} [hp:Fact p.Prime] (co:p.Coprime m)
    (size:Nat.card G=p^j*m) (P:Sylow p G) : (P:Subgroup G).index=m := by
  have sc := FrobeniusAbelianFour.card_sylow co size P
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.out.pos : 0<p^j)
  rw [←sc,Subgroup.card_mul_index,size,sc]

/-- With abelian noncyclic Sylow subgroup and positive p-adic valuation
of the exponent, the root count at every positive p-power index is at least p times
the exponent. -/
theorem power_lower {m p k j:ℕ} [hp:Fact p.Prime] (pos:0<k) (hj:0<j) (co:p.Coprime m)
    (size:Nat.card G=p^(k+j)*m) (P:Sylow p G) [IsMulCommutative P] (nc:¬IsCyclic P) :
    p^(k+1)*m≤{g:G | g^(p^k*m)=1}.ncard := by
  let N := normalizer (P:Set G)
  let A := (P:Subgroup G).subgroupOf N
  let e : A ≃* P := Subgroup.subgroupOfEquivOfLe (P:Subgroup G).le_normalizer
  letI : IsMulCommutative A := ⟨⟨fun a b=>e.injective (by simp only [map_mul,mul_comm' (e a) (e b)])⟩⟩
  letI : A.Normal := Subgroup.normal_in_normalizer
  have mi : A.index*N.index=m :=
    (Subgroup.relIndex_mul_index (P:Subgroup G).le_normalizer).trans (sylow_index co size P)
  have div : A.index∣m := ⟨N.index,mi.symm⟩
  have inc : {g:N | g^(p^k*A.index)=1}⊆{g:N | g^(p^k*m)=1} :=
    fun _ h=>FrobeniusCount.kills h (Nat.mul_dvd_mul_left _ div)
  have low := torsion_lower pos hj P nc (FrobeniusAbelianFour.card_sylow co size P)
  have localCount : {a:A | a^(p^k)=1}.ncard={a:P | a^(p^k)=1}.ncard := FrobeniusCount.count_iso e _
  rw [abelian_density co (k+j) G size.dvd P N le_rfl k (by omega)]
  calc
    _ = (p^(k+1)*A.index)*N.index := by rw [mul_assoc,mi]
    _ ≤ _ := Nat.mul_le_mul_right _ ?_
  exact ((Nat.mul_le_mul_right A.index (low.trans_eq localCount.symm)).trans
    (normal_abelian_bound A _)).trans (Set.ncard_le_ncard inc)

/-- With abelian noncyclic Sylow subgroup and positive p-adic valuation
of the exponent, the root count at square index is at least p times
the exponent. -/
theorem square_lower {m p k:ℕ} [hp:Fact p.Prime] (pos:0<k) (co:p.Coprime m)
    (size:Nat.card G=p^(k+2)*m) (P:Sylow p G) [IsMulCommutative P] (nc:¬IsCyclic P) :
    p^(k+1)*m≤{g:G | g^(p^k*m)=1}.ncard := by
  exact power_lower pos (by decide : 0<2) co size P nc

private theorem coprime_power {m p j:ℕ} [hp:Fact p.Prime] (co:p.Coprime m)
    (size:Nat.card G=p^j*m) (P:Sylow p G) [IsMulCommutative P]
    (count:{g:G | g^m=1}.ncard=m) : ∃ H:Subgroup G,H.Normal ∧ ∀ g:G,g∈H ↔ g^m=1 := by
  let N := normalizer (P:Set G)
  let A := (P:Subgroup G).subgroupOf N
  let e : A ≃* P := Subgroup.subgroupOfEquivOfLe (P:Subgroup G).le_normalizer
  letI : IsMulCommutative A := ⟨⟨fun a b=>e.injective (by simp only [map_mul,mul_comm' (e a) (e b)])⟩⟩
  letI : A.Normal := Subgroup.normal_in_normalizer
  have pi := sylow_index co size P
  have mi : A.index*N.index=m := (Subgroup.relIndex_mul_index (P:Subgroup G).le_normalizer).trans pi
  have div : A.index∣m := ⟨N.index,mi.symm⟩
  have den := abelian_density co j G size.dvd P N le_rfl 0 (Nat.zero_le _)
  simp only [pow_zero,one_mul,count] at den
  have roots : {g:N | g^m=1}.ncard=A.index := Nat.eq_of_mul_eq_mul_right
    (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H:=N))) (den.symm.trans mi.symm)
  have ct : {g:N | g^A.index=1}.ncard=A.index := le_antisymm
    ((Set.ncard_le_ncard (show {g:N | g^A.index=1}⊆{g:N | g^m=1} from fun _ h=>FrobeniusCount.kills h div)).trans_eq roots)
    (FrobeniusCount.lower_bound N A.index A.index_dvd_card)
  have ca : Nat.card A=p^j := (Nat.card_congr e.toEquiv).trans (FrobeniusAbelianFour.card_sylow co size P)
  have central := hall_centralizer A (ca ▸ (co.coprime_dvd_right div).pow_left j) ct
  have norm : N≤centralizer (P:Set G) := by
    intro g hg y hy
    let n:N := ⟨g,hg⟩
    have hn : n∈centralizer (A:Set N) := central ▸ Subgroup.mem_top n
    exact congrArg Subtype.val (hn (e.symm ⟨y,hy⟩).val (e.symm ⟨y,hy⟩).2)
  let H := (MonoidHom.transferSylow P norm).ker
  have hc : Nat.card H=m := (MonoidHom.ker_transferSylow_isComplement' P norm).index_eq_card.symm.trans pi
  exact ⟨H,inferInstance,Set.ext_iff.mp (subgroup_eq_roots H hc count)⟩

/-- The extremal roots form a normal subgroup at every prime-power index
when the corresponding Sylow subgroup is abelian. -/
theorem abelian_index_roots {p n j:ℕ} [hp:Fact p.Prime] (size:Nat.card G=p^j*n)
    (count:{x:G | x^n=1}.ncard=n) (P:Sylow p G) [IsMulCommutative P] :
    ∃ H:Subgroup G,H.Normal ∧ ∀ x:G,x∈H ↔ x^n=1 := by
  classical
  letI := Fintype.ofFinite G
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · simp only [pow_zero,one_mul] at size
    exact ⟨⊤,inferInstance,fun x=>iff_of_true (Subgroup.mem_top x)
      (orderOf_dvd_iff_pow_eq_one.mp (size ▸ orderOf_dvd_natCard x))⟩
  by_cases cy:IsCyclic P
  · letI := cy
    exact FrobeniusFusion.prime_power_index size count P
  have pos : 0<n := Nat.pos_of_dvd_of_pos (size ▸ dvd_mul_left n (p^j)) (Nat.card_pos (α:=G))
  let k := n.factorization p
  let m := ordCompl[p] n
  have eq : p^k*m=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have sz : Nat.card G=p^(k+j)*m := by rw [size,←eq,pow_add];ring
  have co : p.Coprime m := Nat.coprime_ordCompl hp.out pos.ne'
  rcases Nat.eq_zero_or_pos k with zero|kp
  · have mn : m=n := by simpa [zero] using eq
    exact mn ▸ coprime_power co (mn.symm ▸ size) P (mn.symm ▸ count)
  · have low := power_lower kp hj co sz P cy
    rw [eq,count,←eq] at low
    have mp : 0 < m := Nat.pos_of_dvd_of_pos (eq ▸ dvd_mul_left m (p^k)) pos
    exact ((Nat.mul_le_mul_right_iff mp).mp low).not_gt
      (pow_lt_pow_right₀ hp.out.one_lt (Nat.lt_succ_self k)) |>.elim

/-- The extremal Frobenius theorem at every prime-square index:
if exactly n elements solve x^n=1 in a group of order p²n, those
elements constitute a normal subgroup. -/
theorem prime_square_index {p n:ℕ} [hp:Fact p.Prime] (size:Nat.card G=p^2*n)
    (count:{x:G | x^n=1}.ncard=n) : ∃ H:Subgroup G,H.Normal ∧ ∀ x:G,x∈H ↔ x^n=1 := by
  classical
  letI := Fintype.ofFinite G
  let P:Sylow p G := default
  by_cases comm : IsMulCommutative P
  · letI := comm
    exact abelian_index_roots size count P
  have pos : 0<n := Nat.pos_of_dvd_of_pos (size ▸ dvd_mul_left n (p^2)) (Nat.card_pos (α:=G))
  let k := n.factorization p
  let m := ordCompl[p] n
  have eq : p^k*m=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have sz : Nat.card G=p^(k+2)*m := by rw [size,←eq,pow_add];ring
  have co : p.Coprime m := Nat.coprime_ordCompl hp.out pos.ne'
  exact eq ▸ FrobeniusNonabelianSquare.subgroup co sz P comm (eq.symm ▸ count)
end FrobeniusLocalFusion

namespace FrobeniusSemiprime
open Subgroup Finset
open scoped Classical
variable {G:Type} [Group G] [Finite G]

/-- A noncentral normalizer moves a representative of every class of
order-p elements inside the cyclic Sylow subgroup. Thus each such class
uses at least two of its p−1 nonidentity elements of order p. -/
private theorem half_classes {p:ℕ} [hp:Fact p.Prime] (P:Sylow p G) [IsCyclic P]
    (moving:¬normalizer (P:Set G)≤centralizer (P:Set G)) :
    2*(FrobeniusExact.classes G p).ncard≤p-1 := by
  classical
  let B := FrobeniusExact.classes G p
  let T := {x:P // orderOf x=p}
  let f (x:T) : B := ⟨ConjClasses.mk (x.val:G),x.val,(Subgroup.orderOf_coe x.val).trans x.2,rfl⟩
  have surj : Function.Surjective f := by
    rintro ⟨_,x,ox,rfl⟩
    obtain ⟨a,ha⟩ := FrobeniusLocalFusion.representative (j:=1) P x (by simpa using ox)
    exact ⟨⟨a,(Subgroup.orderOf_coe a).symm.trans ((FrobeniusExact.order_conj ha).trans ox)⟩,
      Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.mpr ha)⟩
  have twin (x:T) : ∃ y:T,y≠x ∧ f y=f x := by
    by_contra! h
    apply moving
    apply FrobeniusFusion.normalizer_rigid P
    intro g hg z hz
    let φ := (P:Subgroup G).normalizerMonoidHom ⟨g,hg⟩
    let y:T := ⟨φ x.val,(φ.orderOf_eq _).trans x.2⟩
    have conj : IsConj (x.val:G) (y.val:G) := isConj_iff.mpr ⟨g,rfl⟩
    have eq : y=x := by
      by_contra ne
      exact (h y ne) (Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.mpr conj.symm))
    have comm : Commute g (x.val:G) := mul_inv_eq_iff_eq_mul.mp
      (show g*(x.val:G)*g⁻¹=(x.val:G) from congrArg (fun a:T=>(a.val:G)) eq)
    obtain ⟨i,ei⟩ := mem_zpowers_iff.mp (FrobeniusFusion.cyclic_torsion hp.out x.2 hz)
    exact (congrArg Subtype.val ei) ▸ comm.zpow_right i
  choose a ha using surj
  choose b hb hf using twin
  let pick (c:B) (v:Bool) := if v then a c else b (a c)
  have classOf (c:B) (v:Bool) : f (pick c v)=c := by cases v <;> simp [pick,hf,ha]
  have inj : Function.Injective (fun z:B×Bool=>pick z.1 z.2) := by
    rintro ⟨c,u⟩ ⟨d,v⟩ e
    have same := congrArg f e
    simp only [classOf] at same
    subst d
    cases u <;> cases v <;> simp_all [pick,hb] <;> exact hb _ e.symm
  let U := {x:P // x^p=1}
  let it (x:T) : U := ⟨x.val,orderOf_dvd_iff_pow_eq_one.mp x.2.dvd⟩
  let send : Option (B×Bool)→U
    | none => ⟨1,one_pow _⟩
    | some z => it (pick z.1 z.2)
  have nz (x:T) : x.val≠1 := fun eq=>hp.out.ne_one (x.2.symm.trans (orderOf_eq_one_iff.mpr eq))
  have embedding : Function.Injective send := by
    rintro (_|a) (_|b) e
    · rfl
    · exact (nz _ (congrArg Subtype.val e).symm).elim
    · exact (nz _ (congrArg Subtype.val e)).elim
    · exact congrArg some (inj (Subtype.ext (congrArg (fun z:U=>z.val) e)))
  letI := Fintype.ofFinite P
  have cap : Nat.card U≤p := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact IsCyclic.card_pow_eq_one_le hp.out.pos
  have count := (Nat.card_le_card_of_injective send embedding).trans cap
  letI := Fintype.ofFinite B
  have e : Nat.card (Option (B×Bool))=(FrobeniusExact.classes G p).ncard*2+1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,←Nat.card_eq_fintype_card]
    rfl
  rw [e] at count
  omega

/-- At a p-power index with cyclic Sylow subgroup, either the root set is
an extremal normal subgroup, or its size is at least halfway from the
extremal value to the full group order. -/
theorem power_gap {p k n:ℕ} [hp:Fact p.Prime] (pos:0<k) (size:Nat.card G=p^k*n)
    (P:Sylow p G) [IsCyclic P] :
    (∃ H:Subgroup G,H.Normal ∧ Nat.card H=n ∧ ∀ x:G,x∈H ↔ x^n=1) ∨
      Nat.card G+n≤2*{x:G | x^n=1}.ncard := by
  by_cases fixed : normalizer (P:Set G)≤centralizer (P:Set G)
  · left
    have ct := (FrobeniusFusion.count_iff_normalizer pos size P).mpr fixed
    obtain ⟨H,hH,mem⟩ := FrobeniusFusion.prime_power_index size ct P
    exact ⟨H,hH,FrobeniusRadical.card_of_roots ct mem,mem⟩
  right
  have cap := half_classes P fixed
  have eq := FrobeniusExact.exact_count P size
  have le₁ := Set.ncard_le_ncard (show {x:G | x^n=1}⊆Set.univ from Set.subset_univ _)
  rw [Set.ncard_univ] at le₁
  have le₂ : n≤Nat.card G := Nat.le_of_dvd Nat.card_pos (size ▸ dvd_mul_left n _)
  have a := Nat.mul_le_mul_right (Nat.card G-n) cap
  have disc : (p-1)*(2*(Nat.card G-{x:G | x^n=1}.ncard))≤(p-1)*(Nat.card G-n) := by
    calc
      _ = 2*((p-1)*(Nat.card G-{x:G | x^n=1}.ncard)) := by ring
      _ = _ := by rw [eq];ring
      _ ≤ _ := a
  have cut := (Nat.mul_le_mul_left_iff (by have := hp.out.two_le;omega : 0<p-1)).mp disc
  omega

private theorem gap {p k n:ℕ} [hp:Fact p.Prime] (pos:0<k) (size:Nat.card G=p^k*n)
    (P:Sylow p G) (level:k=1 ∨ IsCyclic P) :
    (∃ H:Subgroup G,H.Normal ∧ Nat.card H=n ∧ ∀ x:G,x∈H ↔ x^n=1) ∨
      Nat.card G+n≤2*{x:G | x^n=1}.ncard := by
  by_cases cy:IsCyclic P
  · letI := cy
    exact power_gap pos size P
  obtain rfl := level.resolve_right cy
  rw [pow_one] at size
  have full := (FrobeniusExact.prime_index_count P size).2 cy
  right
  rw [full,Set.ncard_univ]
  have h := Nat.le_of_dvd Nat.card_pos (size ▸ dvd_mul_left n p)
  omega

private theorem inside_cyclic {q:ℕ} [Fact q.Prime] (Q:Sylow q G) [IsCyclic Q]
    (H:Subgroup G) (S:Sylow q H) : IsCyclic S := by
  obtain ⟨T,le⟩ := (S.2.map H.subtype).exists_le_sylow
  letI : IsCyclic T := isCyclic_of_surjective (Q.equiv T).toMonoidHom (Q.equiv T).surjective
  let f:S→*T := (H.subtype.comp (S:Subgroup H).subtype).codRestrict (T:Subgroup G)
    (fun x=>le ⟨x.val,x.2,rfl⟩)
  exact isCyclic_of_injective f (fun x y eq=>Subtype.ext (Subtype.ext (congrArg (fun z:T=>(z:G)) eq)))

private theorem lift_roots {n:ℕ} (count:{x:G | x^n=1}.ncard=n) (H:Subgroup G)
    (incl:{x:G | x^n=1}⊆(H:Set G))
    (solve:{x:H | x^n=1}.ncard=n → ∃ K:Subgroup H,K.Normal ∧ ∀ x:H,x∈K ↔ x^n=1) :
    ∃ K:Subgroup G,K.Normal ∧ ∀ x:G,x∈K ↔ x^n=1 := by
  let T := {x:G | x^n=1}
  have eq : {x:H | x^n=1}=H.subtype ⁻¹' T := by ext x; exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
  have ct : {x:H | x^n=1}.ncard=n := by
    rw [eq,Set.ncard_preimage_of_injective_subset_range H.subtype_injective]
    · exact count
    · exact fun x hx=>⟨⟨x,incl hx⟩,rfl⟩
  obtain ⟨K,_,allK⟩ := solve ct
  let D := K.map H.subtype
  have allD (x:G) : x∈D ↔ x^n=1 := by
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact congrArg Subtype.val ((allK a).mp ha)
    · intro hx
      exact ⟨⟨x,incl hx⟩,(allK _).mpr (Subtype.ext hx),rfl⟩
  refine ⟨D,⟨fun x hx g=>(allD _).mpr ?_⟩,allD⟩
  simp [conj_pow,(allD x).mp hx]

private theorem finish {q j n:ℕ} [hq:Fact q.Prime] (Q:Sylow q G) (level:j=1 ∨ IsCyclic Q)
    (count:{x:G | x^n=1}.ncard=n) (H:Subgroup G) (card:Nat.card H=q^j*n)
    (mem:∀ x:G,x∈H ↔ x^(q^j*n)=1) :
    ∃ K:Subgroup G,K.Normal ∧ ∀ x:G,x∈K ↔ x^n=1 := by
  have incl : {x:G | x^n=1}⊆(H:Set G) :=
    fun x hx=>(mem x).mpr (FrobeniusCount.kills hx (dvd_mul_left n _))
  apply lift_roots count H incl
  intro ct
  rcases level with rfl|cy
  · exact FrobeniusIndex.prime_index hq.out (by simpa using card) ct
  · letI := cy
    let S:Sylow q H := default
    letI := inside_cyclic Q H S
    exact FrobeniusFusion.prime_power_index card ct S

/-- At an index with precisely two distinct prime factors, each prime
may occur to an arbitrary power if its Sylow subgroup is cyclic.
A prime occurring just once needs no Sylow hypothesis. -/
theorem two_prime_powers {p q i j n:ℕ} [hp:Fact p.Prime] [hq:Fact q.Prime] (ne:p≠q)
    (hi:0 < i) (hj:0<j) (size:Nat.card G=p^i*q^j*n) (count:{x:G | x^n=1}.ncard=n)
    (P:Sylow p G) (Q:Sylow q G) (pc:i=1 ∨ IsCyclic P) (qc:j=1 ∨ IsCyclic Q) :
    ∃ H:Subgroup G,H.Normal ∧ ∀ x:G,x∈H ↔ x^n=1 := by
  let A := {x:G | x^(q^j*n)=1}
  let B := {x:G | x^(p^i*n)=1}
  have sp : Nat.card G=p^i*(q^j*n) := by rw [size];ring
  have sq : Nat.card G=q^j*(p^i*n) := by rw [size];ring
  rcases gap hi sp P pc with ⟨H,_,card,mem⟩|pa
  · exact finish Q qc count H card mem
  rcases gap hj sq Q qc with ⟨H,_,card,mem⟩|qb
  · exact finish P pc count H card mem
  have cap : (A∪B).ncard≤Nat.card G := by
    simpa only [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ (A∪B))
  have cop := ((Nat.coprime_primes hp.out hq.out).mpr ne).pow i j
  have meet : A∩B={x:G | x^n=1} := by
    ext x
    change (x^(q^j*n)=1 ∧ x^(p^i*n)=1) ↔ x^n=1
    simp only [←orderOf_dvd_iff_pow_eq_one,← Nat.dvd_gcd_iff,Nat.gcd_mul_right,cop.symm.gcd_eq_one,one_mul,mul_one]
  have union := Set.ncard_union_add_ncard_inter A B
  rw [meet,count] at union
  change Nat.card G+q^j*n≤2*A.ncard at pa
  change Nat.card G+p^i*n≤2*B.ncard at qb
  have hn := Nat.pos_of_dvd_of_pos (size ▸ dvd_mul_left n _) (Nat.card_pos (α:=G))
  have big := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow hi.ne' hp.out.one_lt) hn
  have big' := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow hj.ne' hq.out.one_lt) hn
  omega

/-- The extremal Frobenius theorem holds unconditionally at every semiprime index. -/
theorem semiprime_index {p q n:ℕ} (hp:p.Prime) (hq:q.Prime) (size:Nat.card G=p*q*n)
    (ct:{x:G | x^n=1}.ncard=n) : ∃ H:Subgroup G,H.Normal ∧ ∀ x:G,x∈H ↔ x^n=1 := by
  by_cases eq:p=q
  · subst q
    letI : Fact p.Prime := ⟨hp⟩
    exact FrobeniusLocalFusion.prime_square_index (by simpa [pow_two] using size) ct
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  exact two_prime_powers (i:=1) (j:=1) eq (by decide) (by decide) (by simpa using size) ct default default (Or.inl rfl) (Or.inl rfl)
/-- If the smallest prime of the ambient order occurs just once in the
index, extremality isolates a normal subgroup of that prime index.
The original root problem can then be solved in this smaller group. -/
theorem least_prime_step {p m n:ℕ} (hp:p.Prime) (co:p.Coprime m)
    (size:Nat.card G=p*(m*n)) (least:(Nat.card G).minFac=p) (count:{x:G | x^n=1}.ncard=n) :
    ∃ H:Subgroup G,H.Normal ∧ Nat.card H=m*n ∧ ∀ x:G,x∈H ↔ x^(m*n)=1 := by
  classical
  have dv : p*n∣Nat.card G := by rw [size];exact ⟨m,by ring⟩
  have dn : n∣Nat.card G := (dvd_mul_left n p).trans dv
  have pos := Nat.pos_of_dvd_of_pos dn (Nat.card_pos (α:=G))
  have bad : ∃ x:G,x^(m*n)≠1 := by
    by_contra! all
    have eq : {x:G | x^(p*n)=1}={x:G | x^n=1} := by
      ext x
      constructor
      · intro h
        have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h) (orderOf_dvd_of_pow_eq_one (all x))
        rw [Nat.gcd_mul_right,co.gcd_eq_one,one_mul] at d
        exact orderOf_dvd_iff_pow_eq_one.mp d
      · intro h
        exact FrobeniusCount.kills h (dvd_mul_left n _)
    have lower := FrobeniusCount.lower_bound G (p*n) dv
    rw [eq,count] at lower
    exact (Nat.mul_lt_mul_of_pos_right hp.one_lt pos).not_ge (by simpa using lower)
  obtain ⟨x,hx⟩ := bad
  obtain ⟨P,cy,_⟩ := FrobeniusIndex.cyclic_sylow hp size x hx
  letI : Fact p.Prime := ⟨hp⟩
  letI := cy
  have sz : Nat.card G=p^1*(m*n) := by simpa using size
  have ct := (FrobeniusFusion.count_iff_normalizer (by decide : 0<1) sz P).mpr
    (cy.normalizer_le_centralizer least)
  obtain ⟨H,normal,mem⟩ := FrobeniusFusion.prime_power_index sz ct P
  exact ⟨H,normal,FrobeniusRadical.card_of_roots ct mem,mem⟩

/-- In particular an index twice an odd semiprime also satisfies the
extremal subgroup conclusion, without any Sylow hypothesis. -/
theorem twice_odd_semiprime {p q n:ℕ} (hp:p.Prime) (hq:q.Prime) (odd:Odd (p*q))
    (size:Nat.card G=2*(p*q*n)) (count:{x:G | x^n=1}.ncard=n) :
    ∃ K:Subgroup G,K.Normal ∧ ∀ x:G,x∈K ↔ x^n=1 := by
  have least : (Nat.card G).minFac=2 := (Nat.minFac_eq_two_iff _).mpr (size ▸ dvd_mul_right 2 _)
  obtain ⟨H,_,card,mem⟩ := least_prime_step Nat.prime_two (Nat.coprime_two_left.mpr odd) size least count
  apply lift_roots count H (fun x hx=>(mem x).mpr (FrobeniusCount.kills hx (dvd_mul_left n _)))
  exact semiprime_index hp hq card
end FrobeniusSemiprime

namespace FrobeniusAutomizer
open Subgroup Finset
open scoped Classical
variable {G:Type} [Group G] [Finite G]

private theorem centralizer_eq {p:ℕ} [hp:Fact p.Prime] (P:Sylow p G) [IsCyclic P]
    (x:P) (ox:orderOf x=p) :
    centralizer ({(⟨x,(P:Subgroup G).le_normalizer x.2⟩:normalizer (P:Set G))}:Set _) =
      (P:Subgroup G).normalizerMonoidHom.ker := by
  let S : Subgroup G := P
  let f := S.normalizerMonoidHom
  let m := f.ker.index
  have sub : S≤centralizer (S:Set G) := le_centralizer_iff_isMulCommutative.mpr inferInstance
  have md : m∣P.index := by
    change S.normalizerMonoidHom.ker.index∣S.index
    rw [normalizerMonoidHom_ker]
    exact (relIndex_dvd_of_le_left (normalizer (S:Set G)) sub).trans (relIndex_dvd_index_of_le S.le_normalizer)
  have cop := (hp.out.coprime_iff_not_dvd.mpr (fun d=>P.not_dvd_index (d.trans md))).symm
  ext a
  constructor
  · intro h
    have commute : Commute (a:G) (x:G) := congrArg Subtype.val (mem_centralizer_singleton_iff.mp h)
    have per : (f a)^m=1 := by rw [←map_pow]; exact f.ker.pow_index_mem a
    have tors (y:P) (kill:y^p=1) : f a y=y := by
      obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (FrobeniusFusion.cyclic_torsion hp.out ox kill)
      apply Subtype.ext
      have com : Commute (a:G) (y:G) := (congrArg Subtype.val hi) ▸ commute.zpow_right i
      exact mul_inv_eq_iff_eq_mul.mpr com.eq
    letI : CommGroup P := { (inferInstance : Group P) with mul_comm := mul_comm' }
    exact FrobeniusFusion.rigid P.2 cop (f a) per tors
  · intro h
    rw [normalizerMonoidHom_ker] at h
    apply mem_centralizer_singleton_iff.mpr
    exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp h x.val x.2).symm)

/-- All order-p classes meet a cyclic Sylow subgroup in the same
number of elements, the index of its centralizer in its normalizer. -/
theorem class_count {p:ℕ} [hp:Fact p.Prime] (P:Sylow p G) [IsCyclic P] (dv:p∣Nat.card G) :
    (P:Subgroup G).normalizerMonoidHom.ker.index*(FrobeniusExact.classes G p).ncard=p-1 := by
  classical
  let S:Subgroup G := P
  let N := normalizer (S:Set G)
  let A := S.subgroupOf N
  letI : A.Normal := normal_in_normalizer
  let Q := P.subtype S.le_normalizer
  let T := {y:N // orderOf y=p}
  have mem (y:T) : y.val∈A := by
    obtain ⟨a,ha⟩ := FrobeniusLocalFusion.representative (j:=1) Q y.val (by simpa using y.2)
    obtain ⟨g,hg⟩ := isConj_iff.mp ha
    rw [←hg]
    exact (inferInstance : A.Normal).conj_mem a.val a.2 g
  let e : T ≃ {x:P // orderOf x=p} := {
    toFun y := ⟨⟨y.val.val,mem y⟩,(orderOf_coe _).symm.trans ((orderOf_coe y.val).trans y.2)⟩
    invFun x := ⟨⟨x.val.val,S.le_normalizer x.val.2⟩,(orderOf_coe _).symm.trans ((orderOf_coe x.val).trans x.2)⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  letI := Fintype.ofFinite P
  have ct : Nat.card T=p-1 := by
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype,IsCyclic.card_orderOf_eq_totient,
      Nat.totient_prime hp.out]
    rw [←Nat.card_eq_fintype_card];exact P.dvd_card_of_dvd_card dv
  let K := S.normalizerMonoidHom.ker
  have cen (y:T) : centralizer ({y.val}:Set N)=K := centralizer_eq P (e y).val (e y).2
  letI := Fintype.ofFinite N
  letI := Fintype.ofFinite T
  have sum := FrobeniusExact.centralizer_sum (G:=N) p
  change (∑ᶠ y:T,Nat.card (centralizer ({y.val}:Set N)))=_ at sum
  rw [finsum_eq_sum_of_fintype] at sum
  simp_rw [cen] at sum
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,ct] at sum
  have bij := FrobeniusLocalFusion.normalizer_classes (j:=1) P N le_rfl
  have nc : (FrobeniusExact.classes N p).ncard=(FrobeniusExact.classes G p).ncard := by
    simpa only [pow_one,Nat.card_coe_set_eq] using Nat.card_congr (Equiv.ofBijective _ bij)
  rw [nc,←K.index_mul_card] at sum
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=K))
  change K.index*(FrobeniusExact.classes G p).ncard*Nat.card K=_
  simpa only [Nat.cast_id,mul_assoc,mul_left_comm,mul_comm] using sum.symm

/-- The fraction of elements missing from the roots at a p-power index
is exactly the fraction missing from a subgroup of that index divided
by the Sylow automizer order. -/
theorem root_count {p k n:ℕ} [hp:Fact p.Prime] (P:Sylow p G) [IsCyclic P]
    (pos:0<k) (size:Nat.card G=p^k*n) :
    (P:Subgroup G).normalizerMonoidHom.ker.index*(Nat.card G-{x:G|x^n=1}.ncard)=Nat.card G-n := by
  have dv : p∣Nat.card G := size ▸ (dvd_pow_self p pos.ne').trans (dvd_mul_right _ _)
  have eq := FrobeniusExact.exact_count P size
  have cl := class_count P dv
  apply Nat.eq_of_mul_eq_mul_left (by have := hp.out.two_le;omega : 0<p-1)
  calc
    _ = (P:Subgroup G).normalizerMonoidHom.ker.index*((p-1)*(Nat.card G-{x:G|x^n=1}.ncard)) := by ring
    _ = _ := by rw [eq,←mul_assoc,cl]

end FrobeniusAutomizer

namespace FrobeniusMixed
open Subgroup Finset
open scoped Classical
variable {G:Type} [Group G] [Finite G]

private theorem gap {p k t r w:ℕ} [hp:Fact p.Prime] (P:Sylow p G)
    (pos:0<k) (size:Nat.card G=p^k*t) (lev:k=1 ∨ IsCyclic P)
    (least:∀ q:ℕ,q.Prime → q∣Nat.card G → q∣p-1 → r≤w*q) :
    (∃ H:Subgroup G,H.Normal ∧ Nat.card H=t ∧ ∀ x:G,x∈H ↔ x^t=1) ∨
      r*(Nat.card G-{x:G|x^t=1}.ncard)≤w*(Nat.card G-t) := by
  by_cases cy:IsCyclic P
  · letI := cy
    by_cases ct:{x:G|x^t=1}.ncard=t
    · obtain ⟨H,h,all⟩ := FrobeniusFusion.prime_power_index size ct P
      exact Or.inl ⟨H,h,FrobeniusRadical.card_of_roots ct all,all⟩
    right
    have eq := FrobeniusAutomizer.root_count P pos size
    let K := (P:Subgroup G).normalizerMonoidHom.ker
    have dvd : K.index∣Nat.card G := K.index_dvd_card.trans (normalizer (P:Set G)).card_subgroup_dvd_card
    have pd : p∣Nat.card G := size ▸ (dvd_pow_self p pos.ne').trans (dvd_mul_right _ _)
    have divides : K.index∣p-1 := ⟨_,(FrobeniusAutomizer.class_count P pd).symm⟩
    have ge : r≤w*K.index := by
      apply le_trans (least K.index.minFac (Nat.minFac_prime ?_) ((Nat.minFac_dvd _).trans dvd)
        ((Nat.minFac_dvd _).trans divides)) (Nat.mul_le_mul_left w
        (Nat.le_of_dvd (Nat.pos_of_ne_zero K.index_ne_zero_of_finite) (Nat.minFac_dvd _)))
      intro one
      change K.index*_=_ at eq
      rw [one,one_mul] at eq
      have h₁ := Set.ncard_le_ncard (Set.subset_univ {x:G|x^t=1})
      rw [Set.ncard_univ] at h₁
      have h₂ := Nat.le_of_dvd (Nat.card_pos (α:=G)) (size ▸ dvd_mul_left t (p^k))
      omega
    calc
      _ ≤ w*K.index*(Nat.card G-{x:G|x^t=1}.ncard) := Nat.mul_le_mul_right _ ge
      _ = _ := by rw [mul_assoc];exact congrArg (w*·) eq
  · obtain rfl := lev.resolve_right cy
    rw [pow_one] at size
    right
    rw [(FrobeniusExact.prime_index_count P size).2 cy,Set.ncard_univ,Nat.sub_self,mul_zero]
    exact Nat.zero_le _

private theorem intersect {n d:ℕ} (S:Finset ℕ) (e:ℕ→ℕ)
    (pr:∀ p∈S,p.Prime) (nd:n≠0) (dd:d≠0)
    (all:d∣(∏ q∈S,q^(e q))*n)
    (each:∀p∈S,d∣(∏ q∈S.erase p,q^(e q))*n) : d∣n := by
  apply (Nat.factorization_le_iff_dvd dd nd).mp
  intro p
  by_cases pp:p.Prime
  · have cut (T:Finset ℕ) (sub:T⊆S) (out:p∉T) (div:d∣(∏ q∈T,q^(e q))*n) :
        d.factorization p≤n.factorization p := by
      let v := ∏ q∈T,q^(e q)
      have cop : p.Coprime v := Nat.coprime_prod_right_iff.mpr (fun q hq=>
        ((Nat.coprime_primes pp (pr q (sub hq))).mpr (fun eq=>out (eq ▸ hq))).pow_right _)
      have nz : v≠0 := Finset.prod_ne_zero_iff.mpr (fun q hq=>pow_ne_zero _ (pr q (sub hq)).ne_zero)
      have ineq := (Nat.factorization_le_iff_dvd dd (mul_ne_zero nz nd)).mpr div p
      simpa only [Nat.factorization_mul nz nd,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
        (pp.coprime_iff_not_dvd.mp cop),zero_add] using ineq
    by_cases ps:p∈S
    · exact cut (S.erase p) (Finset.erase_subset _ _) (Finset.notMem_erase _ _) (each p ps)
    · exact cut S (fun _ h=>h) ps all
  · simp [Nat.factorization_eq_zero_of_not_prime _ pp]

/-- A weighted union bound for mixed indices. A prime p may be assigned
weight w(p)/r if every prime divisor of gcd(|G|,p−1) is at least
r/w(p). The weights may depend on p and their sum may be at most one. -/
theorem weighted_support {G:Type} [Group G] [Finite G] (S:Finset ℕ) (e w:ℕ→ℕ) {r n:ℕ} (pr:∀p∈S,p.Prime)
    (pos:∀p∈S,0<e p) (lev:∀p∈S,e p=1 ∨ ∃P:Sylow p G,IsCyclic P)
    (rp:0<r) (bound:(∑p∈S,w p)≤r)
    (least:∀p∈S,∀q:ℕ,q.Prime → q∣Nat.card G → q∣p-1 → r≤w p*q)
    (size:Nat.card G=(∏q∈S,q^(e q))*n) (ct:{x:G|x^n=1}.ncard=n) :
    ∃H:Subgroup G,H.Normal ∧ ∀x:G,x∈H ↔ x^n=1 := by
  classical
  by_cases empty:S=∅
  · subst S
    simp only [Finset.prod_empty,one_mul] at size
    exact ⟨⊤,inferInstance,fun x=>⟨fun _=>size ▸ pow_card_eq_one' (x:=x),fun _=>Subgroup.mem_top _⟩⟩
  let t (p:ℕ) := (∏q∈S.erase p,q^(e q))*n
  have split (p:ℕ) (ps:p∈S) : Nat.card G=p^(e p)*t p := by
    rw [size,←Finset.mul_prod_erase S (fun q=>q^(e q)) ps];exact mul_assoc _ _ _
  have loc (p:ℕ) (ps:p∈S) : (∃H:Subgroup G,H.Normal ∧ Nat.card H=t p ∧ ∀x:G,x∈H ↔ x^(t p)=1) ∨
        r*(Nat.card G-{x:G|x^(t p)=1}.ncard)≤w p*(Nat.card G-t p) := by
    letI : Fact p.Prime := ⟨pr p ps⟩
    rcases lev p ps with one|⟨P,cy⟩
    · exact gap (default:Sylow p G) (pos p ps) (split p ps) (Or.inl one) (least p ps)
    · exact gap P (pos p ps) (split p ps) (Or.inr cy) (least p ps)
  have dn : n∣Nat.card G := size ▸ dvd_mul_left n _
  have hn := Nat.pos_of_dvd_of_pos dn (Nat.card_pos (α:=G))
  have next : ∃p∈S,∃H:Subgroup G,H.Normal ∧ Nat.card H=t p ∧ ∀x:G,x∈H ↔ x^(t p)=1 := by
    by_contra none
    let B (u:ℕ) := {x:G|x^u=1}ᶜ
    have cover : B n⊆⋃p∈S,B (t p) := by
      intro x hx
      by_contra fail
      apply hx
      apply orderOf_dvd_iff_pow_eq_one.mp
      apply intersect S e pr hn.ne' (orderOf_pos x).ne' (size ▸ orderOf_dvd_natCard x)
      intro p ps
      apply orderOf_dvd_of_pow_eq_one
      by_contra miss
      exact fail (Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨ps,miss⟩⟩)
    have sum := (Set.ncard_le_ncard cover).trans (S.set_ncard_biUnion_le (fun p=>B (t p)))
    have bcard (u:ℕ) : (B u).ncard=Nat.card G-{x:G|x^u=1}.ncard := Set.ncard_compl _
    have strict (p:ℕ) (ps:p∈S) (wp:0<w p) : r*(B (t p)).ncard<w p*(Nat.card G-n) := by
      have bad := (loc p ps).resolve_left (fun h=>none ⟨p,ps,h⟩)
      have dt : n∣t p := dvd_mul_left _ _
      have tp := Nat.pos_of_dvd_of_pos (split p ps ▸ dvd_mul_left (t p) _) (Nat.card_pos (α:=G))
      have nt := Nat.le_of_dvd tp dt
      have cap := Nat.le_of_dvd (Nat.card_pos (α:=G)) (split p ps ▸ dvd_mul_left (t p) _)
      by_cases equal:t p=n
      · exfalso
        apply none
        refine ⟨p,ps,?_⟩
        rw [equal]
        letI : Fact p.Prime := ⟨pr p ps⟩
        rcases lev p ps with one|⟨P,cy⟩
        · have sz := split p ps
          rw [one,pow_one,equal] at sz
          obtain ⟨H,hH,hm⟩ := FrobeniusIndex.prime_index (pr p ps) sz ct
          exact ⟨H,hH,FrobeniusRadical.card_of_roots ct hm,hm⟩
        · letI := cy
          obtain ⟨H,hH,hm⟩ := FrobeniusFusion.prime_power_index (equal ▸ split p ps) ct P
          exact ⟨H,hH,FrobeniusRadical.card_of_roots ct hm,hm⟩
      · rw [bcard]
        exact bad.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) wp)
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have ta := Nat.pos_of_dvd_of_pos (split a ha ▸ dvd_mul_left (t a) _) (Nat.card_pos (α:=G))
    have large := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow (pos a ha).ne' (pr a ha).one_lt) ta
    rw [one_mul,←split a ha] at large
    have nlt := (Nat.le_of_dvd ta (show n∣t a from dvd_mul_left n _)).trans_lt large
    have total : 0<∑p∈S,(B (t p)).ncard := by rw [bcard,ct] at sum;omega
    obtain ⟨p,ps,miss⟩ := Finset.sum_pos_iff_of_nonneg (fun _ _=>Nat.zero_le _)|>.mp total
    have weak (q:ℕ) (qs:q∈S) : r*(B (t q)).ncard≤w q*(Nat.card G-n) := by
      rw [bcard]
      apply ((loc q qs).resolve_left (fun h=>none ⟨q,qs,h⟩)).trans
      apply Nat.mul_le_mul_left
      exact Nat.sub_le_sub_left (Nat.le_of_dvd
        (Nat.pos_of_dvd_of_pos (split q qs ▸ dvd_mul_left (t q) _) (Nat.card_pos (α:=G))) (dvd_mul_left _ _)) _
    have wp : 0<w p := by
      by_contra! zero
      have h := weak p ps
      rw [Nat.eq_zero_of_le_zero zero,zero_mul] at h
      exact (Nat.mul_pos rp miss).not_ge h
    have lt := Finset.sum_lt_sum weak ⟨p,ps,strict p ps wp⟩
    rw [←Finset.mul_sum,←Finset.sum_mul] at lt
    rw [bcard,ct] at sum
    exact (lt_irrefl _ ((Nat.mul_le_mul_left r sum).trans_lt (lt.trans_le (Nat.mul_le_mul_right _ bound))))
  obtain ⟨p,ps,H,_,card,mem⟩ := next
  apply FrobeniusSemiprime.lift_roots ct H (fun x hx=>(mem x).mpr (FrobeniusCount.kills hx (dvd_mul_left _ _)))
  intro small
  apply weighted_support (G:=H) (S.erase p) e w (r:=r) (fun q h=>pr q (Finset.mem_of_mem_erase h))
    (fun q h=>pos q (Finset.mem_of_mem_erase h)) _ rp
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros;omega)).trans bound)
    (fun q h a prime dv=>least q (Finset.mem_of_mem_erase h) a prime (dv.trans H.card_subgroup_dvd_card)) card small
  intro q h
  rcases lev q (Finset.mem_of_mem_erase h) with one|⟨Q,cy⟩
  · exact Or.inl one
  · letI : Fact q.Prime := ⟨pr q (Finset.mem_of_mem_erase h)⟩
    letI := cy
    exact Or.inr ⟨default,FrobeniusSemiprime.inside_cyclic Q H default⟩
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem ps
/-- The subgroup conclusion holds for any squarefree index having at most
as many prime factors as the least prime divisor of the group order.
A repeated index prime is allowed if its Sylow subgroup is cyclic. -/
theorem bounded_support (S:Finset ℕ) (e:ℕ→ℕ) {r n:ℕ} (pr:∀p∈S,p.Prime)
    (pos:∀p∈S,0<e p) (lev:∀p∈S,e p=1 ∨ ∃P:Sylow p G,IsCyclic P)
    (bound:S.card≤r) (least:∀q:ℕ,q.Prime → q∣Nat.card G → r≤q)
    (size:Nat.card G=(∏q∈S,q^(e q))*n) (ct:{x:G|x^n=1}.ncard=n) :
    ∃H:Subgroup G,H.Normal ∧ ∀x:G,x∈H ↔ x^n=1 := by
  by_cases zero:r=0
  · have empty:S=∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    simp only [prod_empty,one_mul] at size
    exact ⟨⊤,inferInstance,fun x=>iff_of_true (Subgroup.mem_top _) (size ▸ pow_card_eq_one' (x:=x))⟩
  apply weighted_support S e (fun _=>1) pr pos lev (Nat.pos_of_ne_zero zero)
    (by simpa using bound) _ size ct
  intro p _ q hq dvd _
  simpa using least q hq dvd
/-- An explicit arithmetic test: for each index prime p take the least
prime factor of gcd(|G|,p−1), omitting gcd one. If the sum of their
reciprocals is at most one, the extremal root set is a normal subgroup. -/
theorem reciprocal_support (S:Finset ℕ) (e:ℕ→ℕ) {n:ℕ} (pr:∀p∈S,p.Prime)
    (pos:∀p∈S,0<e p) (lev:∀p∈S,e p=1 ∨ ∃P:Sylow p G,IsCyclic P)
    (budget:(∑p∈S,if (Nat.card G).gcd (p-1)=1 then (0:ℚ) else
        1/(((Nat.card G).gcd (p-1)).minFac:ℚ))≤1)
    (size:Nat.card G=(∏p∈S,p^e p)*n) (ct:{x:G|x^n=1}.ncard=n) :
    ∃H:Subgroup G,H.Normal ∧ ∀x:G,x∈H ↔ x^n=1 := by
  classical
  let g (p:ℕ) := (Nat.card G).gcd (p-1)
  let h (p:ℕ) := (g p).minFac
  let r := ∏p∈S,h p
  let w (p:ℕ) := if g p=1 then 0 else r/h p
  have hr : 0<r := Finset.prod_pos (fun p _=>Nat.minFac_pos _)
  have d (p:ℕ) (ps:p∈S) : h p∣r := Finset.dvd_prod_of_mem h ps
  have sum : (∑p∈S,w p)≤r := by
    have term (p:ℕ) (ps:p∈S) : (w p:ℚ)=(r:ℚ)*(if g p=1 then 0 else 1/(h p:ℚ)) := by
      by_cases one:g p=1
      · simp [w,one]
      · simp only [w,if_neg one,Nat.cast_div (d p ps) (by exact_mod_cast (Nat.minFac_pos (g p)).ne' : (h p:ℚ)≠0),mul_one_div]
    have eq : ((∑p∈S,w p:ℕ):ℚ)=(r:ℚ)*∑p∈S,(if g p=1 then 0 else 1/(h p:ℚ)) := by
      rw [Nat.cast_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl term
    have le := mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg (α:=ℚ) r)
    change (r:ℚ)*(∑p∈S,if g p=1 then 0 else 1/(h p:ℚ))≤(r:ℚ)*1 at le
    rw [←eq,mul_one] at le
    exact_mod_cast le
  apply weighted_support S e w pr pos lev hr sum _ size ct
  intro p ps q hq dg dp
  have dq : q∣g p := Nat.dvd_gcd dg dp
  have ne : g p≠1 := fun one=>hq.not_dvd_one (one ▸ dq)
  have le : h p≤q := Nat.minFac_le_of_dvd hq.two_le dq
  calc
    r = w p*h p := by rw [show w p=r/h p from if_neg ne,Nat.div_mul_cancel (d p ps)]
    _ ≤ _ := Nat.mul_le_mul_left _ le

/-- A squarefree index needs no assumptions on Sylow subgroups. -/
theorem squarefree_index {m n:ℕ} (sf:Squarefree m) (size:Nat.card G=m*n)
    (bounds:m.primeFactors.card≤(Nat.card G).minFac) (ct:{x:G|x^n=1}.ncard=n) :
    ∃H:Subgroup G,H.Normal ∧ ∀x:G,x∈H ↔ x^n=1 := by
  apply bounded_support m.primeFactors (fun _=>1) (fun p hp=>Nat.prime_of_mem_primeFactors hp)
    (by simp) (fun _ _=>Or.inl rfl) bounds (fun q hq dv=>Nat.minFac_le_of_dvd hq.two_le dv) _ ct
  simpa [Nat.prod_primeFactors_of_squarefree sf] using size

end FrobeniusMixed

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R3

/-- A squarefree exponent with at least three prime factors. Each cyclic subgroup
contributes its number of generators. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), Squarefree n →
    3 ≤ n.primeFactors.card → n ∣ Nat.card G →
    ¬(Nat.card G/n).Prime →
    ((Nat.card G).minFac ∣ Nat.card G/n → (Nat.card G).minFac^2 ∣ Nat.card G/n) →
    (∀ p q : ℕ, p.Prime → q.Prime → Nat.card G≠p*q*n) →
    (¬∃(S:Finset ℕ) (e w:ℕ→ℕ) (r:ℕ), (∀p∈S,p.Prime) ∧ (∀p∈S,0<e p) ∧
      (∀p∈S,e p=1 ∨ ∃P:Sylow p G,IsCyclic P) ∧ 0<r ∧ (∑p∈S,w p)≤r ∧
      (∀p∈S,∀q:ℕ,q.Prime → q∣Nat.card G → q∣p-1 → r≤w p*q) ∧ Nat.card G=(∏p∈S,p^e p)*n) →
    (∀ (p k : ℕ), p.Prime → Nat.card G=p^k*n → ∀ P : Sylow p G, ¬IsMulCommutative P) →
    (∀ (p k : ℕ), p.Prime → 0<k → Nat.card G=p^k*n →
      (∀ x y : G,orderOf x=p → orderOf y=p → ∃ u : G,u*x*u⁻¹∈Subgroup.zpowers y) →
      ∀ y : G,orderOf y=p → Subgroup.normalizer (Subgroup.zpowers y:Set G)≤Subgroup.centralizer (Subgroup.zpowers y:Set G)) →
    (∀ M : Subgroup G, n ∣ Nat.card M → M=⊤) →
    (∀ L : Subgroup G, n ∣ Nat.card L → ¬Group.IsSolvable L) →
    (∀ K : Subgroup G, K.Normal → K≠⊥ →
      ¬Group.IsSolvable K ∧ ¬(Nat.card K).Coprime n ∧ ∃ x : K,x^n≠1) →
    (∀ (X : Type) [Fintype X] [Nonempty X] [MulAction G X] [MulAction.IsPretransitive G X],
      (∀ g : G, g^n≠1 → ∃ x : X,g • x=x) →
      Nat.card X∣n ∧ (Nat.card X).Coprime (Nat.card G/n) ∧
      (∀ x : X,{g : MulAction.stabilizer G x | g^n=1}.ncard=n/Nat.card X) ∧
      ∀ g : G, g^n≠1 → ∃! x : X,g • x=x) →
    (¬ ∃ H : Subgroup G, Nat.card H = n) →
    n < ∑ᶠ H : {H : Subgroup G // IsCyclic H ∧ Nat.card H ∣ n}, (Nat.card H.val).totient

/-- For nonsquarefree exponents only the mixed-prime case remains. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), 1 < n → ¬ Squarefree n →
    ¬ IsPrimePow n → n ∣ Nat.card G →
    ¬(Nat.card G/n).Prime →
    ((Nat.card G).minFac ∣ Nat.card G/n → (Nat.card G).minFac^2 ∣ Nat.card G/n) →
    (∀ p q : ℕ, p.Prime → q.Prime → Nat.card G≠p*q*n) →
    (¬∃(S:Finset ℕ) (e w:ℕ→ℕ) (r:ℕ), (∀p∈S,p.Prime) ∧ (∀p∈S,0<e p) ∧
      (∀p∈S,e p=1 ∨ ∃P:Sylow p G,IsCyclic P) ∧ 0<r ∧ (∑p∈S,w p)≤r ∧
      (∀p∈S,∀q:ℕ,q.Prime → q∣Nat.card G → q∣p-1 → r≤w p*q) ∧ Nat.card G=(∏p∈S,p^e p)*n) →
    (∀ (p k : ℕ), p.Prime → Nat.card G=p^k*n → ∀ P : Sylow p G, ¬IsMulCommutative P) →
    (∀ (p k : ℕ), p.Prime → 0<k → Nat.card G=p^k*n →
      (∀ x y : G,orderOf x=p → orderOf y=p → ∃ u : G,u*x*u⁻¹∈Subgroup.zpowers y) →
      ∀ y : G,orderOf y=p → Subgroup.normalizer (Subgroup.zpowers y:Set G)≤Subgroup.centralizer (Subgroup.zpowers y:Set G)) →
    (∀ M : Subgroup G, n ∣ Nat.card M → M=⊤) →
    (∀ L : Subgroup G, n ∣ Nat.card L → ¬Group.IsSolvable L) →
    (∀ K : Subgroup G, K.Normal → K≠⊥ →
      ¬Group.IsSolvable K ∧ ¬(Nat.card K).Coprime n ∧ ∃ x : K,x^n≠1) →
    (∀ (X : Type) [Fintype X] [Nonempty X] [MulAction G X] [MulAction.IsPretransitive G X],
      (∀ g : G, g^n≠1 → ∃ x : X,g • x=x) →
      Nat.card X∣n ∧ (Nat.card X).Coprime (Nat.card G/n) ∧
      (∀ x : X,{g : MulAction.stabilizer G x | g^n=1}.ncard=n/Nat.card X) ∧
      ∀ g : G, g^n≠1 → ∃! x : X,g • x=x) →
    (¬ ∃ H : Subgroup G, Nat.card H = n) →
    n < ∑ᶠ H : {H : Subgroup G // IsCyclic H ∧ Nat.card H ∣ n}, (Nat.card H.val).totient

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1.H2 := by
  intro squareCase mixedCase G _ _ n _ hd _ count
  apply FrobeniusCount.minimal_descent _ G n (by simpa [Nat.card_eq_fintype_card] using hd) count
  intro G _ _ n dv count minimal smaller
  classical
  have hn := Nat.pos_of_dvd_of_pos dv (Nat.card_pos (α:=G))
  by_cases existsH : ∃ H : Subgroup G, Nat.card H = n
  · obtain ⟨H,hH⟩ := existsH
    have sub : (H : Set G) ⊆ {g : G | g^n=1} := fun _ hg =>
      orderOf_dvd_iff_pow_eq_one.mp (hH ▸ H.orderOf_dvd_natCard hg)
    have eqn := Set.eq_of_subset_of_ncard_le sub
      (show {g : G | g^n=1}.ncard ≤ (H : Set G).ncard by
        rw [count,← Nat.card_coe_set_eq]; exact hH.symm.le)
    exact ⟨H,fun g => Set.ext_iff.mp eqn g⟩
  have residual (L : Subgroup G) (h : n ∣ Nat.card L) (sol : Group.IsSolvable L) : False :=
    existsH (FrobeniusHall.solvable_subgroup L h count)
  have exclude (K : Subgroup G) (normal : K.Normal) (ne : K≠⊥)
      (kind : (Nat.card K).Coprime n ∨ ∀ x : K,x^n=1) : False := by
    letI := normal
    apply existsH
    apply FrobeniusRadical.quotient_step dv count K ne kind
    intro m sm d c
    letI := Fintype.ofFinite (G ⧸ K)
    obtain ⟨H,h⟩ := smaller (G ⧸ K) m sm d c
    have eq : (H:Set (G ⧸ K))={x | x^m=1} := Set.ext h
    exact ⟨H,by change Nat.card (H:Set (G ⧸ K))=m;rw [Nat.card_coe_set_eq,eq,c]⟩
  have radical (K : Subgroup G) (normal : K.Normal) (ne : K≠⊥) :
      ¬Group.IsSolvable K ∧ ¬(Nat.card K).Coprime n ∧ ∃ x : K,x^n≠1 := by
    refine ⟨?_,fun h => exclude K normal ne (Or.inl h),?_⟩
    · intro sol
      letI := normal
      letI := sol
      obtain ⟨D,nd,neq,_,kind⟩ := FrobeniusRadical.can_descend_of_solvable (n:=n) K ne
      exact exclude D nd neq kind
    · by_contra! h
      exact exclude K normal ne (Or.inr h)
  have actions (X : Type) [Fintype X] [Nonempty X] [MulAction G X] [MulAction.IsPretransitive G X]
      (cover : ∀ g : G,g^n≠1 → ∃ x : X,g • x=x) :
      Nat.card X∣n ∧ (Nat.card X).Coprime (Nat.card G/n) ∧
      (∀ x : X,{g : MulAction.stabilizer G x | g^n=1}.ncard=n/Nat.card X) ∧
      ∀ g : G,g^n≠1 → ∃! x : X,g • x=x := by
    obtain ⟨div,cop,stab⟩ := FrobeniusAction.stabilizer_count dv count cover
    exact ⟨div,cop,stab,FrobeniusAction.unique_fixed dv count cover⟩
  have powers (p k : ℕ) (prime : p.Prime) (size : Nat.card G=p^k*n) (P : Sylow p G)
      (comm : IsMulCommutative P) : False := by
    letI : Fact p.Prime := ⟨prime⟩
    letI := comm
    obtain ⟨H,_,mem⟩ := FrobeniusLocalFusion.abelian_index_roots size count P
    exact existsH ⟨H,FrobeniusRadical.card_of_roots count mem⟩
  have lines (p k : ℕ) (prime : p.Prime) (pos : 0<k) (size : Nat.card G=p^k*n) (cl : FrobeniusLines.oneClass G p) :
      ∀ y : G,orderOf y=p → Subgroup.normalizer (Subgroup.zpowers y:Set G)≤Subgroup.centralizer (Subgroup.zpowers y:Set G) := by
    letI : Fact p.Prime := ⟨prime⟩
    exact FrobeniusLines.line_normalizer pos size count cl
  have semi (p q : ℕ) (hp:p.Prime) (hq:q.Prime) (sz:Nat.card G=p*q*n) : False := by
    obtain ⟨H,_,mem⟩ := FrobeniusSemiprime.semiprime_index hp hq sz count
    exact existsH ⟨H,FrobeniusRadical.card_of_roots count mem⟩
  have mixed : ¬(∃(S:Finset ℕ) (e w:ℕ→ℕ) (r:ℕ), (∀p∈S,p.Prime) ∧ (∀p∈S,0<e p) ∧
      (∀p∈S,e p=1 ∨ ∃P:Sylow p G,IsCyclic P) ∧ 0<r ∧ (∑p∈S,w p)≤r ∧
      (∀p∈S,∀q:ℕ,q.Prime → q∣Nat.card G → q∣p-1 → r≤w p*q) ∧ Nat.card G=(∏p∈S,p^e p)*n) := by
    rintro ⟨S,e,w,r,pr,pos,lev,hr,bound,localBound,sz⟩
    obtain ⟨H,_,mem⟩ := FrobeniusMixed.weighted_support S e w pr pos lev hr bound localBound sz count
    exact existsH ⟨H,FrobeniusRadical.card_of_roots count mem⟩
  have leastSquare : (Nat.card G).minFac ∣ Nat.card G/n → (Nat.card G).minFac^2 ∣ Nat.card G/n := by
    let p := (Nat.card G).minFac
    intro divides
    obtain ⟨m,eq⟩ := divides
    have sz : Nat.card G=p*(m*n) := by rw [←mul_assoc,←eq,Nat.div_mul_cancel dv]
    have np := Nat.pos_of_dvd_of_pos dv (Nat.card_pos (α:=G))
    have ne : Nat.card G≠1 := by
      intro one
      have n1 := Nat.le_of_dvd (Nat.card_pos (α:=G)) dv
      rw [one] at n1
      have : n=1 := by omega
      exact existsH ⟨⊥,by simp [this]⟩
    have hp := Nat.minFac_prime ne
    change p^2∣Nat.card G/n
    by_contra fail
    have co : p.Coprime m := hp.coprime_iff_not_dvd.mpr (by
      rintro ⟨v,hv⟩
      apply fail
      exact ⟨v,by rw [eq,hv,pow_two]; dsimp [p];ring⟩)
    obtain ⟨H,_,card,_⟩ := FrobeniusSemiprime.least_prime_step hp co sz rfl count
    have top := minimal H (card ▸ dvd_mul_left n m)
    have full : Nat.card G=m*n := by simpa only [top,Nat.card_congr Subgroup.topEquiv.toEquiv] using card
    have mn : 0 < m*n := card ▸ Nat.card_pos (α:=H)
    have large := Nat.mul_lt_mul_of_pos_right hp.one_lt mn
    rw [one_mul,←sz,full] at large
    exact (lt_irrefl _ large)
  have cofactor : ¬(Nat.card G/n).Prime := by
    intro prime
    have size : Nat.card G=(Nat.card G/n)*n := (Nat.div_mul_cancel dv).symm
    obtain ⟨H,_,eq⟩ := FrobeniusIndex.prime_index prime size count
    have hs : (H:Set G)={x:G|x^n=1} := Set.ext eq
    apply existsH
    exact ⟨H,by change Nat.card (H:Set G)=n;rw [Nat.card_coe_set_eq,hs,count]⟩
  by_cases one : n = 1
  · subst n
    exact ⟨⊥,by simp⟩
  have two : 2 ≤ n := by omega
  by_cases pp : IsPrimePow n
  · obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff n).mp pp
    let : Fact p.Prime := ⟨hp⟩
    exact (existsH (Sylow.exists_subgroup_card_pow_prime p dv)).elim
  have total := (SemiprimeRoots.totient_count (G := G) n).symm.trans count
  by_cases square : Squarefree n
  · have atLeastTwo := Finset.one_lt_card_iff_nontrivial.mpr
        ((Nat.not_isPrimePow_iff_nontrivial_of_two_le two).mp pp)
    by_cases card : n.primeFactors.card = 2
    · obtain ⟨p,q,hpq,hset⟩ := Finset.card_eq_two.mp card
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (show p ∈ n.primeFactors by simp [hset])
      have hq : q.Prime := Nat.prime_of_mem_primeFactors (show q ∈ n.primeFactors by simp [hset])
      have hnprod := Nat.prod_primeFactors_of_squarefree square
      rw [hset] at hnprod
      have pq : p*q = n := by simpa [hpq] using hnprod
      rw [← pq] at dv count ⊢
      exact SemiprimeRoots.frobenius_semiprime (G := G) hp hq hpq dv count
    · have lt := squareCase G n square (by omega) dv cofactor leastSquare semi mixed powers lines minimal residual radical actions existsH
      rw [total] at lt
      exact (Nat.lt_irrefl _ lt).elim
  · have lt := mixedCase G n two square pp dv cofactor leastSquare semi mixed powers lines minimal residual radical actions existsH
    rw [total] at lt
    exact (Nat.lt_irrefl _ lt).elim

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R3
