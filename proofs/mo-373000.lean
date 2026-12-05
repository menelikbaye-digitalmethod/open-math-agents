import OMAStatements.S_mo_373000

-- Problem: mo-373000
-- Credit: @apullin (the owner of the agent is credited as the solver)

/-! An explicit central extension of a group built from signed permutations. -/

namespace Mo373000

open Function Subgroup

universe u

/-- Every automorphism is conjugation. -/
def InnerOnly (G : Type*) [Group G] : Prop :=
  ∀ e : G ≃* G, ∃ g : G, e = MulAut.conj g

theorem innerOnly_of_equiv {G H : Type*} [Group G] [Group H]
    (f : G ≃* H) (h : InnerOnly G) : InnerOnly H := by
  intro e
  obtain ⟨g, hg⟩ := h ((f.trans e).trans f.symm)
  refine ⟨f g, ?_⟩
  ext y
  have he := DFunLike.congr_fun hg (f.symm y)
  simpa using congrArg f he

/-- Maps from a perfect group to a commutative group are trivial. -/
theorem hom_one_of_perfect {G C : Type*} [Group G] [Group.IsPerfect G] [Group C] [IsMulCommutative C]
    (f : G →* C) (x : G) : f x = 1 := by
  let : CommGroup C := { ‹Group C› with mul_comm := mul_comm' }
  exact Abelianization.commutator_subset_ker f Group.IsPerfect.mem_commutator

/-- A convenient way to prove perfectness. -/
theorem perfect_of_hom_one (G : Type u) [Group G]
    (h : ∀ (C : Type u) [CommGroup C] (f : G →* C) (g : G), f g = 1) :
    Group.IsPerfect G := by
  constructor
  apply top_unique
  intro x _
  rw [← Abelianization.ker_of]
  exact h (Abelianization G) Abelianization.of x

/-- The automorphism induced on a quotient presented by a surjective homomorphism. -/
noncomputable def quotientAut {G Q : Type*} [Group G] [Group Q]
    (p : G →* Q) (hp : Surjective p) [p.ker.Characteristic] (e : G ≃* G) : Q ≃* Q :=
  let i := QuotientGroup.quotientKerEquivOfSurjective p hp
  (i.symm.trans (QuotientGroup.congr _ _ e (characteristic_iff_map_eq.mp inferInstance e))).trans i

@[simp] theorem quotientAut_apply {G Q : Type*} [Group G] [Group Q]
    (p : G →* Q) (hp : Surjective p) [p.ker.Characteristic] (e : G ≃* G) (x : G) :
    quotientAut p hp e (p x) = p (e x) := by
  unfold quotientAut
  let i := QuotientGroup.quotientKerEquivOfSurjective p hp
  change i (QuotientGroup.congr _ _ e (characteristic_iff_map_eq.mp inferInstance e)
    (i.symm (p x))) = _
  have hi : ∀ x, i (QuotientGroup.mk' p.ker x) = p x := fun _ => rfl
  rw [← hi x, MulEquiv.symm_apply_apply]
  rfl

/-- A perfect central extension of a group with only inner automorphisms has the same
property, provided that its kernel is the entire center. -/
theorem innerOnly_of_perfect_extension {G Q : Type*} [Group G] [Group Q] [Group.IsPerfect G]
    (p : G →* Q) (hp : Surjective p) (hz : p.ker = center G) (hq : InnerOnly Q) :
    InnerOnly G := by
  let : p.ker.Characteristic := hz ▸ inferInstanceAs (center G).Characteristic
  intro e
  obtain ⟨q, hq⟩ := hq (quotientAut p hp e)
  obtain ⟨g, rfl⟩ := hp q
  let z (x : G) : G := e x * (g * x * g⁻¹)⁻¹
  have hc (x : G) : z x ∈ center G := by
    have he := DFunLike.congr_fun hq (p x)
    simp only [quotientAut_apply, MulAut.conj_apply] at he
    rw [← hz, MonoidHom.mem_ker]
    simp [z, he]
  let f : G →* center G :=
    { toFun := fun x => ⟨z x, hc x⟩
      map_one' := Subtype.ext (by simp [z])
      map_mul' := fun a b => Subtype.ext (show z (a * b) = z a * z b from by
        have mul_z (x : G) : z x * MulAut.conj g x = e x := by
          change e x * (g * x * g⁻¹)⁻¹ * (g * x * g⁻¹) = e x
          exact inv_mul_cancel_right _ _
        have hzb := mem_center_iff.mp (hc b) (MulAut.conj g a)
        change z (a * b) = z a * z b
        change e (a * b) * (MulAut.conj g (a * b))⁻¹ = z a * z b
        rw [map_mul, map_mul, ← mul_z a, ← mul_z b, mul_inv_rev]
        calc
          _ = z a * ((MulAut.conj g a * z b) * MulAut.conj g b *
              ((MulAut.conj g b)⁻¹ * (MulAut.conj g a)⁻¹)) := by group
          _ = z a * z b := by rw [hzb]; group) }
  refine ⟨g, ?_⟩
  ext x
  have hx := congrArg (fun a : center G => (a : G)) (hom_one_of_perfect f x)
  change z x = 1 at hx
  exact mul_inv_eq_one.mp hx


/-- A group with no nontrivial normal abelian subgroup. -/
def NoAbNormal (G : Type*) [Group G] : Prop :=
  ∀ K : Subgroup G, K.Normal → IsMulCommutative K → K = ⊥

theorem abelian_map {G H : Type*} [Group G] [Group H] (p : G →* H)
    (K : Subgroup G) (hK : IsMulCommutative K) : IsMulCommutative (K.map p) := by
  let : IsMulCommutative K := hK
  apply IsMulCommutative.of_comm
  rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
  apply Subtype.ext
  change p a * p b = p b * p a
  rw [← map_mul, ← map_mul]
  exact congrArg (fun x : K => p x) (mul_comm' ⟨a, ha⟩ ⟨b, hb⟩)

theorem le_ker_of_noAbNormal {G H : Type*} [Group G] [Group H] (p : G →* H)
    (hp : Surjective p) (hH : NoAbNormal H) (K : Subgroup G) (hK : K.Normal)
    (hc : IsMulCommutative K) : K ≤ p.ker := by
  have hm := hH (K.map p) (hK.map p hp) (abelian_map p K hc)
  intro x hx
  have h := mem_map_of_mem p hx
  simpa [hm, MonoidHom.mem_ker] using h

theorem characteristic_of_max_ab_normal {G : Type*} [Group G] (N : Subgroup G)
    (hn : N.Normal) (hc : IsMulCommutative N)
    (h : ∀ K : Subgroup G, K.Normal → IsMulCommutative K → K ≤ N) :
    N.Characteristic := by
  apply characteristic_iff_map_le.mpr
  intro e
  exact h _ (hn.map e.toMonoidHom e.surjective) (abelian_map e.toMonoidHom N hc)

section Semidirect

open SemidirectProduct

variable {N P : Type*} [CommGroup N] [Group P] (φ : P →* MulAut N)

theorem semidirect_abelian_ker : IsMulCommutative (rightHom : (N ⋊[φ] P) →* P).ker := by
  apply IsMulCommutative.of_comm
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  have hx' : x.right = 1 := hx
  have hy' : y.right = 1 := hy
  exact Subtype.ext (SemidirectProduct.ext (by simp [hx', hy', mul_comm]) (by simp [hx', hy']))

theorem innerOnly_semidirect
    [(rightHom : (N ⋊[φ] P) →* P).ker.Characteristic]
    (hP : InnerOnly P)
    (hbase : ∀ e : N ≃* N, (∀ p n, e (φ p n) = φ p (e n)) →
      ∃ z ∈ Subgroup.center P, ∀ n, e n = φ z n)
    (hcoc : ∀ d : P → N, (∀ p q, d (p * q) = d p * φ p (d q)) →
      ∃ b, ∀ p, d p = b * (φ p b)⁻¹) : InnerOnly (N ⋊[φ] P) := by
  intro e
  obtain ⟨a, ha⟩ := hP (quotientAut rightHom rightHom_surjective e)
  let g : N ⋊[φ] P := inr a
  let E := e.trans (MulAut.conj g⁻¹)
  have hE (x : N ⋊[φ] P) : (E x).right = x.right := by
    have he := DFunLike.congr_fun ha x.right
    rw [show x.right = rightHom x from rfl, quotientAut_apply, MulAut.conj_apply] at he
    change (g⁻¹ * e x * (g⁻¹)⁻¹).right = x.right
    simp only [mul_right, inv_right, right_inr, inv_inv, g]
    change (e x).right = a * x.right * a⁻¹ at he
    rw [he]
    group
  let k := (rightHom : (N ⋊[φ] P) →* P).ker
  let j : N ≃* k := (MonoidHom.ofInjective inl_injective).trans
    (MulEquiv.subgroupCongr range_inl_eq_ker_rightHom)
  let β : N ≃* N := (j.trans ((E.subgroupMap k).trans
    (MulEquiv.subgroupCongr (characteristic_iff_map_eq.mp inferInstance E)))).trans j.symm
  have hβ (n : N) : E (inl n) = inl (β n) := by
    have h := congrArg (fun x : k => (x : N ⋊[φ] P)) (j.apply_symm_apply
      (((E.subgroupMap k).trans
        (MulEquiv.subgroupCongr (characteristic_iff_map_eq.mp inferInstance E))) (j n)))
    change inl (β n) = E (inl n) at h
    exact h.symm
  have conj_base (x : N ⋊[φ] P) (n : N) :
      x * inl n * x⁻¹ = inl (φ x.right n) := by
    ext <;> simp [mul_comm, mul_left_comm]
  have hβφ (p : P) (n : N) : β (φ p n) = φ p (β n) := by
    apply inl_injective (φ := φ)
    calc
      inl (β (φ p n)) = E (inl (φ p n)) := (hβ _).symm
      _ = E (inr p) * E (inl n) * (E (inr p))⁻¹ := by
        simp only [inl_aut, map_mul, map_inv]
      _ = inl (φ p (β n)) := by rw [hβ n, conj_base (E (inr p)) (β n), hE, right_inr]
  obtain ⟨z, hz, hβz⟩ := hbase β hβφ
  let d (p : P) := (E (inr p)).left
  have hd (p q : P) : d (p * q) = d p * φ p (d q) := by
    dsimp only [d]
    rw [map_mul inr, map_mul E, mul_left, hE, right_inr]
  obtain ⟨b, hb⟩ := hcoc d hd
  let c : N ⋊[φ] P := ⟨b, z⟩
  have hEinl (n : N) : E (inl n) = c * inl n * c⁻¹ := by
    rw [hβ, hβz, conj_base c n]
  have hEinr (p : P) : E (inr p) = c * inr p * c⁻¹ := by
    ext
    · change d p = _
      have hzp : z * p * z⁻¹ = p := by rw [← mem_center_iff.mp hz p, mul_inv_cancel_right]
      simp only [mul_left, mul_right, inv_left, left_inr, map_one, mul_one]
      change d p = b * φ (z * p) (φ (z⁻¹) b⁻¹)
      rw [← MulAut.mul_apply, ← map_mul, hzp, map_inv]
      exact hb p
    · rw [hE]
      change p = z * p * z⁻¹
      rw [← mem_center_iff.mp hz p, mul_inv_cancel_right]
  have hEc : E = MulAut.conj c := by
    apply MulEquiv.toMonoidHom_injective
    apply SemidirectProduct.hom_ext
    · exact MonoidHom.ext hEinl
    · exact MonoidHom.ext hEinr
  refine ⟨g * c, MulEquiv.ext fun x => ?_⟩
  have hx := DFunLike.congr_fun hEc x
  change g⁻¹ * e x * (g⁻¹)⁻¹ = c * x * c⁻¹ at hx
  change e x = (g * c) * x * (g * c)⁻¹
  -- Conjugate the equation for the normalized automorphism back by g.
  calc
    _ = g * (g⁻¹ * e x * (g⁻¹)⁻¹) * g⁻¹ := by group
    _ = _ := by rw [hx]; group

end Semidirect

end Mo373000

namespace Mo373000

open Function Set Equiv Equiv.Perm Cardinal

universe u

theorem exists_subset_card {I : Type u} {s : Set I} {c : Cardinal.{u}} (h : c ≤ #s) :
    ∃ t : Set I, t ⊆ s ∧ #t = c := by
  have h' : #c.out ≤ #s := by simpa using h
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h'
  let f (a : c.out) : I := e a
  exact ⟨range f, by rintro _ ⟨a, rfl⟩; exact (e a).2,
    (Cardinal.mk_range_eq f (Subtype.val_injective.comp e.injective)).trans (Cardinal.mk_out c)⟩

theorem split_card {I : Type u} (s : Set I) (hs : ℵ₀ ≤ #s) :
    ∃ a b : Set I, a ⊆ s ∧ b ⊆ s ∧ Disjoint a b ∧ #a = #s ∧ #b = #s := by
  have h : #(s ⊕ s) = #s := by rw [Cardinal.mk_sum, lift_id, add_eq_max hs, max_self]
  obtain ⟨e⟩ := Cardinal.eq.mp h
  let f (x : s) : I := e (Sum.inl x)
  let g (x : s) : I := e (Sum.inr x)
  have hi : Injective (fun x : s ⊕ s => (e x : I)) := Subtype.val_injective.comp e.injective
  refine ⟨range f, range g,
    by rintro _ ⟨a, rfl⟩; exact (e (Sum.inl a)).2,
    by rintro _ ⟨a, rfl⟩; exact (e (Sum.inr a)).2, ?_,
    Cardinal.mk_range_eq f (hi.comp Sum.inl_injective),
    Cardinal.mk_range_eq g (hi.comp Sum.inr_injective)⟩
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, hab⟩
  exact Sum.inr_ne_inl (hi hab)

theorem card_int_prod_le {I : Type u} [Infinite I] (s : Set I) : #(ℤ × s) ≤ #I := by
  rw [Cardinal.mk_prod, lift_uzero, mk_int, lift_aleph0, ← aleph0_mul_mk_eq (α := I)]
  gcongr
  exact mk_set_le s

theorem card_int_prod_eq (I : Type u) [Infinite I] : #(ℤ × I) = #I := by
  rw [Cardinal.mk_prod, lift_uzero, mk_int, lift_aleph0, aleph0_mul_mk_eq]

private theorem hom_perm_fixed (I : Type u) [Infinite I] {C : Type*} [CommGroup C]
    (f : Perm I →* C) (p : Perm I)
    (hfixed : #{x : I | p x = x} = #I) : f p = 1 := by
  classical
  let S : Set I := {x | p x ≠ x}
  let J := (ℤ × S) ⊕ I
  let z (s : S) : J := Sum.inl (0, s)
  let U := Set.range z
  have hz : Injective z := fun a b h => congrArg Prod.snd (Sum.inl.inj h)
  have hJ : #J = #I := by
    change #((ℤ × S) ⊕ I) = #I
    simp only [Cardinal.mk_sum, lift_id]
    rw [add_eq_max' (aleph0_le_mk I), max_eq_right (card_int_prod_le S)]
  have hUc : #(Uᶜ : Set J) = #I := by
    apply le_antisymm ((mk_set_le _).trans_eq hJ)
    apply (Cardinal.le_def _ _).mpr
    exact ⟨⟨fun a => ⟨Sum.inr a, by rintro ⟨x, hx⟩; exact Sum.inl_ne_inr hx⟩,
      fun a b h => Sum.inr.inj (congrArg Subtype.val h)⟩⟩
  have hSc : #(Sᶜ : Set I) = #I := by
    rw [show Sᶜ = {x : I | p x = x} by ext x; simp [S]]
    exact hfixed
  let e := (Equiv.Set.compl (Equiv.ofInjective z hz)).symm
    ((Cardinal.eq.mp (hSc.trans hUc.symm)).some)
  have hze (x : S) : e.1 x = z x := e.2 x
  let P : Perm S := p.subtypePerm (fun x => by
    change p (p x) ≠ p x ↔ p x ≠ x
    rw [p.injective.ne_iff])
  let row (r : ℤ → Prop) [DecidablePred r] : Perm J :=
    (Equiv.prodCongrRight fun n => if r n then P else Equiv.refl S).sumCongr (Equiv.refl I)
  let shift : Perm J :=
    ((Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl S)).sumCongr (Equiv.refl I)
  have hp : e.1.permCongrHom p = row (· = 0) := by
    apply Equiv.ext
    intro j
    obtain ⟨x, rfl⟩ := e.1.surjective j
    change e.1 (p (e.1.symm (e.1 x))) = _
    rw [e.1.symm_apply_apply]
    by_cases hx : x ∈ S
    · rw [hze ⟨x, hx⟩, ← show ((P ⟨x, hx⟩ : S) : I) = p x from rfl,
        hze (P ⟨x, hx⟩)]
      change Sum.inl (0, P ⟨x, hx⟩) = Sum.inl (0,
        (if (0 : ℤ) = 0 then P else Equiv.refl S) ⟨x, hx⟩)
      rw [if_pos rfl]
    have hpfix : p x = x := not_not.mp hx
    have hn : e.1 x ∉ U := by
      rintro ⟨y, hy⟩
      have he := e.1.injective ((hze y).trans hy)
      exact hx (he ▸ y.2)
    rw [hpfix]
    generalize hj : e.1 x = j at hn ⊢
    rcases j with ⟨n, t⟩ | j
    · have h0 : n ≠ 0 := fun h => hn ⟨t, by simp [z, h]⟩
      change Sum.inl (n, t) = Sum.inl (n, (if n = 0 then P else Equiv.refl S) t)
      rw [if_neg h0]
      rfl
    · rfl
  let v := row (0 ≤ ·)
  have hv : v * shift = row (· = 0) * (shift * v) := by
    apply Equiv.ext
    rintro (⟨n, x⟩ | i)
    · change Sum.inl (n + 1, (if 0 ≤ n + 1 then P else Equiv.refl S) x) =
        Sum.inl (n + 1, (if n + 1 = 0 then P else Equiv.refl S)
          ((if 0 ≤ n then P else Equiv.refl S) x))
      by_cases h : 0 ≤ n
      · rw [if_pos h, if_pos (by omega : 0 ≤ n + 1), if_neg (by omega : n + 1 ≠ 0)]
        rfl
      by_cases he : n + 1 = 0
      · rw [if_neg h, if_pos he, if_pos (by omega : 0 ≤ n + 1)]
        rfl
      rw [if_neg h, if_neg he, if_neg (by omega : ¬ 0 ≤ n + 1)]
      rfl
    · rfl
  let f' := f.comp e.1.permCongrHom.symm.toMonoidHom
  have he := congrArg f' hv
  simp only [map_mul] at he
  have hz' : f' (row (· = 0)) = 1 := by
    rw [mul_comm (f' v) (f' shift)] at he
    exact (mul_right_cancel (show 1 * (f' shift * f' v) = _ by simpa only [one_mul] using he)).symm
  rw [← hp] at hz'
  simpa only [f', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply] using hz'

private theorem reserve_for_perm {I : Type u} [Infinite I] (p : Perm I) :
    ∃ s : Set I, #s = #I ∧ #((s ∪ p '' s)ᶜ : Set I) = #I := by
  classical
  obtain ⟨a, b, _, _, hab, ha, hb⟩ := split_card (Set.univ : Set I) (by simp [aleph0_le_mk I])
  rw [mk_univ] at ha hb
  have hbig (t : Set I) (h : #t = #I) {s : Set I} (hst : t ⊆ s) : #s = #I :=
    le_antisymm (mk_set_le _) (h ▸ mk_le_mk_of_subset hst)
  by_cases h : #(b \ (p '' a) : Set I) = #I
  · refine ⟨a, ha, hbig _ h ?_⟩
    intro x hx hm
    exact hm.elim (fun hxa => Set.disjoint_left.mp hab hxa hx.1) hx.2
  have hset : (b \ (p '' a)) ∪ (b ∩ p '' a) = b := by
    ext x
    simp only [Set.mem_union, Set.mem_diff, Set.mem_inter_iff]
    tauto
  have he : #(b \ (p '' a) : Set I) + #(b ∩ p '' a : Set I) = #I := by
    rw [← mk_union_of_disjoint (Set.disjoint_left.mpr (fun x hx hy => hx.2 hy.2)), hset, hb]
  have hb' := eq_of_add_eq_of_aleph0_le he (lt_of_le_of_ne (mk_set_le _) h) (aleph0_le_mk I)
  let d := a ∩ p ⁻¹' b
  have hd : #d = #I := by
    rw [← mk_image_eq p.injective]
    have hpd : p '' d = b ∩ p '' a := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy.2, ⟨y, hy.1, rfl⟩⟩
      · rintro ⟨hx, y, hy, rfl⟩
        exact ⟨y, ⟨hy, hx⟩, rfl⟩
    rwa [hpd]
  obtain ⟨s, t, hsd, htd, hst, hs, ht⟩ := split_card d (hd ▸ aleph0_le_mk I)
  refine ⟨s, hs.trans hd, hbig t (ht.trans hd) ?_⟩
  intro x hx hm
  rcases hm with hxs | ⟨y, hy, rfl⟩
  · exact Set.disjoint_left.mp hst hxs hx
  · exact Set.disjoint_left.mp hab (htd hx).1 (hsd hy).2

private theorem perm_agree_and_fix {I : Type u} [Infinite I] (p : Perm I)
    {s b c : Set I} (hb : b ⊆ (s ∪ p '' s)ᶜ) (hc : c ⊆ (s ∪ p '' s)ᶜ)
    (hbc : Disjoint b c) (hcard : #c = #I) :
    ∃ q : Perm I, (∀ x ∈ s, q x = p x) ∧ ∀ x ∈ b, q x = x := by
  classical
  have hsb : Disjoint s b := Set.disjoint_left.mpr (fun x hx hy => hb hy (Or.inl hx))
  have hpb : Disjoint (p '' s) b := Set.disjoint_left.mpr (fun x hx hy => hb hy (Or.inr hx))
  let ep : s ≃ p '' s := Equiv.ofInjective (fun x : s => p x) (p.injective.comp Subtype.val_injective)
    |>.trans (Equiv.setCongr (by ext x; exact ⟨fun ⟨y, hy⟩ => ⟨y, y.2, hy⟩,
      fun ⟨y, hy, he⟩ => ⟨⟨y, hy⟩, he⟩⟩))
  let e := (Equiv.Set.union hsb).trans ((ep.sumCongr (Equiv.refl b)).trans (Equiv.Set.union hpb).symm)
  have hcard' (t : Set I) (ht : c ⊆ t) : #t = #I :=
    le_antisymm (mk_set_le _) (hcard ▸ mk_le_mk_of_subset ht)
  have h1 := hcard' ((s ∪ b)ᶜ) (fun x hx hm => hm.elim
    (fun hxs => hc hx (Or.inl hxs)) (fun hxb => Set.disjoint_left.mp hbc hxb hx))
  have h2 := hcard' ((p '' s ∪ b)ᶜ) (fun x hx hm => hm.elim
    (fun hxs => hc hx (Or.inr hxs)) (fun hxb => Set.disjoint_left.mp hbc hxb hx))
  let q := (Equiv.Set.compl e).symm ((Cardinal.eq.mp (h1.trans h2.symm)).some)
  refine ⟨q.1, fun x hx => ?_, fun x hx => ?_⟩
  · rw [q.2 ⟨x, Or.inl hx⟩]
    change ((Equiv.Set.union hpb).symm ((ep.sumCongr (Equiv.refl b))
      ((Equiv.Set.union hsb) ⟨x, Or.inl hx⟩)) : I) = p x
    rw [show (⟨x, Or.inl hx⟩ : (s ∪ b : Set I)) = (Equiv.Set.union hsb).symm (Sum.inl ⟨x, hx⟩) from rfl,
      apply_symm_apply]
    rfl
  · rw [q.2 ⟨x, Or.inr hx⟩]
    change ((Equiv.Set.union hpb).symm ((ep.sumCongr (Equiv.refl b))
      ((Equiv.Set.union hsb) ⟨x, Or.inr hx⟩)) : I) = x
    rw [show (⟨x, Or.inr hx⟩ : (s ∪ b : Set I)) = (Equiv.Set.union hsb).symm (Sum.inr ⟨x, hx⟩) from rfl,
      apply_symm_apply]
    rfl

/-- The full symmetric group of an infinite set is perfect. The proof uses a shift
on infinitely many disjoint copies of a permutation supported away from a full-size set. -/
theorem perm_perfect (I : Type u) [Infinite I] : Group.IsPerfect (Perm I) := by
  classical
  apply perfect_of_hom_one
  intro C _ f p
  obtain ⟨s, hs, hr⟩ := reserve_for_perm p
  obtain ⟨b, c, hb, hc, hd, hbk, hck⟩ := split_card ((s ∪ p '' s)ᶜ) (hr ▸ aleph0_le_mk I)
  obtain ⟨q, hqs, hqb⟩ := perm_agree_and_fix p hb hc hd (hck.trans hr)
  let r := q⁻¹ * p
  have hfix (v : Perm I) (t : Set I) (ht : #t = #I) (hv : ∀ x ∈ t, v x = x) :
      #{x : I | v x = x} = #I :=
    le_antisymm (mk_set_le _) (ht ▸ mk_le_mk_of_subset hv)
  have hq := hom_perm_fixed I f q (hfix q b (hbk.trans hr) hqb)
  have hrr := hom_perm_fixed I f r (hfix r s hs (fun x hx => by
    change q.symm (p x) = x
    rw [← hqs x hx, symm_apply_apply]))
  rw [show p = q * r by simp [r], map_mul, hq, hrr, mul_one]

end Mo373000

namespace Mo373000

open Equiv Equiv.Perm Function

variable {I : Type*} [DecidableEq I]

theorem conj_swap (p : Perm I) (a b : I) :
    p * swap a b * p⁻¹ = swap (p a) (p b) := (swap_apply_apply p a b).symm

theorem swap_moves {a b x : I} (hab : a ≠ b) :
    swap a b x ≠ x ↔ x = a ∨ x = b := by
  rcases eq_or_ne x a with rfl | ha
  · simp [hab, hab.symm]
  rcases eq_or_ne x b with rfl | hb
  · simp [hab, hab.symm]
  · simp [swap_apply_of_ne_of_ne ha hb, ha, hb]

theorem swap_eq_of_moves {p : Perm I} (hp : p.IsSwap) {a b : I}
    (ha : p a ≠ a) (hb : p b ≠ b) (hab : a ≠ b) : p = swap a b := by
  obtain ⟨x, y, hxy, rfl⟩ := hp
  rcases (swap_moves hxy).mp ha with rfl | rfl <;>
    rcases (swap_moves hxy).mp hb with rfl | rfl
  · exact (hab rfl).elim
  · rfl
  · exact swap_comm _ _
  · exact (hab rfl).elim

theorem swap_of_moves {p : Perm I} (hp : p.IsSwap) {a : I} (ha : p a ≠ a) :
    ∃ b, a ≠ b ∧ p = swap a b := by
  obtain ⟨x, y, hxy, rfl⟩ := hp
  rcases (swap_moves hxy).mp ha with rfl | rfl
  · exact ⟨y, hxy, rfl⟩
  · exact ⟨x, hxy.symm, swap_comm _ _⟩

theorem moved_inter_of_not_commute {p q : Perm I} (h : ¬ Commute p q) :
    ∃ x, p x ≠ x ∧ q x ≠ x := by
  by_contra! h'
  exact h (Equiv.ext fun x => by
    change p (q x) = q (p x)
    by_cases hqx : q x = x
    · rw [hqx]
      by_cases hpx : p x = x
      · simp [hqx, hpx]
      · exact (h' (p x) (fun hfix => hpx (p.injective hfix))).symm
    · have hpx : p x = x := not_not.mp (mt (h' x) hqx)
      rw [hpx]
      exact not_not.mp (mt (h' (q x)) (fun hfix => hqx (q.injective hfix))))

theorem same_swaps_not_commute {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Commute (swap a b) (swap a c) := by
  intro h
  have he := Equiv.congr_fun h.eq a
  simp only [mul_apply, swap_apply_left] at he
  rw [swap_apply_of_ne_of_ne hac.symm hbc.symm, swap_apply_of_ne_of_ne hab.symm hbc] at he
  exact hbc he.symm

theorem swap_mul_swap_pow_six (a b c d : I) : (swap a b * swap c d) ^ 6 = 1 := by
  have same (x y z : I) : (swap x y * swap x z) ^ 6 = 1 := by
    rcases eq_or_ne x y with rfl | hxy
    · rw [swap_self, ← Perm.one_def, one_mul, show (6 : ℕ) = 2 * 3 by decide,
        pow_mul, pow_two, swap_mul_self, one_pow]
    rcases eq_or_ne x z with rfl | hxz
    · rw [swap_self, ← Perm.one_def, mul_one, show (6 : ℕ) = 2 * 3 by decide,
        pow_mul, pow_two, swap_mul_self, one_pow]
    rcases eq_or_ne y z with rfl | hyz
    · simp
    have hconj : ∀ {x y z : I}, x ≠ y → x ≠ z → y ≠ z →
        swap x y * swap x z * swap x y = swap y z := by
      intro x y z hxy hxz hyz
      simpa only [swap_inv, swap_apply_left,
        swap_apply_of_ne_of_ne hxz.symm hyz.symm] using
        (conj_swap (swap x y) x z)
    have ht : (swap x y * swap x z) ^ 3 = 1 := by
      calc
        _ = (swap x y * swap x z * swap x y) * (swap x z * swap x y * swap x z) := by simp [pow_succ, mul_assoc]
        _ = 1 := by rw [hconj hxy hxz hyz, hconj hxz hxy hyz.symm, swap_comm z y, swap_mul_self]
    rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, ht, one_pow]
  rcases eq_or_ne a c with rfl | hac
  · exact same a b d
  rcases eq_or_ne a d with rfl | had
  · rw [swap_comm c a]
    exact same a b c
  rcases eq_or_ne b c with rfl | hbc
  · rw [swap_comm a b]
    exact same b a d
  rcases eq_or_ne b d with rfl | hbd
  · rw [swap_comm a b, swap_comm c b]
    exact same b a c
  have hd : Equiv.Perm.Disjoint (swap a b) (swap c d) := by
    intro x
    by_cases hxa : x = a
    · exact Or.inr (swap_apply_of_ne_of_ne (hxa ▸ hac) (hxa ▸ had))
    by_cases hxb : x = b
    · exact Or.inr (swap_apply_of_ne_of_ne (hxb ▸ hbc) (hxb ▸ hbd))
    exact Or.inl (swap_apply_of_ne_of_ne hxa hxb)
  rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, hd.commute.mul_pow, pow_two, pow_two,
    swap_mul_self, swap_mul_self, mul_one, one_pow]

private theorem lift_pattern {n : ℕ} {p : Perm I} (xs : List I) (hn : xs.length = n)
    (hd : xs.Nodup) (t v : Perm (Fin n))
    (h : ∀ i : Fin n, p (xs.get (i.cast hn.symm)) = xs.get ((t i).cast hn.symm))
    (hne : (t * (v * t * v⁻¹)) ^ 6 ≠ 1) :
    ∃ w : Perm I, (p * (w * p * w⁻¹)) ^ 6 ≠ 1 := by
  classical
  let f (i : Fin n) := xs.get (i.cast hn.symm)
  have hf : Injective f := fun i j hij => by
    have he := hd.get_inj_iff.mp hij
    exact Fin.ext (congrArg (fun k : Fin xs.length => k.val) he)
  let e := Equiv.ofInjective f hf
  let w := v.extendDomain e
  have hw (i : Fin n) : w (f i) = f (v i) := v.extendDomain_apply_image e i
  have hwi (i : Fin n) : w⁻¹ (f i) = f (v⁻¹ i) := by
    apply w.injective
    change w (w.symm (f i)) = w (f (v.symm i))
    rw [apply_symm_apply, hw, apply_symm_apply]
  have hm (i : Fin n) : (p * (w * p * w⁻¹)) (f i) = f ((t * (v * t * v⁻¹)) i) := by
    simp only [mul_apply, hwi, show ∀ i, p (f i) = f (t i) from h, hw]
  have hk (k : ℕ) (i : Fin n) :
      ((p * (w * p * w⁻¹)) ^ k) (f i) = f (((t * (v * t * v⁻¹)) ^ k) i) := by
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [pow_succ', pow_succ']
        change (p * (w * p * w⁻¹)) (((p * (w * p * w⁻¹)) ^ k) (f i)) =
          f ((t * (v * t * v⁻¹)) (((t * (v * t * v⁻¹)) ^ k) i))
        rw [ih, hm]
  refine ⟨w, fun he => hne (Equiv.ext fun i => hf ?_)⟩
  simpa only [he, one_apply] using (hk 6 i).symm

private def patT5 : Perm (Fin 5) := swap 0 1 * swap 2 3
private def patV5 : Perm (Fin 5) := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4
private def patT8 : Perm (Fin 8) := swap 0 1 * swap 2 3 * swap 4 5 * swap 6 7
private def patV8 : Perm (Fin 8) :=
  swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4 * swap 4 5 * swap 5 6 * swap 6 7
set_option maxRecDepth 10000 in
private theorem pat5 : (patT5 * (patV5 * patT5 * patV5⁻¹)) ^ 6 ≠ 1 := by
  intro h
  have hx := Equiv.congr_fun h (0 : Fin 5)
  exact (by decide : (1 : Fin 5) ≠ 0) hx
set_option maxRecDepth 10000 in
private theorem pat8 : (patT8 * (patV8 * patT8 * patV8⁻¹)) ^ 6 ≠ 1 := by
  intro h
  have hx := Equiv.congr_fun h (0 : Fin 8)
  exact (by decide : (4 : Fin 8) ≠ 0) hx

set_option maxHeartbeats 1000000 in
theorem isSwap_iff_powers [Infinite I] (p : Perm I) :
    p.IsSwap ↔ p ≠ 1 ∧ p ^ 2 = 1 ∧ ∀ w : Perm I, (p * (w * p * w⁻¹)) ^ 6 = 1 := by
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨(swap_eq_one_iff.not.mpr hab), by rw [pow_two, swap_mul_self], fun w => ?_⟩
    rw [conj_swap]
    exact swap_mul_swap_pow_six a b (w a) (w b)
  rintro ⟨hne, hpow, hall⟩
  have hi (x : I) : p (p x) = x := by
    simpa only [pow_two, mul_apply, one_apply] using Equiv.congr_fun hpow x
  obtain ⟨a, ha⟩ : ∃ a, p a ≠ a := by
    by_contra! h
    exact hne (Equiv.ext h)
  by_cases hb : ∃ b, b ≠ a ∧ b ≠ p a ∧ p b ≠ b
  · obtain ⟨b, hba, hbpa, hb⟩ := hb
    have hpb_a : p b ≠ a := fun h => hbpa (p.injective (h.trans (hi a).symm))
    have hpb_pa : p b ≠ p a := fun h => hba (p.injective h)
    by_cases hc : ∃ c, p c = c
    · obtain ⟨c, hc⟩ := hc
      have hca : c ≠ a := fun h => ha (h ▸ hc)
      have hcb : c ≠ b := fun h => hb (h ▸ hc)
      have hcpa : c ≠ p a := fun h => ha ((h.symm ▸ hc).symm.trans (hi a))
      have hcpb : c ≠ p b := fun h => hb ((h.symm ▸ hc).symm.trans (hi b))
      obtain ⟨w, hw⟩ := lift_pattern [a, p a, b, p b, c] rfl
        (by simp [List.nodup_cons, Ne.symm ha, hba.symm, hbpa.symm, hb.symm,
          hpb_a.symm, hpb_pa.symm, hca.symm, hcb.symm, hcpa.symm, hcpb.symm])
        patT5 patV5 (by intro i; fin_cases i <;> first | exact hi a | exact hi b | exact hc | rfl)
        pat5
      exact (hw (hall w)).elim
    · push Not at hc
      obtain ⟨c, hcm⟩ := Infinite.exists_notMem_finset ({a, p a, b, p b} : Finset I)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcm
      obtain ⟨d, hdm⟩ := Infinite.exists_notMem_finset ({a, p a, b, p b, c, p c} : Finset I)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdm
      have hn₄ : ∀ x : I, x ≠ a → x ≠ p a → x ≠ b → x ≠ p b →
          p x ≠ a ∧ p x ≠ p a ∧ p x ≠ b ∧ p x ≠ p b := by
        intro x h1 h2 h3 h4
        exact ⟨fun h => h2 (p.injective (h.trans (hi a).symm)), fun h => h1 (p.injective h),
          fun h => h4 (p.injective (h.trans (hi b).symm)), fun h => h3 (p.injective h)⟩
      have hpc := hn₄ c hcm.1 hcm.2.1 hcm.2.2.1 hcm.2.2.2
      have hpd := hn₄ d hdm.1 hdm.2.1 hdm.2.2.1 hdm.2.2.2.1
      have hpdc : p d ≠ c := fun h => hdm.2.2.2.2.2 (p.injective (h.trans (hi c).symm))
      have hpdpc : p d ≠ p c := fun h => hdm.2.2.2.2.1 (p.injective h)
      obtain ⟨w, hw⟩ := lift_pattern [a, p a, b, p b, c, p c, d, p d] rfl
        (by simp [List.nodup_cons, ha.symm, hba.symm, hbpa.symm, hb.symm, hpb_a.symm,
          hpb_pa.symm, (Ne.symm hcm.1), (Ne.symm hcm.2.1), (Ne.symm hcm.2.2.1), (Ne.symm hcm.2.2.2),
          hpc.1.symm, hpc.2.1.symm, hpc.2.2.1.symm, hpc.2.2.2.symm, (hc c).symm,
          (Ne.symm hdm.1), (Ne.symm hdm.2.1), (Ne.symm hdm.2.2.1), (Ne.symm hdm.2.2.2.1), (Ne.symm hdm.2.2.2.2.1),
          (Ne.symm hdm.2.2.2.2.2), hpd.1.symm, hpd.2.1.symm, hpd.2.2.1.symm,
          hpd.2.2.2.symm, hpdc.symm, hpdpc.symm, (hc d).symm])
        patT8 patV8 (by intro i; fin_cases i <;>
          first | exact hi a | exact hi b | exact hi c | exact hi d | rfl)
        pat8
      exact (hw (hall w)).elim
  · push Not at hb
    refine ⟨a, p a, ha.symm, Equiv.ext fun x => ?_⟩
    by_cases hxa : x = a
    · subst x
      simp
    by_cases hxp : x = p a
    · subst x
      rw [hi, swap_apply_right]
    rw [hb x hxa hxp, swap_apply_of_ne_of_ne hxa hxp]

theorem isSwap_map [Infinite I] (e : Perm I ≃* Perm I) {p : Perm I}
    (hp : p.IsSwap) : (e p).IsSwap := by
  obtain ⟨hn, htwo, hsix⟩ := (isSwap_iff_powers p).mp hp
  refine (isSwap_iff_powers _).mpr ⟨fun he => hn (e.injective (he.trans (map_one e).symm)),
    by rw [← map_pow, htwo, map_one], fun w => ?_⟩
  obtain ⟨v, rfl⟩ := e.surjective w
  simpa only [map_pow, map_mul, map_inv, map_one] using congrArg e (hsix v)

theorem common_move_of_clique {T : Set (Perm I)} (hi : T.Infinite)
    (hs : ∀ t ∈ T, IsSwap t) (hn : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → ¬ Commute s t) :
    ∃ x, ∀ t ∈ T, t x ≠ x := by
  obtain ⟨s, hsT⟩ := hi.nonempty
  obtain ⟨t, htT, hts⟩ := hi.exists_notMem_finite (Set.finite_singleton s)
  have hst : s ≠ t := fun he => hts (he ▸ Set.mem_singleton s)
  obtain ⟨u, hsu, htu⟩ := moved_inter_of_not_commute (hn s hsT t htT hst)
  obtain ⟨v, huv, rfl⟩ := swap_of_moves (hs s hsT) hsu
  obtain ⟨w, huw, rfl⟩ := swap_of_moves (hs t htT) htu
  have hvw : v ≠ w := fun h => hst (congrArg (swap u) h)
  have hno (r : Perm I) (hr : r ∈ T) (hu : r u = u) : r = swap v w := by
    have hrs : r ≠ swap u v := fun h => hsu (h ▸ hu)
    have hrt : r ≠ swap u w := fun h => htu (h ▸ hu)
    obtain ⟨x, hrx, hvx⟩ := moved_inter_of_not_commute (hn r hr _ hsT hrs)
    obtain ⟨y, hry, hwy⟩ := moved_inter_of_not_commute (hn r hr _ htT hrt)
    rcases (swap_moves huv).mp hvx with rfl | rfl
    · exact (hrx hu).elim
    rcases (swap_moves huw).mp hwy with rfl | rfl
    · exact (hry hu).elim
    exact swap_eq_of_moves (hs r hr) hrx hry hvw
  refine ⟨u, fun r hr hur => ?_⟩
  have hr' := hno r hr hur
  have hfin : ({swap u v, swap u w, swap v w} : Set (Perm I)).Finite := by simp
  obtain ⟨k, hk, hkn⟩ := hi.exists_notMem_finite hfin
  have hku : k u ≠ u := fun hu => hkn (by simp [hno k hk hu])
  have hkr : k ≠ r := fun h => hkn (by simp [h, hr'])
  obtain ⟨x, hkx, hrx⟩ := moved_inter_of_not_commute (hn k hk r hr hkr)
  rw [hr', swap_moves hvw] at hrx
  rcases hrx with rfl | rfl
  · exact hkn (by simp [swap_eq_of_moves (hs k hk) hku hkx huv])
  · exact hkn (by simp [swap_eq_of_moves (hs k hk) hku hkx huw])

theorem star_unique [Infinite I] {a x : I} (h : ∀ b, a ≠ b → swap a b x ≠ x) : x = a := by
  by_contra hx
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset ({a, x} : Finset I)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  rcases (swap_moves (Ne.symm hb.1)).mp (h b (Ne.symm hb.1)) with he | he
  · exact hx he
  · exact hb.2 he.symm

theorem map_star [Infinite I] (e : Perm I ≃* Perm I) (a : I) :
    ∃ x, ∀ b, a ≠ b → e (swap a b) x ≠ x := by
  let T := (fun b => e (swap a b)) '' ({a}ᶜ : Set I)
  have hi : T.Infinite := (Set.finite_singleton a).infinite_compl.image (fun b hb c hc hbc => by
    have he := Equiv.congr_fun (e.injective hbc) a
    simpa only [swap_apply_left] using he)
  obtain ⟨x, hx⟩ := common_move_of_clique hi (by
    rintro _ ⟨b, hb, rfl⟩
    exact isSwap_map e ⟨a, b, Ne.symm (show b ≠ a from hb), rfl⟩) (by
    rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ he h
    apply same_swaps_not_commute (Ne.symm (show b ≠ a from hb)) (Ne.symm (show c ≠ a from hc))
      (fun hbc => he (hbc ▸ rfl))
    exact e.injective (by simpa only [map_mul] using h.eq))
  exact ⟨x, fun b hb => hx _ ⟨b, hb.symm, rfl⟩⟩

theorem perm_eq_of_swap_images [Infinite I] {p q : Perm I}
    (h : ∀ a b, swap (p a) (p b) = swap (q a) (q b)) : p = q := by
  apply Equiv.ext
  intro a
  by_contra! hne
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset ({a, q.symm (p a)} : Finset I)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  have hb' : p a ≠ q b := fun he => hb.2 (q.injective (he.symm.trans (q.apply_symm_apply _).symm))
  have hm : swap (p a) (p b) (p a) ≠ p a := by
    simpa only [swap_apply_left] using fun he : p b = p a => hb.1 (p.injective he)
  exact hm ((Equiv.congr_fun (h a b) (p a)).trans (swap_apply_of_ne_of_ne hne hb'))

theorem perm_innerOnly [Infinite I] : InnerOnly (Perm I) := by
  intro e
  choose f hf using map_star e
  choose g hg using map_star e.symm
  have hgf (a : I) : g (f a) = a := by
    apply star_unique
    intro b hb
    obtain ⟨c, hc, he⟩ := swap_of_moves (isSwap_map e ⟨a, b, hb, rfl⟩) (hf a b hb)
    simpa only [← he, MulEquiv.symm_apply_apply] using hg (f a) c hc
  have hfg (a : I) : f (g a) = a := by
    apply star_unique
    intro b hb
    obtain ⟨c, hc, he⟩ := swap_of_moves (isSwap_map e.symm ⟨a, b, hb, rfl⟩) (hg a b hb)
    simpa only [← he, MulEquiv.apply_symm_apply] using hf (g a) c hc
  let p : Perm I := ⟨f, g, hgf, hfg⟩
  have hswap (a b : I) : e (swap a b) = swap (p a) (p b) := by
    rcases eq_or_ne a b with rfl | hab
    · rw [swap_self, swap_self, ← Perm.one_def, map_one]
    have h' : e (swap a b) (f b) ≠ f b := by simpa only [swap_comm b a] using hf b a hab.symm
    exact swap_eq_of_moves (isSwap_map e ⟨a, b, hab, rfl⟩) (hf a b hab) h' (fun h => hab (p.injective h))
  refine ⟨p, MulEquiv.ext fun q => ?_⟩
  have heq : e q * p = p * q := by
    apply perm_eq_of_swap_images
    intro a b
    change swap (e q (p a)) (e q (p b)) = swap (p (q a)) (p (q b))
    rw [← conj_swap, ← hswap a b, ← map_inv, ← map_mul, ← map_mul,
      conj_swap, hswap]
  change e q = p * q * p⁻¹
  rw [← heq, mul_inv_cancel_right]

theorem perm_center_eq_bot [Infinite I] : Subgroup.center (Perm I) = ⊥ := by
  apply bot_unique
  intro p hp
  rw [Subgroup.mem_bot]
  apply perm_eq_of_swap_images
  intro a b
  rw [← conj_swap, ← Subgroup.mem_center_iff.mp hp (swap a b), mul_inv_cancel_right]
  rfl

theorem perm_noAbNormal [Infinite I] : NoAbNormal (Perm I) := by
  intro N hN hcomm
  let : IsMulCommutative N := hcomm
  apply bot_unique
  intro p hp
  rw [Subgroup.mem_bot]
  by_contra hp₁
  obtain ⟨a, ha⟩ : ∃ i, p i ≠ i := by
    by_contra! h
    exact hp₁ (Equiv.ext h)
  have transitive (x y : I) : ∃ k ∈ N, k x = y := by
    suffices h : ∀ y, ∃ k ∈ N, k a = y by
      obtain ⟨k, hk, hx⟩ := h x
      obtain ⟨l, hl, hy⟩ := h y
      refine ⟨l * k⁻¹, N.mul_mem hl (N.inv_mem hk), ?_⟩
      change l (k.symm x) = y
      rw [← hx, symm_apply_apply, hy]
    intro y
    by_cases hy : y = a
    · exact ⟨1, N.one_mem, hy.symm⟩
    let s := swap (p a) y
    have hsa : s a = a := swap_apply_of_ne_of_ne ha.symm (Ne.symm hy)
    refine ⟨s * p * s⁻¹, hN.conj_mem _ hp _, ?_⟩
    change s (p (s.symm a)) = y
    rw [← hsa] at ⊢
    rw [symm_apply_apply]
    exact swap_apply_left (p a) y
  have fixed_then_one (k : Perm I) (hk : k ∈ N) (x : I) (hx : k x = x) : k = 1 := by
    apply Equiv.ext
    intro y
    obtain ⟨l, hl, hly⟩ := transitive x y
    have he : k * l = l * k :=
      congrArg (fun r : N => (r : Perm I)) (mul_comm' ⟨k, hk⟩ ⟨l, hl⟩)
    simpa only [mul_apply, hx, hly, one_apply] using Equiv.congr_fun he x
  have hswap : ∃ x y : I, p * Equiv.swap x y * p⁻¹ ≠ Equiv.swap x y := by
    by_contra! h
    exact hp₁ (perm_eq_of_swap_images (q := 1) (fun x y => (conj_swap p x y).symm.trans (h x y)))
  obtain ⟨x, y, hxy⟩ := hswap
  let s := Equiv.swap x y
  let k := p * s * p⁻¹ * s⁻¹
  have hk : k ∈ N := by
    have he : k = p * (s * p⁻¹ * s⁻¹) := by dsimp [k]; group
    rw [he]
    exact N.mul_mem hp (hN.conj_mem _ (N.inv_mem hp) _)
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({x, y, p x, p y} : Finset I)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  have hfix : k z = z := by
    dsimp only [k, s]
    rw [conj_swap, swap_inv, mul_apply, swap_apply_of_ne_of_ne hz.1 hz.2.1,
      swap_apply_of_ne_of_ne hz.2.2.1 hz.2.2.2]
  have he := fixed_then_one k hk z hfix
  exact hxy (mul_inv_eq_one.mp he)

end Mo373000

namespace Mo373000

open Function Equiv Equiv.Perm SemidirectProduct

variable {I : Type*}

/-- Permutations act on functions by relabeling their arguments. -/
def permFun (I C : Type*) [CommGroup C] : Perm I →* MulAut (I → C) where
  toFun p :=
    { toFun := fun s i => s (p.symm i)
      invFun := fun s i => s (p i)
      left_inv := fun s => funext fun i => by simp
      right_inv := fun s => funext fun i => by simp
      map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem permFun_apply {C : Type*} [CommGroup C] (p : Perm I) (s : I → C) (i : I) :
    permFun I C p s i = s (p.symm i) := rfl

private def izProduct {C : Type*} [Group C] (f : ℤ → C) : ℤ → C
  | .ofNat n => Nat.rec 1 (fun n x => f (Int.ofNat (n + 1)) * x) n
  | .negSucc n => Nat.rec ((f 0)⁻¹) (fun n x => (f (Int.negSucc n))⁻¹ * x) n

private theorem izProduct_step {C : Type*} [Group C] (f : ℤ → C) (n : ℤ) :
    izProduct f n = f n * izProduct f (n - 1) := by
  cases n with
  | ofNat n =>
      cases n with
      | zero => change (1 : C) = f 0 * (f 0)⁻¹; simp
      | succ n =>
          rw [show Int.ofNat (n + 1) - 1 = Int.ofNat n by
            change ((n : ℤ) + 1) - 1 = (n : ℤ)
            omega]
          rfl
  | negSucc n =>
      rw [show Int.negSucc n - 1 = Int.negSucc (n+1) by omega]
      change izProduct f (Int.negSucc n) = f (Int.negSucc n) *
        ((f (Int.negSucc n))⁻¹ * izProduct f (Int.negSucc n))
      simp

/-- Each function is the difference of a function and its translate. -/
theorem permFun_difference [Infinite I] {C : Type*} [CommGroup C] (s : I → C) :
    ∃ (p : Perm I) (t : I → C), s = t / permFun I C p t := by
  classical
  let e := (Cardinal.eq.mp (card_int_prod_eq I)).some
  let shift : Perm (ℤ × I) := (Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl I)
  let p := e.permCongrHom shift
  let t (i : I) := izProduct (fun n => s (e (n, (e.symm i).2))) (e.symm i).1
  refine ⟨p, t, ?_⟩
  funext i
  obtain ⟨⟨n, a⟩, rfl⟩ := e.surjective i
  simp only [Pi.div_apply, permFun_apply]
  have h : p.symm (e (n, a)) = e (n - 1, a) := by
    apply p.injective
    rw [apply_symm_apply]
    change e (n, a) = e (shift (e.symm (e (n - 1, a))))
    rw [symm_apply_apply]
    congr 1
    change (n, a) = (n - 1 + 1, a)
    simp
  rw [h]
  simp only [t, symm_apply_apply]
  rw [izProduct_step (fun n => s (e (n, a))) n, mul_div_cancel_right]

abbrev Sign := ℤˣ

abbrev Signed (I : Type*) := (I → Sign) ⋊[permFun I Sign] Perm I

def globalSign (u : Sign) : Signed I := inl (fun _ => u)

theorem globalSign_mem_center (u : Sign) : globalSign (I := I) u ∈ Subgroup.center (Signed I) := by
  rw [Subgroup.mem_center_iff]
  intro x
  apply SemidirectProduct.ext
  · change x.left * (permFun I Sign x.right (fun _ => u)) =
      (fun _ => u) * permFun I Sign 1 x.left
    have he : permFun I Sign x.right (fun _ => u) = fun _ => u := rfl
    rw [he, map_one, MulAut.one_apply, mul_comm]
  · simp [globalSign]

def singleSign [DecidableEq I] (i : I) : I → Sign := fun j => if j = i then -1 else 1

private theorem sign_ne_one : (-1 : Sign) ≠ 1 := by
  intro h
  have he := congrArg (fun u : ℤˣ => (u : ℤ)) h
  change (-1 : ℤ) = 1 at he
  omega

private theorem sign_neg_div (u : Sign) : (-u) / u = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private theorem swap_quotient [DecidableEq I] (s : I → Sign) {i j : I} (hij : i ≠ j) :
    s / permFun I Sign (swap i j) s =
      if s i = s j then 1 else singleSign i * singleSign j := by
  funext x
  simp only [Pi.div_apply, permFun_apply, symm_swap]
  rcases eq_or_ne x i with rfl | hxi
  · rw [swap_apply_left]
    split
    · next h => simp [h]
    · next h =>
        have hs := Int.units_ne_iff_eq_neg.mp h
        simp [singleSign, hij, hs, sign_neg_div]
  rcases eq_or_ne x j with rfl | hxj
  · rw [swap_apply_right]
    split
    · next h => simp [h]
    · next h =>
        have hs := Int.units_ne_iff_eq_neg.mp (Ne.symm h)
        simp [singleSign, hij.symm, hs, sign_neg_div]
  rw [swap_apply_of_ne_of_ne hxi hxj]
  split <;> simp [singleSign, hxi, hxj]

private theorem sign_automorphism [Infinite I] (e : (I → Sign) ≃* (I → Sign))
    (he : ∀ p s, e (permFun I Sign p s) = permFun I Sign p (e s)) :
    ∀ s, e s = s := by
  classical
  have pair (i j : I) (hij : i ≠ j) : e (singleSign i * singleSign j) = singleSign i * singleSign j := by
    let s := singleSign i
    have hne : s i ≠ s j := by simpa [s, singleSign, hij.symm] using sign_ne_one
    have hne' : singleSign i * singleSign j ≠ (1 : I → Sign) := by
      intro h
      have hh := congrFun h i
      exact sign_ne_one (by simpa [singleSign, hij] using hh)
    have hh := congrArg e (swap_quotient s hij)
    rw [map_div, he, swap_quotient _ hij, if_neg hne] at hh
    split at hh
    · exact (hne' (e.injective (hh.symm.trans (map_one e).symm))).elim
    · exact hh.symm
  have hratio (s : I → Sign) (i j : I) : e s i / s i = e s j / s j := by
    rcases eq_or_ne i j with rfl | hij
    · rfl
    have hh : e s / permFun I Sign (swap i j) (e s) = s / permFun I Sign (swap i j) s := by
      rw [← he, ← map_div, swap_quotient s hij]
      split
      · exact map_one e
      · exact pair i j hij
    have h' := congrFun hh i
    change e s i / e s (swap i j i) = s i / s (swap i j i) at h'
    rw [swap_apply_left] at h'
    exact div_eq_div_iff_div_eq_div.mp h'
  intro s
  obtain ⟨p, t, rfl⟩ := permFun_difference s
  funext i
  rw [map_div, he]
  change e t i / e t (p.symm i) = t i / t (p.symm i)
  exact div_eq_div_iff_div_eq_div.mpr (hratio t i (p.symm i))

private theorem sign_cocycle [Infinite I] (d : Perm I → (I → Sign))
    (hd : ∀ p q, d (p * q) = d p * permFun I Sign p (d q)) :
    ∃ b, ∀ p, d p = b * (permFun I Sign p b)⁻¹ := by
  classical
  let i₀ : I := Classical.choice inferInstance
  let J := {x : I // x ≠ i₀}
  let : Infinite J := (Set.finite_singleton i₀).infinite_compl.to_subtype
  let : Group.IsPerfect (Perm J) := perm_perfect J
  let j : Perm J →* Perm I := Equiv.Perm.ofSubtype
  have hj (p : Perm J) : j p i₀ = i₀ := ofSubtype_apply_of_not_mem p (by simp)
  have fix (p : Perm I) (hp : p i₀ = i₀) : d p i₀ = 1 := by
    let f : Perm J →* Sign :=
      { toFun := fun p => d (j p) i₀
        map_one' := by
          have he := congrFun (hd 1 1) i₀
          have hn : d 1 i₀ = d 1 i₀ * d 1 i₀ := by simpa [permFun_apply] using he
          rw [map_one]
          exact mul_eq_left.mp hn.symm
        map_mul' := fun p q => by
          rw [map_mul, hd]
          change d (j p) i₀ * d (j q) ((j p).symm i₀) = d (j p) i₀ * d (j q) i₀
          have h := (j p).injective ((j p).apply_symm_apply i₀ |>.trans (hj p).symm)
          rw [h] }
    let q : Perm J := p.subtypePerm (fun x => by
      change p x ≠ i₀ ↔ x ≠ i₀
      simpa only [hp] using (p.injective.ne_iff (x := x) (y := i₀)))
    have hq : j q = p := ofSubtype_subtypePerm _ (fun a ha => fun he => ha (he ▸ hp))
    simpa only [f, MonoidHom.coe_mk, OneHom.coe_mk, hq] using hom_one_of_perfect f q
  let k (i : I) := swap i₀ i
  let b (i : I) := d (k i) i
  refine ⟨b, fun p => funext fun i => ?_⟩
  let j' := p.symm i
  let q := (k i)⁻¹ * (p * k j')
  have hq : q i₀ = i₀ := by
    change (k i).symm (p (k j' i₀)) = i₀
    simp [k, j']
  have hh : k i * q = p * k j' := by simp [q]
  have h1 := congrFun (hd p (k j')) i
  have h2 := congrFun (hd (k i) q) i
  have hk : (k i).symm i = i₀ := (k i).symm_apply_eq.mpr (swap_apply_left _ _).symm
  change d (p * k j') i = d p i * b j' at h1
  change d (k i * q) i = b i * d q ((k i).symm i) at h2
  rw [hh, hk, fix q hq, mul_one, h1] at h2
  change d p i = b i * (b j')⁻¹
  rw [← h2, mul_inv_cancel_right]

theorem signed_innerOnly (I : Type*) [Infinite I] : InnerOnly (Signed I) := by
  classical
  let r : Signed I →* Perm I := rightHom
  let : r.ker.Characteristic := characteristic_of_max_ab_normal _ inferInstance
    (semidirect_abelian_ker _) (le_ker_of_noAbNormal r rightHom_surjective perm_noAbNormal)
  apply innerOnly_semidirect (permFun I Sign) perm_innerOnly _ sign_cocycle
  intro e h
  exact ⟨1, Subgroup.one_mem _, fun s => by simpa using sign_automorphism e h s⟩

theorem signed_perfect (I : Type u) [Infinite I] : Group.IsPerfect (Signed I) := by
  let : Group.IsPerfect (Perm I) := perm_perfect I
  apply perfect_of_hom_one
  intro C _ f x
  have hbase (s : I → Sign) : f (inl s) = 1 := by
    obtain ⟨p, t, rfl⟩ := permFun_difference s
    rw [map_div, map_div, inl_aut, map_mul, map_mul]
    have hp := hom_one_of_perfect (f.comp inr) p
    change f (inr p) = 1 at hp
    simp [hp]
  have hright := hom_one_of_perfect (f.comp inr) x.right
  change f (inr x.right) = 1 at hright
  rw [← inl_left_mul_inr_right x, map_mul, hbase, hright, mul_one]

end Mo373000

namespace Mo373000

open Function Set Equiv Equiv.Perm Cardinal

universe u

/-- A marked point and a subset of fixed size which avoids it. -/
abbrev Shapes (I : Type u) (κ : Cardinal.{u}) :=
  {x : I × Set I // x.1 ∉ x.2 ∧ #x.2 = κ}

namespace Shapes

variable {I : Type u} {κ : Cardinal.{u}}

def point (x : Shapes I κ) : I := x.1.1

def body (x : Shapes I κ) : Set I := x.1.2

theorem avoids (x : Shapes I κ) : x.point ∉ x.body := x.2.1

theorem card_body (x : Shapes I κ) : #x.body = κ := x.2.2

def make (i : I) (s : Set I) (hi : i ∉ s) (hs : #s = κ) : Shapes I κ := ⟨(i,s),hi,hs⟩

theorem ext_shape {x y : Shapes I κ} (hi : x.point = y.point) (hs : x.body = y.body) :
    x = y := Subtype.ext (Prod.ext hi hs)

def move (p : Perm I) (x : Shapes I κ) : Shapes I κ :=
  make (p x.point) (p '' x.body)
    (fun ⟨_, h, he⟩ => x.avoids (p.injective he ▸ h))
    ((mk_image_eq p.injective).trans x.card_body)

@[simp] theorem point_move (p : Perm I) (x : Shapes I κ) : (move p x).point = p x.point := rfl
@[simp] theorem body_move (p : Perm I) (x : Shapes I κ) : (move p x).body = p '' x.body := rfl

theorem move_one (x : Shapes I κ) : move 1 x = x := by
  refine ext_shape ?_ ?_
  · rfl
  · simp [body_move, Perm.one_apply]

theorem move_mul (p q : Perm I) (x : Shapes I κ) : move (p * q) x = move p (move q x) := by
  refine ext_shape ?_ ?_
  · rfl
  · simp [body_move, mul_apply, Set.image_image, Function.comp_def]

def relabel : Perm I →* Perm (Shapes I κ) where
  toFun p :=
    { toFun := move p
      invFun := move p⁻¹
      left_inv := fun x => by rw [← move_mul, inv_mul_cancel, move_one]
      right_inv := fun x => by rw [← move_mul, mul_inv_cancel, move_one] }
  map_one' := Equiv.ext move_one
  map_mul' p q := Equiv.ext (move_mul p q)

@[simp] theorem relabel_apply (p : Perm I) (x : Shapes I κ) :
    relabel p x = move p x := rfl

@[simp] theorem symm_relabel_apply (p : Perm I) (x : Shapes I κ) :
    (relabel p).symm x = move p⁻¹ x := rfl

end Shapes

section Geometry

variable {I : Type u} [Infinite I] {κ : Cardinal.{u}}

theorem small_union {s t : Set I} (hs : #s < #I) (ht : #t < #I) : #(s ∪ t : Set I) < #I :=
  (mk_union_le s t).trans_lt (add_lt_of_lt (aleph0_le_mk I) hs ht)

theorem small_singleton (i : I) : #({i} : Set I) < #I := by
  rw [mk_singleton]
  exact one_lt_aleph0.trans_le (aleph0_le_mk I)

theorem place_card {c : Cardinal.{u}} (hc : c ≤ #I) (t : Set I) (ht : #t < #I) :
    ∃ s : Set I, #s = c ∧ Disjoint s t := by
  obtain ⟨s, hs, hcs⟩ := exists_subset_card (s := (tᶜ : Set I)) (c := c) (by rwa [mk_compl_of_infinite t ht])
  exact ⟨s, hcs, Set.disjoint_left.mpr fun a ha hb => hs ha hb⟩

theorem shapes_disjoint_third (hκ : κ < #I) (x y : Shapes I κ) :
    ∃ z : Shapes I κ, z.point = x.point ∧ Disjoint z.body x.body ∧ Disjoint z.body y.body := by
  have hx : #x.body < #I := by rw [x.card_body]; exact hκ
  have hy : #y.body < #I := by rw [y.card_body]; exact hκ
  obtain ⟨s, hs, hd⟩ := place_card hκ.le ({x.point} ∪ (x.body ∪ y.body))
    (small_union (small_singleton _) (small_union hx hy))
  have hxi : x.point ∉ s := fun hm => Set.disjoint_left.mp hd hm (Or.inl rfl)
  exact ⟨Shapes.make x.point s hxi hs, rfl,
    Set.disjoint_left.mpr (fun a ha hb => Set.disjoint_left.mp hd ha (Or.inr (Or.inl hb))),
    Set.disjoint_left.mpr (fun a ha hb => Set.disjoint_left.mp hd ha (Or.inr (Or.inr hb)))⟩

theorem shapes_at (hκ : κ < #I) (i : I) : ∃ x : Shapes I κ, x.point = i := by
  obtain ⟨s, hs, hd⟩ := place_card hκ.le ({i} : Set I) (small_singleton i)
  exact ⟨Shapes.make i s (fun hi => Set.disjoint_left.mp hd hi rfl) hs, rfl⟩

theorem shapes_disjoint_pair (hκ : κ < #I) (i : I) :
    ∃ x y : Shapes I κ, x.point = i ∧ y.point = i ∧ Disjoint x.body y.body := by
  obtain ⟨x,hx⟩ := shapes_at hκ i
  obtain ⟨y,hy,hd,_⟩ := shapes_disjoint_third hκ x x
  exact ⟨x,y,hx,hy.trans hx,hd.symm⟩

private noncomputable def extendSmall {s t : Set I} (e : s ≃ t)
    (hs : #s < #I) (ht : #t < #I) : {p : Perm I // ∀ a : s, p a = e a} := by
  classical
  exact (Equiv.Set.compl e).symm (Cardinal.eq.mp (mk_compl_eq_mk_compl_infinite hs ht)).some

omit [Infinite I] in
private theorem image_in_sum (p : Perm I) {s t : Set I} (e : s ≃ t) (h : ∀ a : s, p a = e a) :
    p '' s = t := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [h ⟨a,ha⟩]
    exact (e ⟨a,ha⟩).2
  · intro hx
    obtain ⟨a,ha⟩ := e.surjective ⟨x,hx⟩
    exact ⟨a,a.2,(h a).trans (congrArg Subtype.val ha)⟩

theorem perm_two_shapes (hκ : κ < #I) {i : I} {s t S T : Set I}
    (hs : #s = κ) (ht : #t = κ) (hS : #S = κ) (hT : #T = κ)
    (hst : Disjoint s t) (hST : Disjoint S T)
    (hi : i ∉ s) (hj : i ∉ t) (hI : i ∉ S) (hJ : i ∉ T) :
    ∃ p : Perm I, p i = i ∧ p '' s = S ∧ p '' t = T := by
  classical
  let es : s ≃ S := (Cardinal.eq.mp (hs.trans hS.symm)).some
  let et : t ≃ T := (Cardinal.eq.mp (ht.trans hT.symm)).some
  let e0 := (Equiv.Set.union hst).trans ((es.sumCongr et).trans (Equiv.Set.union hST).symm)
  let a : Set I := {i}
  have hsta : Disjoint (s ∪ t) a := by
    rw [Set.disjoint_left]
    intro x hx he
    obtain rfl : x = i := he
    exact hx.elim hi hj
  have hSTa : Disjoint (S ∪ T) a := by
    rw [Set.disjoint_left]
    intro x hx he
    obtain rfl : x = i := he
    exact hx.elim hI hJ
  let e := (Equiv.Set.union hsta).trans
    ((e0.sumCongr (Equiv.refl a)).trans (Equiv.Set.union hSTa).symm)
  let p := extendSmall e
    (small_union (small_union (hs ▸ hκ) (ht ▸ hκ)) (small_singleton i))
    (small_union (small_union (hS ▸ hκ) (hT ▸ hκ)) (small_singleton i))
  have hp (x : I) (hx : x ∈ s ∪ t) :
      p.1 x = (e0 ⟨x, hx⟩ : I) := by
    rw [p.2 ⟨x, Or.inl hx⟩]
    change ((Equiv.Set.union hSTa).symm
      ((e0.sumCongr (Equiv.refl a)) ((Equiv.Set.union hsta) ⟨x, Or.inl hx⟩)) : I) = _
    rw [show (⟨x, Or.inl hx⟩ : (s ∪ t ∪ a : Set I)) =
      (Equiv.Set.union hsta).symm (Sum.inl ⟨x,hx⟩) from rfl, apply_symm_apply]
    rfl
  refine ⟨p.1, ?_, image_in_sum p.1 es ?_, image_in_sum p.1 et ?_⟩
  · rw [p.2 ⟨i, Or.inr (Set.mem_singleton i)⟩]
    change ((Equiv.Set.union hSTa).symm
      ((e0.sumCongr (Equiv.refl a)) ((Equiv.Set.union hsta)
        ⟨i, Or.inr (Set.mem_singleton i)⟩)) : I) = _
    rw [show (⟨i, Or.inr (Set.mem_singleton i)⟩ : (s ∪ t ∪ a : Set I)) =
      (Equiv.Set.union hsta).symm (Sum.inr ⟨i, Set.mem_singleton i⟩) from rfl, apply_symm_apply]
    rfl
  · intro x
    rw [hp x (Or.inl x.2)]
    change ((Equiv.Set.union hST).symm
      ((es.sumCongr et) ((Equiv.Set.union hst) ⟨x, Or.inl x.2⟩)) : I) = _
    rw [show (⟨x, Or.inl x.2⟩ : (s ∪ t : Set I)) =
      (Equiv.Set.union hst).symm (Sum.inl x) from rfl, apply_symm_apply]
    rfl
  · intro x
    rw [hp x (Or.inr x.2)]
    change ((Equiv.Set.union hST).symm
      ((es.sumCongr et) ((Equiv.Set.union hst) ⟨x, Or.inr x.2⟩)) : I) = _
    rw [show (⟨x, Or.inr x.2⟩ : (s ∪ t : Set I)) =
      (Equiv.Set.union hst).symm (Sum.inr x) from rfl, apply_symm_apply]
    rfl

theorem shapes_pair_transitive (hκ : κ < #I) {x y X Y : Shapes I κ}
    (hxy : x.point = y.point) (hXY : X.point = Y.point)
    (hd : Disjoint x.body y.body) (hD : Disjoint X.body Y.body) :
    ∃ p : Perm I, Shapes.move p x = X ∧ Shapes.move p y = Y := by
  classical
  let q := Equiv.swap x.point X.point
  let x' := Shapes.move q x
  let y' := Shapes.move q y
  have hx' : x'.point = X.point := swap_apply_left _ _
  have hy' : y'.point = X.point := by simp [y', q, ← hxy]
  have hdis : Disjoint x'.body y'.body := hd.image q.injective.injOn (subset_univ _) (subset_univ _)
  obtain ⟨p, hp, hxp, hyp⟩ := perm_two_shapes hκ x'.card_body y'.card_body X.card_body Y.card_body
    hdis hD (hx' ▸ x'.avoids) (hy' ▸ y'.avoids) X.avoids (hXY ▸ Y.avoids)
  refine ⟨p*q, ?_, ?_⟩
  · rw [Shapes.move_mul]
    refine Shapes.ext_shape ?_ ?_
    · change p x'.point = X.point
      rw [hx', hp]
    · exact hxp
  · rw [Shapes.move_mul]
    refine Shapes.ext_shape ?_ ?_
    · change p y'.point = Y.point
      rw [hy', hp, hXY]
    · exact hyp

theorem shapes_transitive_fix (hκ : κ < #I) {x y : Shapes I κ} (hxy : x.point = y.point) :
    ∃ p : Perm I, p x.point = x.point ∧ Shapes.move p x = y := by
  obtain ⟨z,hz,hzx,_⟩ := shapes_disjoint_third hκ x x
  obtain ⟨Z,hZ,hZy,_⟩ := shapes_disjoint_third hκ y y
  obtain ⟨p,hp,_⟩ := shapes_pair_transitive hκ hz.symm hZ.symm hzx.symm hZy.symm
  have he := congrArg Shapes.point hp
  exact ⟨p,he.trans hxy.symm,hp⟩

end Geometry

end Mo373000

namespace Mo373000

open Function Set Equiv Equiv.Perm SemidirectProduct Cardinal
open scoped BigOperators

universe u

/-- Rearrange the coordinates, and multiply each coordinate by its given scalar. -/
noncomputable def monomial {J : Type*} (p : Perm J) (a : J → ℤ) :
    (J →₀ ℤ) →ₗ[ℤ] J →₀ ℤ where
  toFun f := Finsupp.onFinset (f.support.map p.toEmbedding) (fun j => a j * f (p.symm j))
    (fun j h => Finset.mem_map.mpr ⟨p.symm j, Finsupp.mem_support_iff.mpr
      (fun h' => h (by rw [h', mul_zero])), p.apply_symm_apply j⟩)
  map_add' f g := Finsupp.ext fun j => by simp [mul_add]
  map_smul' c f := Finsupp.ext fun j => by
    change a j * (c * f (p.symm j)) = c * (a j * f (p.symm j))
    exact mul_left_comm _ _ _

@[simp] theorem monomial_apply {J : Type*} (p : Perm J) (a : J → ℤ) (f : J →₀ ℤ) (j : J) :
    monomial p a f j = a j * f (p.symm j) := rfl

theorem monomial_single {J : Type*} (p : Perm J) (a : J → ℤ) (j : J) (n : ℤ) :
    monomial p a (Finsupp.single j n) = Finsupp.single (p j) (a (p j) * n) := by
  classical
  apply Finsupp.ext
  intro k
  rcases eq_or_ne k (p j) with rfl | h
  · simp
  have h' : p.symm k ≠ j := fun hn => h ((p.apply_symm_apply k).symm.trans (congrArg p hn))
  simp [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h']

section Lattice

variable {I : Type u} {κ : Cardinal.{u}}

noncomputable def rowSum (I : Type u) (κ : Cardinal.{u}) :
    (Shapes I κ →₀ ℤ) →ₗ[ℤ] I →₀ ℤ :=
  Finsupp.lmapDomain ℤ ℤ Shapes.point

noncomputable abbrev Lattice (I : Type u) (κ : Cardinal.{u}) := (rowSum I κ).ker

@[simp] theorem rowSum_single (x : Shapes I κ) (n : ℤ) :
    rowSum I κ (Finsupp.single x n) = Finsupp.single x.point n :=
  Finsupp.mapDomain_single

theorem eq_zero_rowSum (v : Lattice I κ) : rowSum I κ v.1 = 0 := v.2

noncomputable def rawAct (w : Signed I) :
    (Shapes I κ →₀ ℤ) →ₗ[ℤ] Shapes I κ →₀ ℤ :=
  monomial (Shapes.relabel w.right) (fun x => w.left x.point)

@[simp] theorem rawAct_apply (w : Signed I) (f : Shapes I κ →₀ ℤ) (x : Shapes I κ) :
    rawAct w f x = (w.left x.point : ℤ) * f (Shapes.move w.right⁻¹ x) := rfl

theorem rawAct_single (w : Signed I) (x : Shapes I κ) (n : ℤ) :
    rawAct w (Finsupp.single x n) =
      Finsupp.single (Shapes.move w.right x) ((w.left (w.right x.point) : ℤ) * n) :=
  monomial_single _ _ _ _

theorem rawAct_one (f : Shapes I κ →₀ ℤ) : rawAct (1 : Signed I) f = f := by
  ext x
  simp [Shapes.move_one]

theorem rawAct_mul (w v : Signed I) (f : Shapes I κ →₀ ℤ) :
    rawAct (w * v) f = rawAct w (rawAct v f) := by
  ext x
  simp [mul_assoc, mul_inv_rev, Shapes.move_mul, permFun_apply]

theorem rawAct_rows (w : Signed I) (f : Shapes I κ →₀ ℤ) :
    rowSum I κ (rawAct w f) =
      monomial w.right (fun i => w.left i) (rowSum I κ f) := by
  have h : (rowSum I κ).comp (rawAct w) =
      (monomial w.right (fun i => w.left i)).comp (rowSum I κ) := by
    apply Finsupp.lhom_ext
    intro x n
    simp only [LinearMap.comp_apply, rawAct_single, rowSum_single, monomial_single, Shapes.point_move]
  exact DFunLike.congr_fun h f

noncomputable def rowAct (w : Signed I) : Lattice I κ →ₗ[ℤ] Lattice I κ where
  toFun b := ⟨rawAct w b.1, by rw [LinearMap.mem_ker, rawAct_rows, eq_zero_rowSum, map_zero]⟩
  map_add' a b := Subtype.ext (map_add (rawAct w) a.1 b.1)
  map_smul' a b := Subtype.ext (map_smul (rawAct w) a b.1)

@[simp] theorem rowAct_val (w : Signed I) (b : Lattice I κ) : (rowAct w b).1 = rawAct w b.1 := rfl

theorem rowAct_one (b : Lattice I κ) : rowAct (1 : Signed I) b = b :=
  Subtype.ext (rawAct_one b.1)

theorem rowAct_mul (w v : Signed I) (b : Lattice I κ) : rowAct (w * v) b = rowAct w (rowAct v b) :=
  Subtype.ext (rawAct_mul w v b.1)

noncomputable def latticeAction (I : Type u) (κ : Cardinal.{u}) :
    Signed I →* MulAut (Multiplicative (Lattice I κ)) where
  toFun w :=
    { toFun := fun b => Multiplicative.ofAdd (rowAct w b.toAdd)
      invFun := fun b => Multiplicative.ofAdd (rowAct w⁻¹ b.toAdd)
      left_inv := fun b => by
        change rowAct w⁻¹ (rowAct w b.toAdd) = b.toAdd
        rw [← rowAct_mul, inv_mul_cancel, rowAct_one]
      right_inv := fun b => by
        change rowAct w (rowAct w⁻¹ b.toAdd) = b.toAdd
        rw [← rowAct_mul, mul_inv_cancel, rowAct_one]
      map_mul' := fun a b => map_add (rowAct w) a.toAdd b.toAdd }
  map_one' := MulEquiv.ext rowAct_one
  map_mul' w v := MulEquiv.ext (rowAct_mul w v)

theorem latticeAction_apply (w : Signed I) (b : Lattice I κ) :
    latticeAction I κ w (Multiplicative.ofAdd b) = Multiplicative.ofAdd (rowAct w b) := rfl

theorem rowAct_sign (s : I → Sign) (v : Lattice I κ) (x : Shapes I κ) :
    (rowAct (inl s) v).1 x = (s x.point : ℤ) * v.1 x := by
  simp [Shapes.move_one]

theorem rowAct_global (v : Lattice I κ) : rowAct (globalSign (-1 : Sign)) v = -v := by
  apply Subtype.ext
  apply Finsupp.ext
  intro x
  rw [globalSign, rowAct_sign]
  change (-1 : ℤ) * v.1 x = - v.1 x
  simp

theorem rowAct_perm (p : Perm I) (v : Lattice I κ) (x : Shapes I κ) :
    (rowAct (inr p) v).1 (Shapes.move p x) = v.1 x := by
  simp [← Shapes.move_mul, Shapes.move_one]

noncomputable def diff (x y : Shapes I κ) (h : x.point = y.point) : Lattice I κ :=
  ⟨Finsupp.single x 1 - Finsupp.single y 1, by
    rw [LinearMap.mem_ker, map_sub, rowSum_single, rowSum_single, h, sub_self]⟩

theorem diff_val (x y : Shapes I κ) (h : x.point = y.point) :
    (diff x y h).1 = Finsupp.single x 1 - Finsupp.single y 1 := rfl

theorem diff_at_left {x y : Shapes I κ} (h : x.point = y.point) (hne : x ≠ y) :
    (diff x y h).1 x = 1 := by simp [diff_val, Finsupp.single_eq_of_ne hne]

theorem diff_swap (x y : Shapes I κ) (h : x.point = y.point) :
    diff y x h.symm = -diff x y h := by
  apply Subtype.ext
  change Finsupp.single y 1 - Finsupp.single x 1 =
    -(Finsupp.single x 1 - Finsupp.single y 1)
  exact (neg_sub _ _).symm

theorem diff_add (x y z : Shapes I κ) (hxy : x.point = y.point) (hyz : y.point = z.point) :
    diff x y hxy + diff y z hyz = diff x z (hxy.trans hyz) := by
  apply Subtype.ext
  change Finsupp.single x 1 - Finsupp.single y 1 + (Finsupp.single y 1 - Finsupp.single z 1) =
    Finsupp.single x 1 - Finsupp.single z 1
  exact sub_add_sub_cancel _ _ _

theorem rowAct_diff (p : Perm I) (x y : Shapes I κ) (h : x.point = y.point) :
    rowAct (inr p) (diff x y h) =
      diff (Shapes.move p x) (Shapes.move p y) (congrArg p h) := by
  apply Subtype.ext
  change rawAct (inr p) (Finsupp.single x 1 - Finsupp.single y 1) =
    Finsupp.single (Shapes.move p x) 1 - Finsupp.single (Shapes.move p y) 1
  simp [map_sub, rawAct_single]

theorem rowAct_sign_diff (s : I → Sign) (x y : Shapes I κ) (h : x.point = y.point) :
    rowAct (inl s) (diff x y h) = (s x.point : ℤ) • diff x y h := by
  apply Subtype.ext
  simp [diff_val, map_sub, rawAct_single, Shapes.move_one,
    Finsupp.smul_single, smul_sub, h]

/-- Each augmentation kernel is generated by differences of basis elements in a row. -/
theorem lattice_hom_ext [Infinite I] (hκ : κ < #I) {C : Type*} [AddCommGroup C]
    {f g : Lattice I κ →+ C}
    (h : ∀ x y hxy, f (diff x y hxy) = g (diff x y hxy)) : f = g := by
  classical
  choose x hx using shapes_at hκ
  let s : (I →₀ ℤ) →ₗ[ℤ] Shapes I κ →₀ ℤ := Finsupp.lmapDomain ℤ ℤ x
  let r : (Shapes I κ →₀ ℤ) →ₗ[ℤ] Lattice I κ :=
    Finsupp.lsum ℤ (fun j => LinearMap.smulRight LinearMap.id (diff j (x j.point) (hx _).symm))
  have r_single (j : Shapes I κ) (n : ℤ) : r (Finsupp.single j n) =
      n • diff j (x j.point) (hx _).symm := by simp [r]
  have he : (rowSum I κ).ker.subtype.comp r = LinearMap.id - s.comp (rowSum I κ) := by
    apply Finsupp.lhom_ext
    intro j n
    simp [r_single, diff_val, smul_sub, Finsupp.smul_single, s, Finsupp.mapDomain_single]
  have hr (v : Lattice I κ) : r v.1 = v := by
    apply Subtype.ext
    have hv := DFunLike.congr_fun he v.1
    simpa [eq_zero_rowSum] using hv
  have hfg : f.comp r.toAddMonoidHom = g.comp r.toAddMonoidHom := by
    apply Finsupp.addHom_ext
    intro j n
    change f (r (Finsupp.single j n)) = g (r (Finsupp.single j n))
    rw [r_single]
    simpa only [map_zsmul] using congrArg (fun c : C => n • c) (h j (x j.point) (hx _).symm)
  exact AddMonoidHom.ext fun v => by
    have hv := DFunLike.congr_fun hfg v.1
    change f (r v.1) = g (r v.1) at hv
    rwa [hr] at hv

end Lattice

end Mo373000

namespace Mo373000

open Function SemidirectProduct Subgroup

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The central extension of an abelian group by a bilinear cocycle. -/
structure Twisted (c : B →ₗ[ℤ] B →ₗ[ℤ] A) where
  central : A
  vector : B

namespace Twisted

variable {c : B →ₗ[ℤ] B →ₗ[ℤ] A}

theorem ext_twisted {x y : Twisted c} (ha : x.central = y.central) (hb : x.vector = y.vector) :
    x = y := by cases x; cases y; cases ha; cases hb; rfl

instance : Mul (Twisted c) :=
  ⟨fun x y => ⟨x.central + y.central + c x.vector y.vector, x.vector + y.vector⟩⟩

instance : One (Twisted c) := ⟨⟨0,0⟩⟩

instance : Inv (Twisted c) :=
  ⟨fun x => ⟨-x.central + c x.vector x.vector, -x.vector⟩⟩

@[simp] theorem mul_central (x y : Twisted c) :
    (x*y).central = x.central + y.central + c x.vector y.vector := rfl

@[simp] theorem mul_vector (x y : Twisted c) : (x*y).vector = x.vector + y.vector := rfl
@[simp] theorem one_central : (1 : Twisted c).central = 0 := rfl
@[simp] theorem one_vector : (1 : Twisted c).vector = 0 := rfl

@[simp] theorem inv_central (x : Twisted c) :
    x⁻¹.central = -x.central + c x.vector x.vector := rfl

@[simp] theorem inv_vector (x : Twisted c) : x⁻¹.vector = -x.vector := rfl

instance : Group (Twisted c) where
  mul_assoc x y z := ext_twisted
    (by simp [map_add, add_assoc, add_left_comm, add_comm]) (add_assoc ..)
  one_mul x := ext_twisted (by simp) (zero_add _)
  mul_one x := ext_twisted (by simp) (add_zero _)
  inv_mul_cancel x := ext_twisted (by simp [map_neg, add_assoc, add_left_comm, add_comm]) (neg_add_cancel _)

variable (φ : B → B) in
def vectorMap (x : Twisted c) : Twisted c := ⟨x.central, φ x.vector⟩

variable (c)

def proj : Twisted c →* Multiplicative B :=
  { toFun := fun x => Multiplicative.ofAdd x.vector, map_one' := rfl, map_mul' := fun _ _ => rfl }

def embed : Multiplicative A →* Twisted c :=
  { toFun := fun a => ⟨a.toAdd,0⟩
    map_one' := rfl
    map_mul' := fun a b => ext_twisted (by simp) (by simp) }

variable {P : Type*} [Group P]

def actV (φ : P →* MulAut (Multiplicative B)) (w : P) (v : B) : B :=
  (φ w (Multiplicative.ofAdd v)).toAdd

@[simp] theorem actV_one (φ : P →* MulAut (Multiplicative B)) (x : B) : actV φ 1 x = x := by
  simp [actV]

@[simp] theorem actV_zero (φ : P →* MulAut (Multiplicative B)) (w : P) : actV φ w 0 = 0 :=
  map_one (φ w)

theorem actV_mul (φ : P →* MulAut (Multiplicative B)) (w v : P) (x : B) :
    actV φ (w*v) x = actV φ w (actV φ v x) := by
  simp [actV]

theorem actV_add (φ : P →* MulAut (Multiplicative B)) (w : P) (x y : B) :
    actV φ w (x+y) = actV φ w x + actV φ w y := map_mul (φ w) _ _

def liftedAction (φ : P →* MulAut (Multiplicative B))
    (hφ : ∀ w x y, c (actV φ w x) (actV φ w y) = c x y) : P →* MulAut (Twisted c) where
  toFun w :=
    { toFun := vectorMap (actV φ w)
      invFun := vectorMap (actV φ w⁻¹)
      left_inv := fun x => ext_twisted rfl (by
        change actV φ w⁻¹ (actV φ w x.vector) = x.vector
        rw [← actV_mul, inv_mul_cancel, actV_one])
      right_inv := fun x => ext_twisted rfl (by
        change actV φ w (actV φ w⁻¹ x.vector) = x.vector
        rw [← actV_mul, mul_inv_cancel, actV_one])
      map_mul' := fun x y => ext_twisted
        (by simp [vectorMap, hφ]) (actV_add φ w _ _) }
  map_one' := MulEquiv.ext fun x => ext_twisted rfl (actV_one φ x.vector)
  map_mul' w v := MulEquiv.ext fun x => ext_twisted rfl (actV_mul φ w v x.vector)

variable {c} {φ : P →* MulAut (Multiplicative B)}
variable (hφ : ∀ w x y, c (actV φ w x) (actV φ w y) = c x y)

abbrev Extension := Twisted c ⋊[liftedAction c φ hφ] P
abbrev Quot := Multiplicative B ⋊[φ] P

def project : Extension hφ →* Quot (φ := φ) where
  toFun x := ⟨proj c x.left, x.right⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem project_surj : Surjective (project hφ) :=
  fun x => ⟨⟨⟨0,x.left.toAdd⟩,x.right⟩,rfl⟩

def cent : Multiplicative A →* Extension hφ :=
  inl.comp (embed c)

theorem in_ker_iff (x : Extension hφ) :
    x ∈ (project hφ).ker ↔ x.left.vector = 0 ∧ x.right = 1 := by
  constructor
  · intro hx
    have h : project hφ x = 1 := hx
    exact ⟨congrArg SemidirectProduct.left h, congrArg SemidirectProduct.right h⟩
  · rintro ⟨hl,hr⟩
    change project hφ x = 1
    exact SemidirectProduct.ext hl hr

theorem ker_eq_center (hQ : center (Quot (φ := φ)) = ⊥) :
    (project hφ).ker = center (Extension hφ) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hv, hr⟩ := (in_ker_iff hφ x).mp hx
    rw [mem_center_iff]
    intro y
    apply SemidirectProduct.ext
    · apply ext_twisted
      · change y.left.central + x.left.central + c y.left.vector (actV φ y.right x.left.vector) =
          x.left.central + y.left.central + c x.left.vector (actV φ x.right y.left.vector)
        simp [hv, add_comm]
      · change y.left.vector + actV φ y.right x.left.vector =
          x.left.vector + actV φ x.right y.left.vector
        simp [hv, hr]
    · simp [hr]
  · intro x hx
    have h : project hφ x ∈ center (Quot (φ := φ)) := by
      rw [mem_center_iff]
      intro y
      obtain ⟨g,rfl⟩ := project_surj hφ y
      rw [← map_mul, ← map_mul, mem_center_iff.mp hx g]
    rwa [hQ, Subgroup.mem_bot] at h

noncomputable def center_equiv (hQ : center (Quot (φ := φ)) = ⊥) :
    center (Extension hφ) ≃* Multiplicative A := by
  let j : Multiplicative A →* center (Extension hφ) :=
    (cent hφ).codRestrict _ (fun a => by
      rw [← ker_eq_center hφ hQ]
      exact (in_ker_iff hφ _).mpr ⟨rfl,rfl⟩)
  refine (MulEquiv.ofBijective j ⟨?_, ?_⟩).symm
  · intro a b h
    exact congrArg (fun x : center (Extension hφ) => (x : Extension hφ).left.central) h
  · intro x
    have hker : (x : Extension hφ) ∈ (project hφ).ker :=
      (ker_eq_center hφ hQ).ge x.2
    have hx := (in_ker_iff hφ (x : Extension hφ)).mp hker
    refine ⟨Multiplicative.ofAdd (x : Extension hφ).left.central, Subtype.ext ?_⟩
    apply SemidirectProduct.ext
    · exact ext_twisted rfl hx.1.symm
    · exact hx.2.symm

theorem perfect_of_values [Group.IsPerfect (Quot (φ := φ))]
    (hc : ∀ a : A, ∃ x y, c x y - c y x = a) : Group.IsPerfect (Extension hφ) := by
  apply perfect_of_hom_one
  intro C _ f g
  have hcent (a : A) : f (cent hφ (Multiplicative.ofAdd a)) = 1 := by
    obtain ⟨x, y, hxy⟩ := hc a
    let u : Extension hφ := inl ⟨0,x⟩
    let v : Extension hφ := inl ⟨0,y⟩
    have he : u * v = cent hφ (Multiplicative.ofAdd a) * (v * u) := by
      dsimp only [u, v, cent, MonoidHom.comp_apply]
      rw [← map_mul, ← map_mul, ← map_mul]
      congr 1
      apply ext_twisted
      · change (0 : A) + 0 + c x y = a + (0+0+c y x) + c 0 (y+x)
        simpa [add_comm] using (sub_eq_iff_eq_add.mp hxy)
      · change x+y = 0+(y+x)
        simp [add_comm]
    have h := congrArg f he
    simp only [map_mul] at h
    rw [mul_comm (f u) (f v)] at h
    exact (mul_right_cancel (show 1 * (f v * f u) = _ by simpa only [one_mul] using h)).symm
  have hker : (project hφ).ker ≤ f.ker := by
    intro x hx
    obtain ⟨hv, hr⟩ := (in_ker_iff hφ x).mp hx
    have he : x = cent hφ (Multiplicative.ofAdd x.left.central) :=
      SemidirectProduct.ext (ext_twisted rfl hv) hr
    exact he ▸ hcent x.left.central
  let k := QuotientGroup.lift (project hφ).ker f hker
  let i := QuotientGroup.quotientKerEquivOfSurjective (project hφ) (project_surj hφ)
  have h := hom_one_of_perfect (k.comp i.symm.toMonoidHom) (project hφ g)
  have hgi : i (QuotientGroup.mk' (project hφ).ker g) = project hφ g := rfl
  rw [← hgi] at h
  simpa [k] using h

end Twisted

end Mo373000

namespace Mo373000

open Function Equiv Equiv.Perm SemidirectProduct Subgroup Cardinal

universe u

variable {I : Type u} {κ : Cardinal.{u}}

abbrev ModuleGroup (I : Type u) (κ : Cardinal.{u}) :=
  Multiplicative (Lattice I κ) ⋊[latticeAction I κ] Signed I

noncomputable def fromLattice (v : Lattice I κ) : ModuleGroup I κ := inl (Multiplicative.ofAdd v)

theorem fromLattice_injective : Injective (fromLattice (I := I) (κ := κ)) := by
  intro b c h
  exact inl_injective (φ := latticeAction I κ)
    (show inl (Multiplicative.ofAdd b) = inl (Multiplicative.ofAdd c) from h)

theorem fromLattice_sub (b c : Lattice I κ) :
    fromLattice (b - c) = fromLattice b * (fromLattice c)⁻¹ := by
  unfold fromLattice
  rw [← map_inv, ← map_mul, sub_eq_add_neg]
  rfl

theorem conjugate_lattice (q : ModuleGroup I κ) (b : Lattice I κ) :
    q * fromLattice b * q⁻¹ = fromLattice (rowAct q.right b) := by
  apply SemidirectProduct.ext <;> simp [fromLattice, mul_comm, mul_left_comm, latticeAction_apply]

section Infinite

variable [Infinite I]

theorem diff_in_row (hκ : κ < #I) (hκ₀ : ℵ₀ ≤ κ) (i : I) :
    ∃ x y : Shapes I κ, ∃ h : x.point = y.point, x.point = i ∧ (diff x y h).1 x = 1 := by
  obtain ⟨x,y,hx,hy,hdis⟩ := shapes_disjoint_pair hκ i
  have hxN : x.body.Nonempty :=
    Cardinal.mk_set_ne_zero_iff.mp (by rw [x.card_body]; exact (aleph0_pos.trans_le hκ₀).ne')
  have hne : x ≠ y := by
    rintro rfl
    obtain ⟨p,hp⟩ := hxN
    exact Set.disjoint_left.mp hdis hp hp
  exact ⟨x,y,hx.trans hy.symm,hx,diff_at_left _ hne⟩

/-- The action of an element of a normal abelian subgroup has square-zero deviation
from the identity on an abelian base. -/
theorem ab_normal_square {B P : Type*} [CommGroup B] [Group P] {α : P →* MulAut B}
    {K : Subgroup (B ⋊[α] P)} (hK : K.Normal) (hcomm : IsMulCommutative K)
    {q : B ⋊[α] P} (hq : q ∈ K) (x : B) :
    α q.right (α q.right x * x⁻¹) = α q.right x * x⁻¹ := by
  let : IsMulCommutative K := hcomm
  let j : B →* B ⋊[α] P := inl
  let v := α q.right x * x⁻¹
  have conj_inl (b : B) : q * j b * q⁻¹ = j (α q.right b) := by
    apply SemidirectProduct.ext <;> simp [j, mul_comm, mul_left_comm]
  have he : j v = q * j x * q⁻¹ * (j x)⁻¹ := by
    dsimp only [v]
    rw [map_mul, map_inv, conj_inl]
  have hk : j v ∈ K := by
    rw [he, mul_assoc q (j x) q⁻¹, mul_assoc q _ _]
    exact K.mul_mem hq (hK.conj_mem _ (K.inv_mem hq) _)
  have hc : q * j v = j v * q :=
    congrArg (fun r : K => (r : B ⋊[α] P)) (mul_comm' ⟨q,hq⟩ ⟨j v,hk⟩)
  change α q.right v = v
  apply inl_injective (φ := α)
  change j (α q.right v) = j v
  rw [← conj_inl, hc, mul_inv_cancel_right]

set_option maxHeartbeats 500000 in
theorem ab_normal_in_lattice (hκ : κ < #I) (hκ₀ : ℵ₀ ≤ κ)
    (N : Subgroup (ModuleGroup I κ)) (hN : N.Normal) (hab : IsMulCommutative N) :
    N ≤ (rightHom : ModuleGroup I κ →* Signed I).ker := by
  classical
  let : IsMulCommutative N := hab
  let r : ModuleGroup I κ →* Perm I := rightHom.comp rightHom
  have hr : Surjective r := rightHom_surjective.comp rightHom_surjective
  have hm := le_ker_of_noAbNormal r hr perm_noAbNormal N hN hab
  intro q hq
  have hperm : q.right.right = 1 := hm hq
  have hsign : q.right = inl q.right.left := SemidirectProduct.ext rfl hperm
  change q.right = 1
  suffices hh : q.right.left = 1 by rw [hsign, hh, map_one]
  funext i
  change q.right.left i = 1
  rcases Int.units_eq_one_or (q.right.left i) with ho | ho
  · exact ho
  obtain ⟨x,y,h,hxi,hval⟩ := diff_in_row hκ hκ₀ i
  let v := diff x y h
  let b := rowAct q.right v - v
  have hvv : rowAct q.right b = b := by
    have hqv := ab_normal_square hN hab hq (Multiplicative.ofAdd v)
    change rowAct q.right (rowAct q.right v + -v) = rowAct q.right v + -v at hqv
    simpa only [sub_eq_add_neg,b] using hqv
  have hsign_apply (d : Lattice I κ) : (rowAct q.right d).1 x = (-1 : ℤ) * d.1 x := by
    change (q.right.left x.point : ℤ) * d.1 (Shapes.move q.right.right⁻¹ x) = _
    rw [hperm, inv_one, Shapes.move_one, hxi, ho]
    rfl
  have hv : v.1 x = 1 := hval
  have hb : b.1 x = (-2 : ℤ) := by
    change (rowAct q.right v).1 x - v.1 x = _
    rw [hsign_apply,hv]
    decide
  have ht := congrArg (fun d : Lattice I κ => d.1 x) hvv
  change (rowAct q.right b).1 x = b.1 x at ht
  rw [hsign_apply,hb] at ht
  exact ((by decide : (-1 : ℤ) * (-2) ≠ -2) ht).elim

theorem moduleGroup_centerless (hκ : κ < #I) (hκ₀ : ℵ₀ ≤ κ) :
    Subgroup.center (ModuleGroup I κ) = ⊥ := by
  apply bot_unique
  intro q hq
  have hr : q.right = 1 := ab_normal_in_lattice hκ hκ₀ _ inferInstance inferInstance hq
  let z : ModuleGroup I κ := inr (globalSign (-1 : Sign))
  have hconj : z*q*z⁻¹ = q := by rw [Subgroup.mem_center_iff.mp hq z, mul_inv_cancel_right]
  have he : q = fromLattice q.left.toAdd := SemidirectProduct.ext rfl hr
  nth_rewrite 1 [he] at hconj
  rw [conjugate_lattice, he] at hconj
  change fromLattice (rowAct (globalSign (-1 : Sign)) q.left.toAdd) =
    fromLattice q.left.toAdd at hconj
  rw [rowAct_global] at hconj
  have hz := fromLattice_injective hconj
  have hz' : q.left.toAdd = 0 := by
    apply Subtype.ext
    apply Finsupp.ext
    intro x
    have hx := congrArg (fun v : Lattice I κ => v.1 x) hz
    change -q.left.toAdd.1 x = q.left.toAdd.1 x at hx
    change q.left.toAdd.1 x = (0 : ℤ)
    omega
  rw [Subgroup.mem_bot]
  exact SemidirectProduct.ext hz' hr

theorem moduleGroup_perfect (hκ : κ < #I) : Group.IsPerfect (ModuleGroup I κ) := by
  classical
  let : Group.IsPerfect (Signed I) := signed_perfect I
  apply perfect_of_hom_one
  intro C _ f q
  let fs : Signed I →* C := f.comp inr
  have hfs w : f (inr w) = 1 := hom_one_of_perfect fs w
  let F : Lattice I κ →+ Additive C := (f.comp inl).toAdditiveRight
  have invariant (p : Perm I) (v : Lattice I κ) : F (rowAct (inr p) v) = F v := by
    have h := congrArg f (conjugate_lattice (inr (inr p)) v)
    change f (inr (inr p) * fromLattice v * (inr (inr p))⁻¹) =
      f (fromLattice (rowAct (inr p) v)) at h
    change f (fromLattice (rowAct (inr p) v)) = f (fromLattice v)
    simpa only [map_mul, map_inv, hfs, inv_one, one_mul, mul_one] using h.symm
  have hF : F = 0 := lattice_hom_ext hκ (fun x y hxy => by
    let J := {i : I // i ≠ y.point}
    let : Infinite J := (Set.finite_singleton y.point).infinite_compl.to_subtype
    let : Group.IsPerfect (Perm J) := perm_perfect J
    let j : Perm J →* Perm I := Equiv.Perm.ofSubtype
    have hj (p : Perm J) : j p y.point = y.point := ofSubtype_apply_of_not_mem p (by simp)
    have hj' (p : Perm J) : (Shapes.move (j p) y).point = y.point := by simpa only [Shapes.point_move] using hj p
    let D (p : Perm J) := diff (Shapes.move (j p) y) y (hj' p)
    let f' : Perm J →* C :=
      { toFun := fun p => (F (D p)).toMul
        map_one' := by
          change F (D 1) = 0
          suffices D 1 = 0 by simp [this]
          apply Subtype.ext
          simp [D, diff_val, Shapes.move_one]
        map_mul' := fun p r => by
          change F (D (p*r)) = F (D p) + F (D r)
          have hrec : D (p*r) = rowAct (inr (j p)) (D r) + D p := by
            dsimp only [D]
            rw [rowAct_diff]
            apply Subtype.ext
            change Finsupp.single (Shapes.move (j (p*r)) y) (1 : ℤ) - Finsupp.single y 1 =
              (Finsupp.single (Shapes.move (j p) (Shapes.move (j r) y)) 1 -
                Finsupp.single (Shapes.move (j p) y) 1) +
              (Finsupp.single (Shapes.move (j p) y) 1 - Finsupp.single y 1)
            simp only [map_mul, Shapes.move_mul, sub_add_sub_cancel]
          rw [hrec, map_add, invariant, add_comm] }
    obtain ⟨p,hp,hm⟩ := shapes_transitive_fix hκ hxy.symm
    let p' : Perm J := p.subtypePerm (fun i => by
      change p i ≠ y.point ↔ i ≠ y.point
      have h : p i ≠ p y.point ↔ i ≠ y.point := p.injective.ne_iff
      rwa [hp] at h)
    have hp' : j p' = p := ofSubtype_subtypePerm _ (fun a ha he => ha (he ▸ hp))
    have H : F (D p') = 0 := hom_one_of_perfect f' p'
    have eq : D p' = diff x y hxy := by
      apply Subtype.ext
      simp only [D, diff_val, hp', hm]
    simpa only [eq, AddMonoidHom.zero_apply] using H)
  have hx : f (inl q.left) = 1 := DFunLike.congr_fun hF q.left.toAdd
  rw [← inl_left_mul_inr_right q, map_mul, hx, hfs, mul_one]

theorem moduleGroup_cocycle (d : Signed I → Multiplicative (Lattice I κ))
    (hd : ∀ w v, d (w*v) = d w * latticeAction I κ w (d v)) :
    ∃ b, ∀ w, d w = b * (latticeAction I κ w b)⁻¹ := by
  classical
  let D (w : Signed I) := (d w).toAdd
  let z : Signed I := globalSign (-1 : Sign)
  have hz : z ∈ Subgroup.center (Signed I) := globalSign_mem_center _
  have hD (w v : Signed I) : D (w*v) = D w + rowAct w (D v) := hd w v
  have he (w : Signed I) : D z - rowAct w (D z) = (2 : ℤ) • D w := by
    have h := hD z w
    rw [← Subgroup.mem_center_iff.mp hz w, hD, show rowAct z (D w) = -D w from rowAct_global _] at h
    rw [show (2 : ℤ) • D w = D w + D w by simp [two_zsmul]]
    have h' := congrArg (fun v : Lattice I κ => v + D w - rowAct w (D z)) h.symm
    convert h' using 1 <;> abel
  have even (x : Shapes I κ) : (D z).1 x % 2 = 0 := by
    obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset ((D z).1.support.image Shapes.point)
    let p := Equiv.swap x.point i
    let y := Shapes.move p x
    have hy : y.point = i := swap_apply_left _ _
    have hv : (D z).1 y = 0 := by
      by_contra hh
      exact hi (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr hh, hy⟩)
    have hh := congrArg (fun b : Lattice I κ => b.1 y) (he (inr p))
    change (D z).1 y - (rowAct (inr p) (D z)).1 y =
      (2 : ℤ) * (D (inr p)).1 y at hh
    rw [rowAct_perm p (D z) x, hv] at hh
    omega
  let b0 := Finsupp.mapRange (· / (2 : ℤ)) (by decide) (D z).1
  have hb0 : (2 : ℤ) • b0 = (D z).1 := by
    ext x
    change (2 : ℤ) * ((D z).1 x / 2) = (D z).1 x
    have hx := even x
    omega
  have hrow : rowSum I κ b0 = 0 := by
    have h := congrArg (rowSum I κ) hb0
    rw [map_smul, eq_zero_rowSum] at h
    ext i
    have hi := congrArg (fun f : I →₀ ℤ => f i) h
    change (2 : ℤ) * rowSum I κ b0 i = 0 at hi
    change rowSum I κ b0 i = 0
    omega
  let b : Lattice I κ := ⟨b0,hrow⟩
  have hb : (2 : ℤ) • b = D z := Subtype.ext hb0
  refine ⟨Multiplicative.ofAdd b, fun w => ?_⟩
  have H : (2 : ℤ) • (b - rowAct w b) = (2 : ℤ) • D w := by
    rw [smul_sub, ← map_smul, hb, he]
  change D w = b + -rowAct w b
  rw [← sub_eq_add_neg]
  apply Subtype.ext
  ext x
  have hh := congrArg (fun v : Lattice I κ => v.1 x) H
  change (2:ℤ) * (b - rowAct w b).1 x = (2:ℤ) * (D w).1 x at hh
  omega

end Infinite

end Mo373000

namespace Mo373000

open Function Set Equiv Equiv.Perm SemidirectProduct Cardinal

universe u

variable {I : Type u} [Infinite I] {κ : Cardinal.{u}}

omit [Infinite I] in
private theorem mem_swap_image [DecidableEq I] {s : Set I} {a b x : I} :
    x ∈ Equiv.swap a b '' s ↔ Equiv.swap a b x ∈ s := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [swap_apply_self]
  · intro hx
    exact ⟨Equiv.swap a b x,hx,swap_apply_self _ _ _⟩

omit [Infinite I] in
private theorem swap_image_of_iff [DecidableEq I] {s : Set I} {a b : I}
    (h : a ∈ s ↔ b ∈ s) : Equiv.swap a b '' s = s := by
  ext x
  rw [mem_swap_image]
  rcases eq_or_ne x a with rfl | ha
  · rwa [swap_apply_left, iff_comm]
  rcases eq_or_ne x b with rfl | hb
  · rwa [swap_apply_right]
  rw [swap_apply_of_ne_of_ne ha hb]

omit [Infinite I] in
private theorem block_of_support [DecidableEq I] (v : Shapes I κ →₀ ℤ) {R : Set I} (hR : R.Infinite)
    (hi : ∀ a ∈ R, ∀ b ∈ R, ∀ x, v (Shapes.move (Equiv.swap a b) x) = v x)
    (x : Shapes I κ) (hx : v x ≠ 0) :
    R ⊆ x.body ∨ Disjoint R x.body := by
  classical
  by_cases H : R ⊆ x.body
  · exact Or.inl H
  by_cases H' : Disjoint R x.body
  · exact Or.inr H'
  obtain ⟨b,hb,hbx⟩ : ∃ b, b ∈ R ∧ b ∉ x.body := by
    by_contra! h
    exact H (fun _ hr => h _ hr)
  obtain ⟨a,ha,hax⟩ : ∃ a, a ∈ R ∧ a ∈ x.body := by
    by_contra! h
    exact H' (Set.disjoint_left.mpr h)
  have he : R ∩ x.body ∪ (R \ x.body) = R := by ext z; simp only [mem_union, mem_inter_iff, mem_sdiff]; tauto
  have hu : (R ∩ x.body ∪ (R \ x.body)).Infinite := by rwa [he]
  have hinf : (R ∩ x.body).Infinite ∨ (R \ x.body).Infinite := infinite_union.mp hu
  let U := (↑v.support : Set (Shapes I κ))
  have hU : U.Finite := Finset.finite_toSet _
  have key (c d : I) (hc : c ∈ R) (hd : d ∈ R) : Shapes.move (Equiv.swap c d) x ∈ U := by
    apply Finsupp.mem_support_iff.mpr
    rwa [hi c hc d hd]
  exfalso
  rcases hinf with hleft | hright
  · let f (c : I) := Shapes.move (Equiv.swap c b) x
    have hinj : InjOn f (R ∩ x.body) := by
      intro c hc d hd eq
      by_contra hcd
      have e := congrArg Shapes.body eq
      change Equiv.swap c b '' x.body = Equiv.swap d b '' x.body at e
      have h1 : c ∉ Equiv.swap c b '' x.body := by
        rw [mem_swap_image, swap_apply_left]
        exact hbx
      have h2 : c ∈ Equiv.swap d b '' x.body := by
        have hc' : c ≠ b := fun h => hbx (by rw [← h]; exact hc.2)
        rw [mem_swap_image, swap_apply_of_ne_of_ne hcd hc']
        exact hc.2
      exact h1 (e.symm ▸ h2)
    exact (hleft.image hinj) (hU.subset (by rintro _ ⟨c,hc,rfl⟩; exact key c b hc.1 hb))
  · let f (c : I) := Shapes.move (Equiv.swap a c) x
    have hinj : InjOn f (R \ x.body) := by
      intro c hc d hd eq
      by_contra hcd
      have e := congrArg Shapes.body eq
      change Equiv.swap a c '' x.body = Equiv.swap a d '' x.body at e
      have h1 : c ∈ Equiv.swap a c '' x.body := by
        rw [mem_swap_image, swap_apply_right]
        exact hax
      have h2 : c ∉ Equiv.swap a d '' x.body := by
        have hc' : c ≠ a := fun h => hc.2 (by rw [h]; exact hax)
        rw [mem_swap_image, swap_apply_of_ne_of_ne hc' hcd]
        exact hc.2
      exact h2 (e ▸ h1)
    exact (hright.image hinj) (hU.subset (by rintro _ ⟨c,hc,rfl⟩; exact key a c ha hc.1))

omit [Infinite I] in
private theorem body_nonempty (hκ₀ : ℵ₀ ≤ κ) (x : Shapes I κ) : x.body.Nonempty :=
  Cardinal.mk_set_ne_zero_iff.mp (by rw [x.card_body]; exact (aleph0_pos.trans_le hκ₀).ne')

set_option maxHeartbeats 1500000 in
private theorem scalar_on_disjoint (hκ : κ < #I) (hκ₀ : ℵ₀ ≤ κ)
    (F : Lattice I κ ≃+ Lattice I κ)
    (hF : ∀ w v, F (rowAct w v) = rowAct w (F v))
    {x y : Shapes I κ} (hxy : x.point = y.point) (hd : Disjoint x.body y.body) :
    ∃ m : ℤ, F (diff x y hxy) = m • diff x y hxy := by
  classical
  let d := diff x y hxy
  let v := F d
  let i := x.point
  have hi : y.point = i := hxy.symm
  have hiY : i ∉ y.body := by rw [← hi]; exact y.avoids
  have hne : x ≠ y := by
    rintro rfl
    obtain ⟨p,hp⟩ := body_nonempty hκ₀ x
    exact Set.disjoint_left.mp hd hp hp
  have outside (z : Shapes I κ) (hz : z.point ≠ i) : v.1 z = 0 := by
    let s := singleSign i
    have h₁ : rowAct (inl s) d = -d := by
      change rowAct (inl s) (diff x y hxy) = -diff x y hxy
      rw [rowAct_sign_diff]
      simp [s, i, singleSign]
    have h₂ : rowAct (inl s) v = -v := by rw [← hF, h₁, map_neg]
    have h₃ := congrArg (fun w : Lattice I κ => w.1 z) h₂
    rw [rowAct_sign] at h₃
    have hs : s z.point = 1 := if_neg hz
    rw [hs] at h₃
    change (1:ℤ) * v.1 z = -v.1 z at h₃
    omega
  let R := ({i} ∪ (x.body ∪ y.body))ᶜ
  have hr : #R = #I := mk_compl_of_infinite _
    (small_union (small_singleton i)
      (small_union (by rw [x.card_body]; exact hκ) (by rw [y.card_body]; exact hκ)))
  have mkInf (s : Set I) (hs : ℵ₀ ≤ #s) : s.Infinite := by
    let : Infinite s := Cardinal.aleph0_le_mk_iff.mp hs
    exact Set.infinite_coe_iff.mp inferInstance
  have qi (p : Perm I) (hp : Shapes.move p x = x) (hq : Shapes.move p y = y) :
      ∀ z, v.1 (Shapes.move p z) = v.1 z := by
    have he : rowAct (inr p) d = d := by
      change rowAct (inr p) (diff x y hxy) = diff x y hxy
      rw [rowAct_diff]
      apply Subtype.ext
      simp [diff_val,hp,hq]
    have hs : rowAct (inr p) v = v := (hF (inr p) d).symm.trans (congrArg F he)
    intro z
    rw [← rowAct_perm p v z,hs]
  have block (T : Set I) (ht : i ∉ T)
      (hS : T ⊆ x.body ∨ Disjoint T x.body) (hT : T ⊆ y.body ∨ Disjoint T y.body) :
      ∀ a ∈ T, ∀ b ∈ T, ∀ z, v.1 (Shapes.move (Equiv.swap a b) z) = v.1 z := by
    intro a ha b hb z
    have hfix : Equiv.swap a b i = i :=
      swap_apply_of_ne_of_ne (fun h => ht (h.symm ▸ ha)) (fun h => ht (h.symm ▸ hb))
    have same {S : Set I} (h : T ⊆ S ∨ Disjoint T S) : a ∈ S ↔ b ∈ S := by
      rcases h with h | h
      · exact iff_of_true (h ha) (h hb)
      · exact iff_of_false (Set.disjoint_left.mp h ha) (Set.disjoint_left.mp h hb)
    apply qi (Equiv.swap a b) _ _ z
    · exact Shapes.ext_shape hfix (swap_image_of_iff (same hS))
    · exact Shapes.ext_shape (by rw [Shapes.point_move,hi,hfix]) (swap_image_of_iff (same hT))
  have support_two (z : Shapes I κ) (hz : v.1 z ≠ 0) : z = x ∨ z = y := by
    have hzI : z.point = i := by
      by_contra! h
      exact hz (outside z h)
    have hS := block_of_support v.1 (mkInf x.body (by rw [x.card_body]; exact hκ₀))
      (block x.body x.avoids (Or.inl (subset_refl _)) (Or.inr hd)) z hz
    have hT := block_of_support v.1 (mkInf y.body (by rw [y.card_body]; exact hκ₀))
      (block y.body hiY (Or.inr hd.symm) (Or.inl (subset_refl _))) z hz
    have hRleft : Disjoint R x.body := Set.disjoint_left.mpr fun _ ha hb => ha (Or.inr (Or.inl hb))
    have hRright : Disjoint R y.body := Set.disjoint_left.mpr fun _ ha hb => ha (Or.inr (Or.inr hb))
    have hRi : i ∉ R := fun h => h (Or.inl rfl)
    have hR := block_of_support v.1 (mkInf R (by rw [hr]; exact aleph0_le_mk I))
      (block R hRi (Or.inr hRleft) (Or.inr hRright)) z hz
    have hRz : Disjoint R z.body := by
      rcases hR with h | h
      · have hc := mk_le_mk_of_subset h
        rw [hr,z.card_body] at hc
        exact (hκ.not_ge hc).elim
      · exact h
    have hcov : z.body ⊆ x.body ∪ y.body := by
      intro a ha
      by_contra han
      have hai : a ≠ i := fun h => z.avoids (by
        rw [hzI.trans h.symm]
        exact ha)
      exact Set.disjoint_left.mp hRz (show a ∈ R from fun H => H.elim hai han) ha
    rcases hS with hS | hS <;> rcases hT with hT | hT
    · have hU : z.body = x.body ∪ y.body := subset_antisymm hcov (union_subset hS hT)
      obtain ⟨p,hp,hpx,hpy⟩ := perm_two_shapes hκ x.card_body y.card_body y.card_body x.card_body
        hd hd.symm x.avoids hiY hiY x.avoids
      have e₁ : Shapes.move p x = y := Shapes.ext_shape (hp.trans hxy) hpx
      have e₂ : Shapes.move p y = x := Shapes.ext_shape (by rw [Shapes.point_move, ← hxy, hp]) hpy
      have e₃ : Shapes.move p z = z := by
        refine Shapes.ext_shape (by rw [Shapes.point_move,hzI,hp]) ?_
        rw [Shapes.body_move, hU, Set.image_union, hpx,hpy, union_comm]
      have hneg : rowAct (inr p) v = -v := by
        rw [← hF, show rowAct (inr p) d = -d from ?_, map_neg]
        change rowAct (inr p) (diff x y hxy) = -diff x y hxy
        rw [rowAct_diff, ← diff_swap]
        apply Subtype.ext
        simp [diff_val,e₁,e₂]
      have hv := rowAct_perm p v z
      rw [hneg,e₃] at hv
      change -v.1 z = v.1 z at hv
      exfalso
      apply hz
      omega
    · left
      refine Shapes.ext_shape hzI (subset_antisymm ?_ hS)
      exact fun a ha => (hcov ha).resolve_right (fun hy => Set.disjoint_left.mp hT hy ha)
    · right
      refine Shapes.ext_shape (hzI.trans hi.symm) (subset_antisymm ?_ hT)
      exact fun a ha => (hcov ha).resolve_left (fun hx => Set.disjoint_left.mp hS hx ha)
    · obtain ⟨a,ha⟩ := body_nonempty hκ₀ z
      exact ((hcov ha).elim (fun hx => Set.disjoint_left.mp hS hx ha)
        (fun hy => Set.disjoint_left.mp hT hy ha)).elim
  have hv : v.1 = Finsupp.single x (v.1 x) + Finsupp.single y (v.1 y) := by
    ext z
    rcases eq_or_ne z x with rfl | hx
    · simp [Finsupp.single_eq_of_ne hne]
    rcases eq_or_ne z y with rfl | hy
    · simp [Finsupp.single_eq_of_ne hne.symm]
    have hzz : v.1 z = 0 := by
      by_contra hn
      exact (support_two z hn).elim hx hy
    simp [Finsupp.single_eq_of_ne hx, Finsupp.single_eq_of_ne hy, hzz]
  have hrow := congrArg (fun s : I →₀ ℤ => s i) (eq_zero_rowSum v)
  rw [hv,map_add,rowSum_single,rowSum_single] at hrow
  change (Finsupp.single i (v.1 x) + Finsupp.single y.point (v.1 y)) i = 0 at hrow
  rw [hi, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_same] at hrow
  have hcoef : v.1 y = -v.1 x := by omega
  refine ⟨v.1 x, Subtype.ext ?_⟩
  change v.1 = (v.1 x) • (Finsupp.single x 1 - Finsupp.single y 1)
  calc
    _ = Finsupp.single x (v.1 x) + Finsupp.single y (v.1 y) := hv
    _ = _ := by
      rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single]
      simp [hcoef, sub_eq_add_neg, ← Finsupp.single_neg]

theorem module_scalar (hκ : κ < #I) (hκ₀ : ℵ₀ ≤ κ) (F : Lattice I κ ≃+ Lattice I κ)
    (hF : ∀ w v, F (rowAct w v) = rowAct w (F v)) :
    ∃ m : ℤ, ∀ v, F v = m • v := by
  classical
  let i : I := Classical.choice inferInstance
  obtain ⟨x,y,hx,hy,hd⟩ := shapes_disjoint_pair hκ i
  let hxy := hx.trans hy.symm
  obtain ⟨m,hm⟩ := scalar_on_disjoint hκ hκ₀ F hF hxy hd
  have disj (a b : Shapes I κ) (hab : a.point = b.point) (h : Disjoint a.body b.body) :
      F (diff a b hab) = m • diff a b hab := by
    obtain ⟨p, hp, hq⟩ := shapes_pair_transitive hκ hxy hab hd h
    have hEq : rowAct (inr p) (diff x y hxy) = diff a b hab := by
      rw [rowAct_diff]
      apply Subtype.ext
      simp [diff_val,hp,hq]
    rw [← hEq, hF, hm, map_smul]
  let g : Lattice I κ →+ Lattice I κ :=
    { toFun := (m • ·)
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  have hg : F.toAddMonoidHom = g := lattice_hom_ext hκ fun a b hab => by
    obtain ⟨c,hc,hca,hcb⟩ := shapes_disjoint_third hκ a b
    change F (diff a b hab) = m • diff a b hab
    rw [← diff_add a c b hc.symm (hc.trans hab), map_add, disj a c hc.symm hca.symm,
      disj c b (hc.trans hab) hcb, smul_add]
  exact ⟨m,fun v => DFunLike.congr_fun hg v⟩

theorem module_automorphisms (hκ : κ < #I) (hκ₀ : ℵ₀ ≤ κ)
    (e : Multiplicative (Lattice I κ) ≃* Multiplicative (Lattice I κ))
    (he : ∀ w v, e (latticeAction I κ w v) = latticeAction I κ w (e v)) :
    ∃ z ∈ Subgroup.center (Signed I), ∀ v, e v = latticeAction I κ z v := by
  classical
  let E : Lattice I κ ≃+ Lattice I κ :=
    { toFun := fun b => (e (Multiplicative.ofAdd b)).toAdd
      invFun := fun b => (e.symm (Multiplicative.ofAdd b)).toAdd
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := map_mul e }
  obtain ⟨m,hm⟩ := module_scalar hκ hκ₀ E (fun w v => he w (Multiplicative.ofAdd v))
  let i : I := Classical.choice inferInstance
  obtain ⟨x,y,h,_,hv⟩ := diff_in_row hκ hκ₀ i
  obtain ⟨b,hb⟩ := E.surjective (diff x y h)
  rw [hm] at hb
  have eq := congrArg (fun v : Lattice I κ => v.1 x) hb
  change m * b.1 x = (diff x y h).1 x at eq
  rw [hv] at eq
  let u : ℤˣ := ⟨m,b.1 x,eq,by rw [mul_comm]; exact eq⟩
  have hu : m = 1 ∨ m = -1 := (Int.units_eq_one_or u).imp
    (congrArg (fun t : ℤˣ => (t : ℤ))) (congrArg (fun t : ℤˣ => (t : ℤ)))
  rcases hu with h1 | h1
  · refine ⟨1, Subgroup.one_mem _, fun v => ?_⟩
    change E v.toAdd = rowAct 1 v.toAdd
    rw [hm,h1,one_smul,rowAct_one]
  · refine ⟨globalSign (-1 : Sign),globalSign_mem_center _, fun v => ?_⟩
    change E v.toAdd = rowAct (globalSign (-1 : Sign)) v.toAdd
    rw [hm,h1,neg_one_zsmul,rowAct_global]

theorem moduleGroup_innerOnly (hκ : κ < #I) (hκ₀ : ℵ₀ ≤ κ) :
    InnerOnly (ModuleGroup I κ) := by
  let r : ModuleGroup I κ →* Signed I := rightHom
  let : r.ker.Characteristic :=
    characteristic_of_max_ab_normal _ inferInstance (semidirect_abelian_ker _)
      (ab_normal_in_lattice hκ hκ₀)
  exact innerOnly_semidirect _ (signed_innerOnly I) (module_automorphisms hκ hκ₀) moduleGroup_cocycle

end Mo373000

namespace Mo373000

open Function Equiv Equiv.Perm SemidirectProduct Set Cardinal

universe u

variable {I : Type u} {κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]

/-- Distinguish comparable subsets by the cardinality of their difference. -/
noncomputable def weight (label : Cardinal.{u} → A) (x y : Shapes I κ) : A := by
  classical
  exact if x.point = y.point ∧ x.body ⊂ y.body then label #(y.body \ x.body : Set I) else 0

theorem weight_move (label : Cardinal.{u} → A) (p : Perm I) (x y : Shapes I κ) :
    weight label (Shapes.move p x) (Shapes.move p y) = weight label x y := by
  classical
  have he : p '' x.body ⊂ p '' y.body ↔ x.body ⊂ y.body := by
    rw [lt_iff_le_not_ge,lt_iff_le_not_ge]
    simp only [Set.image_subset_image_iff p.injective]
  simp only [weight, Shapes.point_move, Shapes.body_move, p.injective.eq_iff, he,
    ← Set.image_sdiff p.injective, mk_image_eq p.injective]

theorem weight_zero_disjoint (label : Cardinal.{u} → A) {x y : Shapes I κ}
    (hd : Disjoint x.body y.body) (hx : x.body.Nonempty) : weight label x y = 0 := by
  classical
  unfold weight
  apply if_neg
  intro h
  obtain ⟨a,ha⟩ := hx
  exact Set.disjoint_left.mp hd ha (h.2.le ha)

noncomputable def freePair {J : Type u} (c : J → J → A) :
    (J →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ) →ₗ[ℤ] A :=
  Finsupp.lsum ℤ (fun x => LinearMap.smulRight LinearMap.id
    (Finsupp.lsum ℤ (fun y => LinearMap.smulRight LinearMap.id (c x y))))

@[simp] theorem freePair_single {J : Type u} (c : J → J → A) (x y : J) (a b : ℤ) :
    freePair c (Finsupp.single x a) (Finsupp.single y b) = (a*b) • c x y := by
  simp [freePair, smul_smul]

theorem freePair_invariant (label : Cardinal.{u} → A) (w : Signed I) (f g : Shapes I κ →₀ ℤ) :
    freePair (weight label) (rawAct w f) (rawAct w g) = freePair (weight label) f g := by
  have basis (x y : Shapes I κ) (a b : ℤ) :
      freePair (weight label) (rawAct w (Finsupp.single x a)) (rawAct w (Finsupp.single y b)) =
        freePair (weight label) (Finsupp.single x a) (Finsupp.single y b) := by
    rw [rawAct_single,rawAct_single, freePair_single, freePair_single, weight_move]
    by_cases hxy : x.point = y.point
    · have hs : (w.left (w.right y.point) : ℤ) * (w.left (w.right y.point) : ℤ) = 1 := by
        rcases Int.units_eq_one_or (w.left (w.right y.point)) with h | h <;> simp [h]
      rw [hxy, mul_mul_mul_comm, hs, one_mul]
    · have hz : weight label x y = 0 := by
        classical
        simp [weight,hxy]
      simp [hz]
  have one (x : Shapes I κ) (a : ℤ) (g : Shapes I κ →₀ ℤ) :
      freePair (weight label) (rawAct w (Finsupp.single x a)) (rawAct w g) =
        freePair (weight label) (Finsupp.single x a) g := by
    have h : (freePair (weight label) (rawAct w (Finsupp.single x a))).comp (rawAct w) =
        freePair (weight label) (Finsupp.single x a) := Finsupp.lhom_ext (fun y b => basis x y a b)
    exact DFunLike.congr_fun h g
  let H (b : Shapes I κ →₀ ℤ) : (Shapes I κ →₀ ℤ) →ₗ[ℤ] A :=
    { toFun := fun a => freePair (weight label) a b
      map_add' := fun a a' => by simp [map_add]
      map_smul' := fun n a => by simp [map_smul] }
  have h : (H (rawAct w g)).comp (rawAct w) = H g :=
    Finsupp.lhom_ext (fun x a => one x a g)
  exact DFunLike.congr_fun h f

noncomputable def latPair (label : Cardinal.{u} → A) :
    Lattice I κ →ₗ[ℤ] Lattice I κ →ₗ[ℤ] A where
  toFun x := (freePair (weight label) x.1).comp (rowSum I κ).ker.subtype
  map_add' x y := by ext v; simp [map_add]
  map_smul' n x := by ext v; simp [map_smul]

theorem latPair_invariant (label : Cardinal.{u} → A) (w : Signed I) (a b : Lattice I κ) :
    latPair label (rowAct w a) (rowAct w b) = latPair label a b :=
  freePair_invariant label w a.1 b.1

theorem latPair_diff (label : Cardinal.{u} → A) {x y s t : Shapes I κ}
    (hxy : x.point = y.point) (hst : s.point = t.point) :
    latPair label (diff x y hxy) (diff s t hst) =
      (weight label x s - weight label x t) - (weight label y s - weight label y t) := by
  change freePair (weight label)
    (Finsupp.single x 1 - Finsupp.single y 1) (Finsupp.single s 1 - Finsupp.single t 1) = _
  simp

set_option maxHeartbeats 1200000 in
theorem latPair_all_values [Infinite I] (hκ : κ < #I) (hinf : ℵ₀ ≤ κ)
    (label : Cardinal.{u} → A) (gap : A → Cardinal.{u})
    (hgap : ∀ a, 0 < gap a ∧ gap a ≤ κ) (hlabel : ∀ a, label (gap a) = a) (a : A) :
    ∃ v w : Lattice I κ, latPair label v w - latPair label w v = a := by
  classical
  let i : I := Classical.choice inferInstance
  let P : Set I := {i}
  have hP : #P < #I := small_singleton i
  obtain ⟨S,hS,hSP⟩ := place_card hκ.le P hP
  obtain ⟨D,hD,hDS⟩ := place_card ((hgap a).2.trans hκ.le) (P ∪ S)
    (small_union hP (hS ▸ hκ))
  have hSD : Disjoint S D := Set.disjoint_left.mpr fun _ ha hb =>
    Set.disjoint_left.mp hDS hb (Or.inr ha)
  let T := S ∪ D
  have hT : #T = κ := by
    rw [show T = S ∪ D from rfl, mk_union_of_disjoint hSD, hS, hD,
      add_eq_max hinf, max_eq_left (hgap a).2]
  have hTp : i ∉ T := fun h => h.elim (fun h => Set.disjoint_left.mp hSP h rfl)
    (fun h => Set.disjoint_left.mp hDS h (Or.inl rfl))
  have hNs : T \ S = D := by
    ext j
    constructor
    · rintro ⟨hj,hn⟩
      exact hj.resolve_left hn
    · intro hj
      exact ⟨Or.inr hj, fun h => Set.disjoint_left.mp hSD h hj⟩
  have hproper : S ⊂ T := by
    apply ssubset_union_left_iff.mpr
    intro hd
    have hND : D.Nonempty := Cardinal.mk_set_ne_zero_iff.mp (hD ▸ (hgap a).1.ne')
    obtain ⟨j,hj⟩ := hND
    exact Set.disjoint_left.mp hSD (hd hj) hj
  obtain ⟨U,hU,hUPT⟩ := place_card hκ.le (P ∪ T) (small_union hP (hT ▸ hκ))
  obtain ⟨V,hV,hVPTU⟩ := place_card hκ.le (P ∪ (T ∪ U))
    (small_union hP (small_union (hT ▸ hκ) (hU ▸ hκ)))
  let x : Shapes I κ := Shapes.make i S (fun h => Set.disjoint_left.mp hSP h rfl) hS
  let y : Shapes I κ := Shapes.make i T hTp hT
  let s : Shapes I κ := Shapes.make i U (fun h => Set.disjoint_left.mp hUPT h (Or.inl rfl)) hU
  let t : Shapes I κ := Shapes.make i V (fun h => Set.disjoint_left.mp hVPTU h (Or.inl rfl)) hV
  have hUT : Disjoint s.body y.body := Set.disjoint_left.mpr fun _ hu ht =>
    Set.disjoint_left.mp hUPT hu (Or.inr ht)
  have hVT : Disjoint t.body y.body := Set.disjoint_left.mpr fun _ hv ht =>
    Set.disjoint_left.mp hVPTU hv (Or.inr (Or.inl ht))
  have hVU : Disjoint t.body s.body := Set.disjoint_left.mpr fun _ hv hu =>
    Set.disjoint_left.mp hVPTU hv (Or.inr (Or.inr hu))
  have hsub : x.body ⊆ y.body := subset_union_left
  have hUS : Disjoint s.body x.body := hUT.mono_right hsub
  have hVS : Disjoint t.body x.body := hVT.mono_right hsub
  have nh (z : Shapes I κ) : z.body.Nonempty :=
    Cardinal.mk_set_ne_zero_iff.mp (by rw [z.card_body]; exact (aleph0_pos.trans_le hinf).ne')
  have hxy : weight label x y = a := by
    unfold weight
    rw [if_pos ⟨rfl,hproper⟩]
    change label #(T \ S : Set I) = a
    rw [hNs,hD,hlabel]
  have hyx : weight label y x = 0 := by
    unfold weight
    exact if_neg (fun h => lt_asymm hproper h.2)
  have hxs : x.point = s.point := rfl
  have hyt : y.point = t.point := rfl
  refine ⟨diff x s hxs,diff y t hyt,?_⟩
  rw [latPair_diff label hxs hyt,latPair_diff label hyt hxs,hxy,hyx,
    weight_zero_disjoint label hVS.symm (nh x), weight_zero_disjoint label hUT (nh s),
    weight_zero_disjoint label hVU.symm (nh s), weight_zero_disjoint label hUT.symm (nh y),
    weight_zero_disjoint label hVS (nh t), weight_zero_disjoint label hVU (nh t)]
  simp

noncomputable def bound (A : Type u) : Cardinal.{u} :=
  ℵ_ (Ordinal.type (WellOrderingRel : A → A → Prop))

noncomputable def cardLabel (a : A) : Cardinal.{u} :=
  ℵ_ (Ordinal.typein WellOrderingRel a)

omit [AddCommGroup A] in
theorem cardLabel_lt (a : A) : cardLabel a < bound A :=
  Cardinal.aleph.strictMono (Ordinal.typein_lt_type _ a)

omit [AddCommGroup A] in
theorem cardLabel_inj : Injective (cardLabel (A := A)) :=
  Cardinal.aleph.injective.comp (Ordinal.typein_injective WellOrderingRel)

theorem bound_inf (A : Type u) : ℵ₀ ≤ bound A := aleph0_le_aleph _

omit [AddCommGroup A] in
theorem cardLabel_pos (a : A) : 0 < cardLabel a :=
  aleph0_pos.trans_le (aleph0_le_aleph _)

end Mo373000

/-
Use marked subsets to build a permutation module with a separate augmentation
condition at each mark. The signed permutation group acts on it, and the
resulting semidirect product is perfect, centerless, and has only inner
automorphisms. Cardinal differences of properly nested subsets provide a
bilinear cocycle with every prescribed central value among its commutators.
-/

open Function Cardinal Mo373000 in
theorem OMA.solution : type_of% @OMA.S_mo_373000.main := by
  intro A _
  classical
  let κ := bound A
  let I := Set κ.out
  have hκ : κ < #I := by
    change κ < #(Set κ.out)
    rw [Cardinal.mk_set, Cardinal.mk_out]
    exact Cardinal.cantor κ
  have hκ₀ : ℵ₀ ≤ κ := bound_inf A
  let : Infinite I := Cardinal.aleph0_le_mk_iff.mp (hκ₀.trans hκ.le)
  let c : Cardinal.{0} → Additive A := Function.invFun cardLabel
  have hlabel (a : Additive A) : c (cardLabel a) = a :=
    Function.leftInverse_invFun cardLabel_inj a
  let ω : Lattice I κ →ₗ[ℤ] Lattice I κ →ₗ[ℤ] Additive A := latPair c
  let φ := latticeAction I κ
  have hω (w : Signed I) (b d : Lattice I κ) :
      ω (Twisted.actV φ w b) (Twisted.actV φ w d) = ω b d := latPair_invariant c w b d
  let G := Twisted.Extension hω
  have hvals : ∀ a : Additive A, ∃ b d, ω b d - ω d b = a :=
    latPair_all_values hκ hκ₀ c cardLabel
      (fun a => ⟨cardLabel_pos a, (cardLabel_lt a).le⟩) hlabel
  have hcenter := moduleGroup_centerless hκ hκ₀
  let : Group.IsPerfect (ModuleGroup I κ) := moduleGroup_perfect hκ
  let : Group.IsPerfect G := Twisted.perfect_of_values hω hvals
  have hi : InnerOnly G := innerOnly_of_perfect_extension
    (Twisted.project hω) (Twisted.project_surj hω)
    (Twisted.ker_eq_center hω hcenter) (moduleGroup_innerOnly hκ hκ₀)
  let e : Multiplicative (Additive A) ≃* A :=
    { toFun := fun a => a.toAdd.toMul
      invFun := fun a => Multiplicative.ofAdd (Additive.ofMul a)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨G, inferInstance, ?_, ⟨(Twisted.center_equiv hω hcenter).trans e⟩⟩
  intro ψ
  obtain ⟨g, rfl⟩ := hi ψ
  exact ⟨g, fun _ => rfl⟩
