import OMAStatements.S_mo_360058

/-!
A maximal subgroup of a finite perfect group has a nonnormal derived subgroup.
This follows by passing to the quotient and ruling out an abelian maximal
subgroup by transfer. In a DTI group it follows that the normalizer of that
derived subgroup is exactly the maximal subgroup.

Transfer to a Sylow subgroup puts a central element of prime order in its
derived subgroup. The TI condition for a maximal overgroup then rules out
a nontrivial center. A proper minimal normal subgroup must be abelian, since
otherwise it equals its own derived subgroup. If it is noncentral, its
intersections with the derived subgroups of two distinct maximal subgroups
above its centralizer give complementary factors. The resulting maximal
subgroups in the quotient by the centralizer would partition the nonidentity
elements, which counting rules out.
-/

namespace Proof_S_mo_360058

open Subgroup
open scoped IsMulCommutative

variable {G : Type} [Group G]

private def conjugate (K : Subgroup G) (g : G) : Subgroup G :=
  K.map (MulAut.conj g).toMonoidHom

private theorem mem_conjugate {K : Subgroup G} {g x : G} :
    x ∈ conjugate K g ↔ g⁻¹ * x * g ∈ K := by
  change x ∈ K.map ((MulAut.conj g : G ≃* G) : G →* G) ↔ _
  rw [map_equiv_eq_comap_symm]
  rfl

private theorem conjugate_eq_iff {K : Subgroup G} {g : G} :
    conjugate K g = K ↔ g ∈ normalizer K :=
  mem_normalizer_iff_map_conj_eq.symm

private theorem coatom_conjugate {K : Subgroup G} (hK : IsCoatom K) (g : G) :
    IsCoatom (conjugate K g) :=
  (OrderIso.isCoatom_iff (MulAut.conj g).mapSubgroup K).mpr hK

private theorem sup_eq_top_of_coatoms {A B : Subgroup G}
    (hA : IsCoatom A) (hB : IsCoatom B) (hne : A ≠ B) : A ⊔ B = ⊤ := by
  refine (hA.le_iff.mp le_sup_left).resolve_right ?_
  intro he
  have hBA : B ≤ A := he ▸ le_sup_right
  exact hne ((hB.le_iff.mp hBA).resolve_left hA.1)

private theorem perfect_image {Q : Type} [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) (hG : commutator G = ⊤) : commutator Q = ⊤ := by
  calc
    commutator Q = (commutator G).map f := by
      rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hf, commutator_def]
    _ = ⊤ := hG ▸ map_top_of_surjective f hf

private theorem perfect_hom_eq_one {A : Type*} [CommGroup A]
    (hG : commutator G = ⊤) (f : G →* A) (g : G) : f g = 1 := by
  exact Abelianization.commutator_subset_ker f (hG.symm ▸ mem_top g)

private theorem coatom_map_quotient (N : Subgroup G) [N.Normal] {M : Subgroup G}
    (hM : IsCoatom M) (hNM : N ≤ M) : IsCoatom (M.map (QuotientGroup.mk' N)) := by
  let f := QuotientGroup.mk' N
  have hf := QuotientGroup.mk'_surjective N
  have hm : (M.map f).comap f = M :=
    comap_map_eq_self (by simpa [f] using hNM)
  refine ⟨?_, fun K hK => ?_⟩
  · intro he
    change M.map f = ⊤ at he
    rw [he, comap_top] at hm
    exact hM.1 hm.symm
  · have hk : M < K.comap f := by
      rw [← hm]
      exact (comap_lt_comap_of_surjective hf).mpr hK
    exact (comap_injective hf) (hM.2 _ hk |>.trans (comap_top f).symm)

private theorem coatom_not_normal (hG : commutator G = ⊤)
    {M : Subgroup G} (hM : IsCoatom M) : ¬ M.Normal := by
  intro hn
  let := hn
  obtain ⟨g, hg⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hM.1)
  have hgM : g ∉ M := hg.2
  have hs : M ⊔ zpowers g = ⊤ := by
    refine (hM.le_iff.mp le_sup_left).resolve_right ?_
    intro he
    exact hgM (he ▸ (le_sup_right : zpowers g ≤ M ⊔ zpowers g) (mem_zpowers g))
  exact hM.1 (top_le_iff.mp (hG ▸
    Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top hs inferInstance))

private theorem coatom_normalizer (hG : commutator G = ⊤)
    {M : Subgroup G} (hM : IsCoatom M) : normalizer M = M :=
  (hM.le_iff.mp le_normalizer).resolve_left
    (fun hn => coatom_not_normal hG hM (normalizer_eq_top_iff.mp hn))

private theorem exists_prime_order [Finite G] {H : Subgroup G} (hH : H ≠ ⊥) :
    ∃ (p : ℕ) (x : H), p.Prime ∧ orderOf x = p := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt card_eq_one.mp hH)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  exact ⟨p, x, hp, hx⟩

private theorem order_subgroup_eq {H : Subgroup G} (x : H) :
    orderOf (x : G) = orderOf x :=
  orderOf_injective H.subtype Subtype.val_injective x

private theorem conjugate_card (K : Subgroup G) (g : G) :
    Nat.card (conjugate K g) = Nat.card K :=
  (Nat.card_congr ((MulAut.conj g).subgroupMap K).toEquiv).symm

private theorem eq_of_le_conjugate [Finite G] {K : Subgroup G} {g : G}
    (h : K ≤ conjugate K g) : conjugate K g = K := by
  apply SetLike.coe_injective
  exact (Set.eq_of_subset_of_ncard_le h (by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (conjugate_card K g).le)).symm

private theorem inf_conjugate_eq_bot [Finite G] {K : Subgroup G}
    (hti : OMA.S_mo_360058.IsTI K) {g : G} (hg : g ∉ normalizer K) :
    K ⊓ conjugate K g = ⊥ := by
  rcases hti g with he | he
  · exact he
  · change K ⊓ conjugate K g = K at he
    have hle : K ≤ conjugate K g := he.symm.trans_le inf_le_right
    exact (hg (conjugate_eq_iff.mp (eq_of_le_conjugate hle))).elim

/-- Transfer from an abelian self-normalizing TI subgroup sends its elements to
their index-th powers. The coset action shows that the index is prime to the order
of each element of prime order. -/
private theorem no_commutative_ti [Finite G] (hG : commutator G = ⊤)
    (H : Subgroup G) [IsMulCommutative H] (hH : H ≠ ⊥)
    (hnorm : normalizer H = H) (hti : OMA.S_mo_360058.IsTI H) : False := by
  classical
  obtain ⟨p, x, hp, hx⟩ := exists_prime_order hH
  let : Fact p.Prime := ⟨hp⟩
  have ox : orderOf (x : G) = p := (order_subgroup_eq x).trans hx
  have xne : (x : G) ≠ 1 := by
    intro he
    exact hp.ne_one (by simpa [he] using ox.symm)
  have control (g : G) (y : G) (hy : y ∈ H) (hy' : y ≠ 1)
      (hgy : g⁻¹ * y * g ∈ H) : g ∈ H := by
    by_contra h
    have hn : g ∉ normalizer H := by rwa [hnorm]
    have hi := inf_conjugate_eq_bot hti hn
    have : y ∈ H ⊓ conjugate H g := ⟨hy, mem_conjugate.mpr hgy⟩
    exact hy' (mem_bot.mp (hi ▸ this))
  have hkey (k : ℕ) (g : G) (hg : g⁻¹ * (x : G) ^ k * g ∈ H) :
      g⁻¹ * (x : G) ^ k * g = (x : G) ^ k := by
    by_cases he : (x : G) ^ k = 1
    · simp [he]
    · have gh := control g ((x : G) ^ k) (H.pow_mem x.2 k) he hg
      have hc : g * (x : G) ^ k = (x : G) ^ k * g :=
        congrArg Subtype.val (mul_comm' (⟨g, gh⟩ : H) (x ^ k))
      calc
        g⁻¹ * (x : G) ^ k * g = g⁻¹ * ((x : G) ^ k * g) := mul_assoc ..
        _ = (x : G) ^ k := by rw [← hc, inv_mul_cancel_left]
  have ht := MonoidHom.transfer_eq_pow (MonoidHom.id H) (x : G) hkey
  rw [perfect_hom_eq_one hG] at ht
  have hpd : p ∣ H.index := by
    rw [← ox, orderOf_dvd_iff_pow_eq_one]
    exact (congrArg Subtype.val ht).symm
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let f : Function.End (G ⧸ H) := MulAction.toEndHom (x : G)
  have hfp : f ^ p ^ 1 = 1 := by
    have hxpow : (x : G) ^ p = 1 := by rw [← ox, pow_orderOf_eq_one]
    rw [pow_one, ← map_pow, hxpow, map_one]
  have hfix : ∀ q : G ⧸ H, q ∈ Function.fixedPoints f ↔ q = (1 : G) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change ((↑((x : G) * g) : G ⧸ H) = ↑g) ↔ (↑g : G ⧸ H) = ↑(1 : G)
    rw [eq_comm (a := (↑((x : G) * g) : G ⧸ H)), QuotientGroup.eq,
      QuotientGroup.eq]
    simp only [← mul_assoc, mul_one, inv_mem_iff]
    exact ⟨control g x x.2 xne, fun hg => H.mul_mem (H.mul_mem (H.inv_mem hg) x.2) hg⟩
  have : Subsingleton (Function.fixedPoints f) :=
    ⟨fun a b => Subtype.ext ((hfix a).mp a.2 |>.trans ((hfix b).mp b.2).symm)⟩
  have : Nonempty (Function.fixedPoints f) := ⟨⟨_, (hfix _).mpr rfl⟩⟩
  have hc := Equiv.Perm.card_fixedPoints_modEq hfp
  simp only [← Nat.card_eq_fintype_card] at hc
  rw [Nat.card_unique (α := ↥(Function.fixedPoints f)), ← index_eq_card] at hc
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
    (hc.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpd)))

private theorem no_abelian_coatom [Finite G] (hG : commutator G = ⊤)
    {M : Subgroup G} (hM : IsCoatom M) (hcomm : IsMulCommutative M) : False := by
  let Z := center G
  have hzM : Z ≤ M := by
    by_contra h
    have hs : Z ⊔ M = ⊤ := (hM.le_iff.mp le_sup_right).resolve_right
      (fun he => h (he ▸ le_sup_left))
    have ht : Z = ⊤ := top_le_iff.mp (hG ▸
      Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top hs hcomm)
    have : IsMulCommutative G := (commutator_eq_bot_iff G).mp
      ((commutator_eq_bot_iff_center_eq_top G).mpr ht)
    rw [commutator_eq_bot] at hG
    exact hM.1 (top_le_iff.mp (hG ▸ bot_le))
  let f := QuotientGroup.mk' Z
  let T := M.map f
  have hf := QuotientGroup.mk'_surjective Z
  have ht := coatom_map_quotient Z hM hzM
  have hQ := perfect_image f hf hG
  have : IsMulCommutative T := Function.Surjective.mul_comm
    (f := f.subgroupMap M) (f.subgroupMap_surjective M) hcomm
  have hn : T ≠ ⊥ := fun he => coatom_not_normal hQ ht
    (show T.Normal by rw [he]; infer_instance)
  have htcomap : T.comap f = M := comap_map_eq_self (by simpa [f] using hzM)
  refine no_commutative_ti hQ T hn (coatom_normalizer hQ ht) (fun q => ?_)
  obtain ⟨g, rfl⟩ := hf q
  by_cases hg : g ∈ M
  · right
    change T ⊓ conjugate T (f g) = T
    rw [conjugate_eq_iff.mpr (coatom_normalizer hQ ht ▸ mem_map_of_mem f hg), inf_idem]
  · left
    apply eq_bot_iff.mpr
    intro q hq
    obtain ⟨x, rfl⟩ := hf q
    have hx : x ∈ M := htcomap ▸ hq.1
    have hx' : x ∈ conjugate M g := by
      rw [mem_conjugate]
      have hh : (f g)⁻¹ * f x * f g ∈ T := mem_conjugate.mp hq.2
      rw [← map_inv, ← map_mul, ← map_mul] at hh
      exact htcomap ▸ hh
    have hxZ : x ∈ Z := by
      have hm' := coatom_conjugate hM g
      have hne : M ≠ conjugate M g :=
        fun he => hg (coatom_normalizer hG hM ▸ conjugate_eq_iff.mp he.symm)
      have hs := sup_eq_top_of_coatoms hM hm' hne
      have hmcomm : M ≤ centralizer ({x} : Set G) := by
        let := hcomm
        intro y hy
        exact mem_centralizer_iff.mpr (fun z hz => by
          rw [Set.mem_singleton_iff.mp hz]
          exact congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : M) ⟨y, hy⟩))
      have hmcomm' : conjugate M g ≤ centralizer ({x} : Set G) := by
        intro y hy
        rw [mem_centralizer_iff]
        intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        apply (MulAut.conj g⁻¹).injective
        simp only [map_mul, MulAut.conj_apply, inv_inv]
        let := hcomm
        exact congrArg Subtype.val (mul_comm'
          (⟨_, mem_conjugate.mp hx'⟩ : M) ⟨_, mem_conjugate.mp hy⟩)
      have hcentral : (⊤ : Subgroup G) ≤ centralizer ({x} : Set G) :=
        hs ▸ sup_le hmcomm hmcomm'
      exact mem_center_iff.mpr (fun y =>
        mem_centralizer_iff.mp (hcentral (mem_top y)) x (Set.mem_singleton x) |>.symm)
    exact mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hxZ)


private theorem coatom_derived_normalizer [Finite G] (hG : commutator G = ⊤)
    {M : Subgroup G} (hM : IsCoatom M) :
    normalizer (⁅M, M⁆ : Subgroup G) = M := by
  refine (hM.le_iff.mp (normalizer_commutator_ge_left M M)).resolve_left ?_
  intro he
  let D := (⁅M, M⁆ : Subgroup G)
  let : D.Normal := normalizer_eq_top_iff.mp he
  let f := QuotientGroup.mk' D
  have hm := coatom_map_quotient D hM (commutator_le_self M)
  have hQ := perfect_image f (QuotientGroup.mk'_surjective D) hG
  refine no_abelian_coatom hQ hm (commutator_self_eq_bot_iff.mp ?_)
  rw [← map_commutator]
  exact le_antisymm (fun x ⟨y, hy, heq⟩ => mem_bot.mpr
    (heq ▸ (QuotientGroup.eq_one_iff y).mpr hy)) bot_le

private theorem ti_derived (h : OMA.S_mo_360058.IsDTI G) (M : Subgroup G) :
    OMA.S_mo_360058.IsTI (⁅M, M⁆ : Subgroup G) := by
  simpa only [map_subtype_commutator] using h M

private theorem no_center [Finite G] [Nontrivial G] (hG : commutator G = ⊤)
    (hDTI : OMA.S_mo_360058.IsDTI G) : center G = ⊥ := by
  classical
  by_contra hn
  obtain ⟨p, z, hp, hz⟩ := exists_prime_order hn
  let : Fact p.Prime := ⟨hp⟩
  have oz : orderOf (z : G) = p := (order_subgroup_eq z).trans hz
  have hzne : (z : G) ≠ 1 := by
    intro he
    exact hp.ne_one (by simpa [he] using oz.symm)
  have zp : IsPGroup p (zpowers (z : G)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, oz, pow_one])
  obtain ⟨P, hP⟩ := zp.exists_le_sylow
  let zP : (P : Subgroup G) := ⟨z, hP (mem_zpowers _)⟩
  have hc (k : ℕ) (g : G) :
      g⁻¹ * (z : G) ^ k * g = (z : G) ^ k := by
    have hk : (z : G) ^ k ∈ center G := (center G).pow_mem z.2 k
    rw [mul_assoc, ← mem_center_iff.mp hk g, inv_mul_cancel_left]
  have hzD : (z : G) ∈ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
    have hzpow : (zP : G) ^ p = 1 := by
      change (z : G) ^ p = 1
      rw [← oz, pow_orderOf_eq_one]
    have ht := MonoidHom.transfer_eq_pow
      (Abelianization.of : (P : Subgroup G) →* Abelianization (P : Subgroup G))
      (z : G) (fun k g _ => hc k g)
    rw [perfect_hom_eq_one hG] at ht
    let w := Abelianization.of zP
    have hw : w ^ (P : Subgroup G).index = 1 := by
      rw [← map_pow]
      exact ht.symm
    have hwp : w ^ p = 1 := by
      rw [← map_pow]
      have hzPp : zP ^ p = 1 := Subtype.ext hzpow
      rw [hzPp, map_one]
    have hw1 : w = 1 := orderOf_eq_one_iff.mp <| Nat.eq_one_of_dvd_coprimes
      (hp.coprime_iff_not_dvd.mpr P.not_dvd_index)
      (orderOf_dvd_iff_pow_eq_one.mpr hwp) (orderOf_dvd_iff_pow_eq_one.mpr hw)
    rw [← map_subtype_commutator]
    refine ⟨zP, ?_, rfl⟩
    rw [← Abelianization.ker_of]
    exact MonoidHom.mem_ker.mpr hw1
  have hPtop : (P : Subgroup G) ≠ ⊤ := by
    intro he
    have : Group.IsNilpotent (P : Subgroup G) := P.isPGroup'.isNilpotent
    have : Group.IsSolvable G := Group.isSolvable_of_surjective
      (f := (P : Subgroup G).subtype) (fun x => ⟨⟨x, he ▸ mem_top x⟩, rfl⟩)
    exact (ne_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial G)) hG
  obtain ⟨M, hm, hPM⟩ := (IsCoatomic.eq_top_or_exists_le_coatom
    (P : Subgroup G)).resolve_left hPtop
  have hD := coatom_derived_normalizer hG hm
  obtain ⟨g, hg⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hm.1)
  have hzM : (z : G) ∈ ⁅M, M⁆ := commutator_mono hPM hPM hzD
  have hzConj : (z : G) ∈ conjugate (⁅M, M⁆ : Subgroup G) g :=
    mem_conjugate.mpr (by rw [← pow_one (z : G), hc 1 g, pow_one]; exact hzM)
  have hi := inf_conjugate_eq_bot (ti_derived hDTI M) (show g ∉ normalizer
      (⁅M, M⁆ : Subgroup G) by rw [hD]; exact hg.2)
  exact hzne (mem_bot.mp (hi ▸ (show (z : G) ∈ ⁅M, M⁆ ⊓
    conjugate (⁅M, M⁆ : Subgroup G) g from ⟨hzM, hzConj⟩)))

private theorem card_sup_mul_card_inf {A B : Subgroup G} [IsMulCommutative G] :
    Nat.card (A ⊔ B : Subgroup G) * Nat.card (A ⊓ B : Subgroup G) =
      Nat.card A * Nat.card B := by
  have hc {U V : Subgroup G} (hUV : U ≤ V) :
      Nat.card U * U.relIndex V = Nat.card V := by
    rw [← Nat.card_congr (subgroupOfEquivOfLe hUV).toEquiv]
    exact (U.subgroupOf V).card_mul_index
  rw [← hc (show B ≤ A ⊔ B from le_sup_right), relIndex_sup_right,
    ← inf_relIndex_left, ← hc (show A ⊓ B ≤ A from inf_le_left)]
  ac_rfl

private theorem min_normal_abelian [Finite G] (hG : commutator G = ⊤)
    (hDTI : OMA.S_mo_360058.IsDTI G) {N : Subgroup G} [N.Normal]
    (hn : N ≠ ⊥) (hnt : N ≠ ⊤)
    (hmin : ∀ U : Subgroup G, U.Normal → U ≤ N → U = ⊥ ∨ U = N) :
    IsMulCommutative N := by
  let D := (⁅N, N⁆ : Subgroup G)
  have hDN : D ≤ N := commutator_le_self N
  have hnorm : D.Normal := by
    apply normal_iff_map_conj_eq.mpr
    intro g
    change D.map (MulAut.conj g).toMonoidHom = D
    simp [D, map_commutator, Normal.map_conj_eq N g]
  rcases hmin D hnorm hDN with he | he
  · exact commutator_self_eq_bot_iff.mp he
  · exfalso
    obtain ⟨M, hm, hNM⟩ := (IsCoatomic.eq_top_or_exists_le_coatom N).resolve_left hnt
    have hND : N ≤ ⁅M, M⁆ := he ▸ commutator_mono hNM hNM
    obtain ⟨x, hx, hxne⟩ : ∃ x : G, x ∈ N ∧ x ≠ 1 := by
      have := (nontrivial_iff_ne_bot N).mpr hn
      obtain ⟨y, hy⟩ := exists_ne (1 : N)
      exact ⟨y, y.2, fun h => hy (Subtype.ext h)⟩
    obtain ⟨g, hg⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hm.1)
    have hi := inf_conjugate_eq_bot (ti_derived hDTI M) (g := g)
      (by rw [coatom_derived_normalizer hG hm]; exact hg.2)
    have hx' : g⁻¹ * x * g ∈ N := by
      simpa only [inv_inv] using (inferInstance : N.Normal).conj_mem x hx g⁻¹
    have hxi : x ∈ ⁅M, M⁆ ⊓ conjugate (⁅M, M⁆ : Subgroup G) g :=
      ⟨hND hx, mem_conjugate.mpr (hND hx')⟩
    exact hxne (mem_bot.mp (hi ▸ hxi))

private theorem conjugate_mul (A : Subgroup G) (g h : G) :
    conjugate (conjugate A h) g = conjugate A (g * h) := by
  ext x
  simp only [mem_conjugate, mul_inv_rev]
  group

private theorem conjugate_one (A : Subgroup G) : conjugate A 1 = A := by
  ext x
  simp [mem_conjugate]

private theorem coatom_ne_bot (hG : commutator G = ⊤) {A : Subgroup G}
    (hA : IsCoatom A) : A ≠ ⊥ := by
  intro he
  exact coatom_not_normal hG hA (show A.Normal by rw [he]; infer_instance)

private noncomputable def conjugateElement (A : Subgroup G)
    (u : (G ⧸ A) × {x : A // x ≠ 1}) : {x : G // x ≠ 1} :=
  ⟨MulAut.conj u.1.out u.2.1, fun h => u.2.2 <| Subtype.ext <|
    (MulAut.conj u.1.out).injective (h.trans (map_one _).symm)⟩

private theorem conjugateElement_mem (A : Subgroup G) (u : (G ⧸ A) × {x : A // x ≠ 1}) :
    (conjugateElement A u).1 ∈ conjugate A u.1.out :=
  mem_map_of_mem _ u.2.1.2

private theorem conjugateElement_eq_conjugate
    (hdisj : ∀ A B : Subgroup G, IsCoatom A → IsCoatom B → A ≠ B → A ⊓ B = ⊥)
    {A B : Subgroup G} (hA : IsCoatom A) (hB : IsCoatom B)
    {u : (G ⧸ A) × {x : A // x ≠ 1}}
    {v : (G ⧸ B) × {x : B // x ≠ 1}}
    (he : conjugateElement A u = conjugateElement B v) :
    conjugate A u.1.out = conjugate B v.1.out := by
  by_contra hn
  have hi := hdisj _ _ (coatom_conjugate hA _) (coatom_conjugate hB _) hn
  have hmem : (conjugateElement A u).1 ∈
      conjugate A u.1.out ⊓ conjugate B v.1.out :=
    ⟨conjugateElement_mem A u, he.symm ▸ conjugateElement_mem B v⟩
  exact (conjugateElement A u).2 (mem_bot.mp (hi ▸ hmem))

private theorem conjugateElement_injective (hG : commutator G = ⊤)
    (hdisj : ∀ A B : Subgroup G, IsCoatom A → IsCoatom B → A ≠ B → A ⊓ B = ⊥)
    {A : Subgroup G} (hA : IsCoatom A) : Function.Injective (conjugateElement A) := by
  intro u v he
  have hc := conjugateElement_eq_conjugate hdisj hA hA he
  have hc' : conjugate A (u.1.out⁻¹ * v.1.out) = A := by
    rw [← conjugate_mul, ← hc, conjugate_mul, inv_mul_cancel, conjugate_one]
  have hm := conjugate_eq_iff.mp hc'
  rw [coatom_normalizer hG hA] at hm
  have hq' : (↑u.1.out : G ⧸ A) = ↑v.1.out := QuotientGroup.eq.mpr hm
  have hq : u.1 = v.1 := by simpa only [QuotientGroup.out_eq'] using hq'
  refine Prod.ext hq (Subtype.ext (Subtype.ext ?_))
  apply (MulAut.conj u.1.out).injective
  change (conjugateElement A u).1 = (MulAut.conj u.1.out) v.2.1
  rw [hq]
  rw [conjugateElement] at he
  exact congrArg Subtype.val he

private theorem card_nonidentity {K : Type} [One K] [Finite K] :
    Nat.card {x : K // x ≠ 1} = Nat.card K - 1 := by
  change Nat.card ↥(({1} : Set K)ᶜ) = Nat.card K - 1
  rw [Nat.card_coe_set_eq, Set.compl_eq_univ_sdiff,
    Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Set.ncard_singleton]

private theorem card_conjugateElement_domain [Finite G] (A : Subgroup G) :
    Nat.card ((G ⧸ A) × {x : A // x ≠ 1}) + A.index = Nat.card G := by
  rw [Nat.card_prod, ← index_eq_card, card_nonidentity, Nat.mul_sub_left_distrib,
    Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ Nat.card_pos),
    index_mul_card]

/-- Each conjugacy class of maximal subgroups with pairwise trivial
intersections accounts for at least half the elements. A single class
leaves some nonidentity elements uncovered. -/
private theorem no_maximal_partition [Finite G] [Nontrivial G]
    (hG : commutator G = ⊤)
    (hdisj : ∀ A B : Subgroup G, IsCoatom A → IsCoatom B → A ≠ B → A ⊓ B = ⊥) :
    False := by
  classical
  obtain ⟨A, hA⟩ := IsCoatomic.exists_coatom (Subgroup G)
  have ha := card_conjugateElement_domain A
  have haidx : 1 < A.index := one_lt_index_of_ne_top hA.1
  have hproper : ¬ Function.Surjective (conjugateElement A) := by
    intro surj
    have hl := Nat.card_le_card_of_surjective _ surj
    rw [card_nonidentity] at hl
    omega
  obtain ⟨x, hx⟩ := not_forall.mp hproper
  have hcyc : zpowers x.1 ≠ ⊤ := by
    intro hc
    have : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x.1, hc⟩
    have : IsMulCommutative G := IsCyclic.isMulCommutative
    rw [commutator_eq_bot] at hG
    exact x.2 (mem_bot.mp (hG.symm ▸ mem_top x.1))
  obtain ⟨B, hB, hxB⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left hcyc
  have hBclass (g : G) : B ≠ conjugate A g := by
    intro he
    let q : G ⧸ A := g
    obtain ⟨a, haout⟩ := QuotientGroup.mk_out_eq_mul (s := A) g
    have heq : conjugate A q.out = conjugate A g := by
      change conjugate A (Quotient.out (↑g : G ⧸ A)) = _
      rw [haout, ← conjugate_mul, conjugate_eq_iff.mpr (le_normalizer a.2)]
    have hxm : x.1 ∈ conjugate A q.out :=
      heq.symm ▸ he ▸ hxB (mem_zpowers _)
    obtain ⟨b, hb, hbx⟩ := hxm
    have hb1 : (⟨b, hb⟩ : A) ≠ 1 := by
      intro hh
      have hb1' : b = 1 := congrArg Subtype.val hh
      exact x.2 (hbx.symm.trans (by simp [hb1']))
    apply hx
    exact ⟨(q, ⟨⟨b, hb⟩, hb1⟩), Subtype.ext hbx⟩
  have hinj : Function.Injective (Sum.elim (conjugateElement A) (conjugateElement B)) := by
    intro u v he
    cases u with
    | inl u =>
      cases v with
      | inl v => exact congrArg Sum.inl (conjugateElement_injective hG hdisj hA he)
      | inr v =>
        have hc := conjugateElement_eq_conjugate hdisj hA hB he
        have hbc : conjugate A (v.1.out⁻¹ * u.1.out) = B := by
          rw [← conjugate_mul, hc, conjugate_mul, inv_mul_cancel, conjugate_one]
        exact (hBclass _ hbc.symm).elim
    | inr u =>
      cases v with
      | inl v =>
        have hc := conjugateElement_eq_conjugate hdisj hA hB he.symm
        have hbc : conjugate A (u.1.out⁻¹ * v.1.out) = B := by
          rw [← conjugate_mul, hc, conjugate_mul, inv_mul_cancel, conjugate_one]
        exact (hBclass _ hbc.symm).elim
      | inr v => exact congrArg Sum.inr (conjugateElement_injective hG hdisj hB he)
  have hh := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_sum, card_nonidentity] at hh
  have hb := card_conjugateElement_domain B
  have hlarge (M : Subgroup G) (hM : IsCoatom M) :
      M.index ≤ Nat.card ((G ⧸ M) × {x : M // x ≠ 1}) := by
    have : Nontrivial M := (nontrivial_iff_ne_bot M).mpr (coatom_ne_bot hG hM)
    let : Fintype M := Fintype.ofFinite M
    have hc : 1 < Nat.card M := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    rw [Nat.card_prod, ← index_eq_card, card_nonidentity]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hla := hlarge A hA
  have hlb := hlarge B hB
  have hn : 0 < Nat.card G := Nat.card_pos
  omega

/-- For two subgroups of an abelian subgroup, the usual product formula
applies to their join and intersection. -/
private theorem card_sup_inf_of_le {N A B : Subgroup G} [IsMulCommutative N]
    (hA : A ≤ N) (hB : B ≤ N) :
    Nat.card (A ⊔ B : Subgroup G) * Nat.card (A ⊓ B : Subgroup G) =
      Nat.card A * Nat.card B := by
  have hc (U : Subgroup G) (hU : U ≤ N) : Nat.card (U.subgroupOf N) = Nat.card U :=
    Nat.card_congr (subgroupOfEquivOfLe hU).toEquiv
  have hi : (A ⊓ B).subgroupOf N = A.subgroupOf N ⊓ B.subgroupOf N := rfl
  have hs : (A ⊔ B).subgroupOf N = A.subgroupOf N ⊔ B.subgroupOf N :=
    subgroupOf_sup hA hB
  simpa only [← hs, ← hi, hc _ (sup_le hA hB), hc _ (inf_le_left.trans hA), hc _ hA, hc _ hB]
    using (card_sup_mul_card_inf (A := A.subgroupOf N) (B := B.subgroupOf N))

/-- A noncentral abelian minimal normal subgroup would force any two distinct
maximal subgroups above its centralizer to intersect in the centralizer. -/
private theorem min_normal_le_center [Finite G] (hG : commutator G = ⊤)
    (hDTI : OMA.S_mo_360058.IsDTI G) {N : Subgroup G} [N.Normal] [IsMulCommutative N]
    (hmin : ∀ U : Subgroup G, U.Normal → U ≤ N → U = ⊥ ∨ U = N) :
    N ≤ center G := by
  classical
  by_contra hn
  let C : Subgroup G := centralizer N
  have hCtop : C ≠ ⊤ := by
    intro he
    apply hn
    rw [← commutator_top_left_eq_bot_iff_le_center, commutator_eq_bot_iff_le_centralizer, ← he]
  have hnC : N ≤ C := by
    rw [← commutator_eq_bot_iff_le_centralizer]
    exact commutator_self_eq_bot_iff.mpr inferInstance
  let D (M : Subgroup G) : Subgroup G := ⁅M, M⁆ ⊓ N
  have comm_le_D {M : Subgroup G} (hCM : C ≤ M) : ⁅M, N⁆ ≤ D M :=
    le_inf (commutator_mono le_rfl (hnC.trans hCM)) (commutator_le_right M N)
  have D_ne_bot {M : Subgroup G} (hM : IsCoatom M) (hCM : C ≤ M) : D M ≠ ⊥ := by
    intro he
    have hmC : M ≤ C := commutator_eq_bot_iff_le_centralizer.mp
      (eq_bot_iff.mpr (he ▸ comm_le_D hCM))
    have hMC : M = C := le_antisymm hmC hCM
    exact coatom_not_normal hG hM (show M.Normal by rw [hMC]; infer_instance)
  have D_le (M : Subgroup G) : D M ≤ N := inf_le_right
  have D_sup {M L : Subgroup G} (hM : IsCoatom M) (hL : IsCoatom L)
      (hCM : C ≤ M) (hCL : C ≤ L) (hne : M ≠ L) : D M ⊔ D L = N := by
    let U := D M ⊔ D L
    have hUN : U ≤ N := sup_le (D_le M) (D_le L)
    have hmU : M ≤ normalizer U := le_normalizer_iff_commutator_le_right.mpr
      ((commutator_mono le_rfl hUN).trans ((comm_le_D hCM).trans le_sup_left))
    have hlU : L ≤ normalizer U := le_normalizer_iff_commutator_le_right.mpr
      ((commutator_mono le_rfl hUN).trans ((comm_le_D hCL).trans le_sup_right))
    have hUnormal : U.Normal := normalizer_eq_top_iff.mp (top_le_iff.mp
      (sup_eq_top_of_coatoms hM hL hne ▸ sup_le hmU hlU))
    exact (hmin U hUnormal hUN).resolve_left
      (fun he => D_ne_bot hM hCM (eq_bot_iff.mpr (he ▸ (le_sup_left : D M ≤ U))))
  have D_conj (M : Subgroup G) (g : G) : D (conjugate M g) = conjugate (D M) g := by
    unfold D conjugate
    have hN : N.map (MulAut.conj g).toMonoidHom = N := Normal.map_conj_eq N g
    rw [map_inf _ _ _ (MulAut.conj g).injective, map_commutator, hN]
  have D_card_square {M : Subgroup G} (hM : IsCoatom M) (hCM : C ≤ M) :
      Nat.card (D M) * Nat.card (D M) = Nat.card N := by
    obtain ⟨g, hg⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hM.1)
    have hm' := coatom_conjugate hM g
    have hne : M ≠ conjugate M g :=
      fun he => hg.2 (coatom_normalizer hG hM ▸ conjugate_eq_iff.mp he.symm)
    have hCM' : C ≤ conjugate M g := by
      have hh := map_mono (f := (MulAut.conj g).toMonoidHom) hCM
      have hc : C.map (MulAut.conj g).toMonoidHom = C := Normal.map_conj_eq C g
      rwa [hc] at hh
    have hD := inf_conjugate_eq_bot (ti_derived hDTI M) (g := g)
      (by rw [coatom_derived_normalizer hG hM]; exact hg.2)
    have hi : D M ⊓ D (conjugate M g) = ⊥ := by
      apply eq_bot_iff.mpr
      refine le_trans (show D M ⊓ D (conjugate M g) ≤ ⁅M, M⁆ ⊓
        conjugate (⁅M, M⁆ : Subgroup G) g from ?_) hD.le
      refine inf_le_inf inf_le_left ?_
      rw [D_conj]
      exact map_mono inf_le_left
    have hc := card_sup_inf_of_le (D_le M) (D_le (conjugate M g))
    rw [D_sup hM hm' hCM hCM' hne, hi, card_eq_one.mpr rfl, mul_one,
      D_conj, conjugate_card] at hc
    exact hc.symm
  have inf_le_C {M L : Subgroup G} (hM : IsCoatom M) (hL : IsCoatom L)
      (hCM : C ≤ M) (hCL : C ≤ L) (hne : M ≠ L) : M ⊓ L ≤ C := by
    have hm := D_card_square hM hCM
    have hl := D_card_square hL hCL
    have heq : Nat.card (D M) = Nat.card (D L) := by
      exact (mul_self_inj (Nat.zero_le _) (Nat.zero_le _)).mp (hm.trans hl.symm)
    have hc := card_sup_inf_of_le (D_le M) (D_le L)
    rw [D_sup hM hL hCM hCL hne, ← heq, hm] at hc
    have hiCard : Nat.card (D M ⊓ D L : Subgroup G) = 1 := by
      apply Nat.eq_of_mul_eq_mul_left (n := Nat.card N) Nat.card_pos
      simpa only [mul_one] using hc
    have hi := card_eq_one.mp hiCard
    apply commutator_eq_bot_iff_le_centralizer.mp
    apply eq_bot_iff.mpr
    exact le_trans (le_inf
      ((commutator_mono inf_le_left le_rfl).trans (comm_le_D hCM))
      ((commutator_mono inf_le_right le_rfl).trans (comm_le_D hCL))) hi.le
  let f := QuotientGroup.mk' C
  have hf := QuotientGroup.mk'_surjective C
  have hQ : commutator (G ⧸ C) = ⊤ := perfect_image f hf hG
  have : Nontrivial (G ⧸ C) := by
    obtain ⟨g, hg⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hCtop)
    exact ⟨⟨f g, 1, fun he => hg.2 ((QuotientGroup.eq_one_iff g).mp he)⟩⟩
  apply no_maximal_partition hQ
  intro A B hA hB hab
  have ha := isCoatom_comap_of_surjective hf hA
  have hb := isCoatom_comap_of_surjective hf hB
  have ck : f.ker = C := QuotientGroup.ker_mk' C
  have hCa := A.ker_le_comap f
  have hCb := B.ker_le_comap f
  rw [ck] at hCa hCb
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨g, rfl⟩ := hf x
  have hg : g ∈ C := inf_le_C ha hb hCa hCb
    (fun he => hab ((comap_injective hf) he)) hx
  exact mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr hg)

theorem perfect_dti_simple [Finite G] [Nontrivial G] (hG : commutator G = ⊤)
    (hDTI : OMA.S_mo_360058.IsDTI G) : IsSimpleGroup G := by
  classical
  refine (isSimpleGroup_iff G).mpr ⟨inferInstance, fun H hH => ?_⟩
  by_contra! hb
  let s : Set (Subgroup G) := {K | K.Normal ∧ K ≠ ⊥ ∧ K ≤ H}
  obtain ⟨N, hN⟩ := WellFoundedLT.exists_minimal inferInstance s ⟨H, hH, hb.1, le_rfl⟩
  have hn := hN.1.2.1
  have hnH := hN.1.2.2
  have : N.Normal := hN.1.1
  have hnt : N ≠ ⊤ := fun he => hb.2 (top_le_iff.mp (he ▸ hnH))
  have hmin (U : Subgroup G) (hU : U.Normal) (hUN : U ≤ N) : U = ⊥ ∨ U = N := by
    by_cases hu : U = ⊥
    · exact Or.inl hu
    · exact Or.inr (le_antisymm hUN (hN.2 ⟨hU, hu, hUN.trans hnH⟩ hUN))
  have : IsMulCommutative N := min_normal_abelian hG hDTI hn hnt hmin
  exact hn (eq_bot_iff.mpr
    ((min_normal_le_center hG hDTI hmin).trans (no_center hG hDTI).le))

end Proof_S_mo_360058

theorem OMA.solution : type_of% @OMA.S_mo_360058.main := by
  intro G _ _ hG hperfect hDTI
  let := hG
  exact Proof_S_mo_360058.perfect_dti_simple hperfect hDTI
