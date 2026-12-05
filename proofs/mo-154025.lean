import OMAStatements.S_mo_154025

/-!
# Frankl's conjecture for finite subgroup lattices

Abdollahi, Woodroofe, and Zaimi proved the result in Theorem 1.2 of
*Frankl's Conjecture for Subgroup Lattices*, doi:10.37236/6248.
Here the counting argument uses the Frattini subgroup and Schur–Zassenhaus.

Fix a prime p. Within each subgroup, assign every nonidentity p-element a pair
consisting of a p-element and a proper subgroup that generates with it.
An element outside the Frattini subgroup has such a subgroup. The remaining
elements are assigned distinct elements that have two choices, so their pairs
can use the second choice. The join recovers the original subgroup from the
pair. Summing the resulting injection over all subgroups and averaging over
the p-elements gives the bound.
-/

namespace OMAProof_S_mo_154025

open Subgroup
open scoped IsMulCommutative

variable {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

private def PElement (p : ℕ) {G : Type} [Group G] (x : G) : Prop :=
  x ≠ 1 ∧ ∃ k : ℕ, orderOf x = p ^ k

omit [Finite G] [Fact p.Prime] in
private theorem pelement_subtype (H : Subgroup G) (x : H) :
    PElement p (x : G) ↔ PElement p x := by
  unfold PElement
  rw [show orderOf (x : G) = orderOf x from orderOf_injective H.subtype H.subtype_injective x]
  simp

omit [Finite G] [Fact p.Prime] in
private theorem pgroup_zpowers {x : G} (hx : PElement p x) : IsPGroup p (zpowers x) := by
  obtain ⟨k, hk⟩ := hx.2
  apply IsPGroup.of_card (n := k)
  rwa [Nat.card_zpowers]

omit [Finite G] in
private theorem pelement_of_mem {P : Subgroup G} (hP : IsPGroup p P) {x : G}
    (hx : x ∈ P) (hne : x ≠ 1) : PElement p x := by
  apply (pelement_subtype P ⟨x, hx⟩).mpr
  exact ⟨fun h => hne (congrArg Subtype.val h), IsPGroup.iff_orderOf.mp hP ⟨x, hx⟩⟩

private def Partner (x : G) (K : Subgroup G) : Prop :=
  K ⊔ zpowers x = ⊤ ∧ x ∉ K

omit [Finite G] in
private theorem partner_of_coatom {x : G} {K : Subgroup G} (hK : IsCoatom K)
    (hx : x ∉ K) : Partner x K := by
  refine ⟨hK.2 _ (lt_of_le_of_ne le_sup_left ?_), hx⟩
  intro e
  exact hx (zpowers_le.mp (e.symm ▸ le_sup_right))

private theorem partner_exists_iff {x : G} :
    (∃ K : Subgroup G, Partner x K) ↔ x ∉ frattini G := by
  constructor
  · rintro ⟨K, hK, hx⟩ h
    have htop : K ⊔ frattini G = ⊤ :=
      top_unique (hK ▸ sup_le_sup_left (zpowers_le.mpr h) K)
    exact hx (frattini_nongenerating htop ▸ mem_top x)
  · intro hx
    have h : ¬ ∀ (K : Subgroup G), IsCoatom K → x ∈ K := by
      simpa [frattini, Order.radical, Subgroup.mem_iInf] using hx
    push Not at h
    obtain ⟨K, hK, hnot⟩ := h
    exact ⟨K, partner_of_coatom hK hnot⟩

omit [Finite G] in
/-- Conjugation by the element preserves its unique partner, so the partner is normal. -/
private theorem unique_partner_coatom_normal {x : G} {K : Subgroup G}
    (hK : Partner x K) (hu : ∀ L, Partner x L → L = K) :
    IsCoatom K ∧ K.Normal := by
  have hne : K ≠ ⊤ := fun e => hK.2 (e ▸ mem_top x)
  have hcoat : IsCoatom K := by
    refine ⟨hne, fun L hKL => ?_⟩
    have hjoin : L ⊔ zpowers x = ⊤ := top_unique (hK.1 ▸ sup_le_sup_right hKL.le _)
    by_contra hL
    have hxL : x ∉ L := fun hx => hL ((sup_eq_left.mpr (zpowers_le.mpr hx)).symm.trans hjoin)
    exact hKL.ne (hu L ⟨hjoin, hxL⟩).symm
  let e := MulAut.conj x
  have he : e x = x := by simp [e, MulAut.conj_apply, mul_assoc]
  have heK : Partner x (K.map e.toMonoidHom) := by
    constructor
    · rw [← show e.toMonoidHom x = x from he, ← MonoidHom.map_zpowers e.toMonoidHom x, ← Subgroup.map_sup, hK.1,
        Subgroup.map_top_of_surjective _ e.surjective]
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
      exact hK.2 (e.injective (hyx.trans he.symm) ▸ hy)
  have hmap := hu _ heK
  refine ⟨hcoat, normalizer_eq_top_iff.mp (top_unique ?_)⟩
  rw [← hK.1]
  apply sup_le le_normalizer
  apply zpowers_le.mpr
  apply Subgroup.mem_normalizer_iff.mpr
  intro a
  change a ∈ K ↔ e a ∈ K
  constructor
  · intro ha
    have h : e a ∈ K.map e.toMonoidHom := ⟨a, ha, rfl⟩
    rwa [hmap] at h
  · intro ha
    have h : e a ∈ K.map e.toMonoidHom := hmap.symm ▸ ha
    obtain ⟨b, hb, hab⟩ := Subgroup.mem_map.mp h
    exact (e.injective hab) ▸ hb

omit [Finite G] in
private theorem prime_card_normal_quotient {x : G} {K : Subgroup G} [K.Normal]
    (hK : IsCoatom K) (hx : PElement p x) (hxK : x ∉ K) :
    Nat.card (G ⧸ K) = p := by
  let f := QuotientGroup.mk' K
  have hf := QuotientGroup.mk'_surjective K
  have hbot : (⊥ : Subgroup (G ⧸ K)).comap f = K := by
    rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
  have normal_form (L : Subgroup (G ⧸ K)) : L = ⊥ ∨ L = ⊤ := by
    have hle : K ≤ L.comap f := calc
      K = (⊥ : Subgroup (G ⧸ K)).comap f := hbot.symm
      _ ≤ L.comap f := Subgroup.comap_mono bot_le
    by_cases h : L.comap f = K
    · exact Or.inl (Subgroup.comap_injective hf (h.trans hbot.symm))
    · exact Or.inr (Subgroup.comap_injective hf ((hK.2 _ (lt_of_le_of_ne hle
        (Ne.symm h))).trans (Subgroup.comap_top f).symm))
  have hsimple : IsSimpleGroup (G ⧸ K) := by
    have := QuotientGroup.nontrivial_iff.mpr hK.1
    exact ⟨fun L _ => normal_form L⟩
  have hq : f x ≠ 1 := fun h => hxK ((QuotientGroup.eq_one_iff x).mp h)
  have hgen : zpowers (f x) = ⊤ := (normal_form _).resolve_left (zpowers_ne_bot.mpr hq)
  have hcyc : IsCyclic (G ⧸ K) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨f x, hgen⟩
  have hcomm : IsMulCommutative (G ⧸ K) := IsCyclic.isMulCommutative
  have hprime : (Nat.card (G ⧸ K)).Prime := Group.is_simple_iff_prime_card.mp hsimple
  obtain ⟨k, hk⟩ := hx.2
  have hdvd : Nat.card (G ⧸ K) ∣ p ^ k := by
    rw [← orderOf_eq_card_of_zpowers_eq_top hgen, ← hk]
    exact orderOf_map_dvd f x
  exact Nat.prime_eq_prime_of_dvd_pow hprime Fact.out hdvd

omit [Finite G] in
/-- A second normal subgroup of the same prime index gives another partner
by multiplying the two quotient maps. -/
private theorem unique_prime_index_coatom {x : G} {K : Subgroup G} [K.Normal]
    (hx : PElement p x) (hK : Partner x K) (hcoat : IsCoatom K)
    (hu : ∀ L, Partner x L → L = K) {L : Subgroup G} [L.Normal]
    (hL : IsCoatom L) (hLp : Nat.card (G ⧸ L) = p) : L = K := by
  classical
  by_contra hne
  have hxL : x ∈ L := by
    by_contra h
    exact hne (hu L (partner_of_coatom hL h))
  have hKp := prime_card_normal_quotient hcoat hx hK.2
  let C := (G ⧸ K)
  let f : G →* C := QuotientGroup.mk' K
  let e : (G ⧸ L) ≃* C := mulEquivOfPrimeCardEq hLp hKp
  let g : G →* C := e.toMonoidHom.comp (QuotientGroup.mk' L)
  have hcyc : IsCyclic C := isCyclic_of_prime_card hKp
  have hcomm : IsMulCommutative C := IsCyclic.isMulCommutative
  let q : G →* C :=
    { toFun := fun a => f a * g a
      map_one' := by simp
      map_mul' := fun a b => by
        rw [map_mul, map_mul]
        exact mul_mul_mul_comm _ _ _ _ }
  have hg1 (a : G) : g a = 1 ↔ a ∈ L := by
    change e ((QuotientGroup.mk' L) a) = 1 ↔ a ∈ L
    rw [← e.map_one, e.injective.eq_iff]
    exact QuotientGroup.eq_one_iff a
  have hf1 (a : G) : f a = 1 ↔ a ∈ K := QuotientGroup.eq_one_iff a
  have hqx : q x ≠ 1 := by
    change f x * g x ≠ 1
    rw [(hg1 x).mpr hxL, mul_one]
    exact fun h => hK.2 ((hf1 x).mp h)
  have hsurj : Function.Surjective q := by
    apply MonoidHom.range_eq_top.mp
    refine top_unique ?_
    rw [← zpowers_eq_top_of_prime_card hKp hqx]
    exact zpowers_le.mpr ⟨x, rfl⟩
  have hCb : IsCoatom (⊥ : Subgroup C) := by
    have : Fact (Nat.card C).Prime := ⟨hKp ▸ Fact.out⟩
    refine ⟨fun h => ?_, fun P hP => ?_⟩
    · exact hqx (Subgroup.mem_bot.mp (h.symm ▸ mem_top (q x)))
    · exact (Subgroup.eq_bot_or_eq_top_of_prime_card P).resolve_left (Ne.symm hP.ne)
  have hqc : IsCoatom q.ker := by
    rw [← MonoidHom.comap_bot]
    exact Subgroup.isCoatom_comap_of_surjective hsurj hCb
  have heq := hu q.ker (partner_of_coatom hqc hqx)
  have hle : K ≤ L := by
    intro a ha
    have hqa : a ∈ q.ker := heq.symm ▸ ha
    change f a * g a = 1 at hqa
    rw [(hf1 a).mpr ha, one_mul] at hqa
    exact (hg1 a).mp hqa
  exact hL.1 (hcoat.2 L (lt_of_le_of_ne hle (Ne.symm hne)))

private theorem frattini_p_subgroup :
    ∃ F : Subgroup G, F.Normal ∧ IsPGroup p F ∧ F ≤ frattini G ∧
      ∀ x : G, PElement p x → x ∈ frattini G → x ∈ F := by
  classical
  let T := frattini G
  let S : Sylow p T := Classical.choice inferInstance
  let F := (S : Subgroup T).map T.subtype
  have hN : F.Normal :=
    normalizer_eq_top_iff.mp (frattini_nongenerating (Sylow.normalizer_sup_eq_top S))
  refine ⟨F, hN, S.isPGroup'.map T.subtype, ?_, ?_⟩
  · rintro a ⟨b, _, rfl⟩
    exact b.property
  · intro x hx hxT
    obtain ⟨S', hS'⟩ := (pgroup_zpowers ((pelement_subtype T ⟨x, hxT⟩).mp hx)).exists_le_sylow
    have hSNormal : (S : Subgroup T).Normal := hN.of_map_subtype
    let := S.unique_of_normal hSNormal
    have hSS : S' = S := Subsingleton.elim _ _
    exact ⟨⟨x, hxT⟩, hSS ▸ hS' (mem_zpowers _), rfl⟩

/-- A nontrivial normal p-subgroup without a proper supplement cannot be Sylow. -/
private theorem larger_p_subgroup {F K : Subgroup G} [F.Normal] (hF : IsPGroup p F)
    (hFK : F ≤ K) (hFne : F ≠ ⊥)
    (hno : ∀ L : Subgroup G, L < K → F ⊔ L ≠ K) :
    ∃ P : Subgroup G, F < P ∧ P ≤ K ∧ IsPGroup p P := by
  let F₀ := F.subgroupOf K
  have hF₀ : F₀.Normal := Subgroup.Normal.subgroupOf (inferInstance : F.Normal) K
  have hmapF : F₀.map K.subtype = F := Subgroup.map_subgroupOf_eq_of_le hFK
  have hmapTop : (⊤ : Subgroup K).map K.subtype = K := (MonoidHom.range_eq_map K.subtype).symm.trans K.range_subtype
  obtain ⟨S, hS⟩ := (hF.comap_subtype (K := K)).exists_le_sylow
  change F₀ ≤ (S : Subgroup K) at hS
  let P := (S : Subgroup K).map K.subtype
  have hFP : F ≤ P := hmapF ▸ Subgroup.map_mono (f := K.subtype) hS
  have hPK : P ≤ K := hmapTop ▸ Subgroup.map_mono (f := K.subtype) le_top
  refine ⟨P, lt_of_le_of_ne hFP ?_, hPK, S.isPGroup'.map K.subtype⟩
  intro he
  have he₀ : (S : Subgroup K) = F₀ :=
    Subgroup.map_subtype_inj.mp (he.symm.trans hmapF.symm)
  have hcop : (Nat.card F₀).Coprime F₀.index := he₀ ▸ S.card_coprime_index
  obtain ⟨L, hL⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hLne : L ≠ ⊤ := by
    intro h
    have hb : F₀ = ⊥ := by simpa [h] using hL.disjoint
    exact hFne (by rw [← hmapF, hb, Subgroup.map_bot])
  have hLlt : L.map K.subtype < K := by
    refine lt_of_le_of_ne ?_ ?_
    · calc
        L.map K.subtype ≤ (⊤ : Subgroup K).map K.subtype := Subgroup.map_mono le_top
        _ = K := hmapTop
    · exact fun h => hLne (Subgroup.map_subtype_inj.mp (h.trans hmapTop.symm))
  have hjoin : F ⊔ L.map K.subtype = K := by
    rw [← hmapF, ← Subgroup.map_sup, hL.sup_eq_top, hmapTop]
  exact hno _ hLlt hjoin

private def TwoPartners (x : G) : Prop :=
  ∃ K L : Subgroup G, Partner x K ∧ Partner x L ∧ K ≠ L

private theorem two_or_unique {x : G} (hx : x ∉ frattini G) :
    TwoPartners x ∨ ∃ K, Partner x K ∧ ∀ L, Partner x L → L = K := by
  classical
  obtain ⟨K, hK⟩ := partner_exists_iff.mpr hx
  by_cases h : ∃ L, Partner x L ∧ L ≠ K
  · obtain ⟨L, hL, hLK⟩ := h
    exact Or.inl ⟨L, K, hL, hK, hLK⟩
  · exact Or.inr ⟨K, hK, fun L hL => by
      by_contra hne
      exact h ⟨L, hL, hne⟩⟩

/-- The nonidentity elements in the Frattini subgroup can be assigned distinct
elements that have at least two partners. -/
private theorem donor_assignment :
    ∃ d : {x : G // PElement p x ∧ x ∈ frattini G} → {x : G // PElement p x},
      Function.Injective d ∧ ∀ x, TwoPartners (d x : G) := by
  classical
  obtain ⟨F, hN, hF, hFT, hbad⟩ := frattini_p_subgroup (G := G) (p := p)
  by_cases hFne : F = ⊥
  · have no_bad (x : {x : G // PElement p x ∧ x ∈ frattini G}) : False := by
      have hx := hbad x x.property.1 x.property.2
      rw [hFne] at hx
      exact x.property.1.1 (Subgroup.mem_bot.mp hx)
    exact ⟨fun x => (no_bad x).elim, fun x _ _ => (no_bad x).elim,
      fun x => (no_bad x).elim⟩
  have donor_in {P : Subgroup G} (hFP : F < P) (hP : IsPGroup p P)
      (htwo : ∀ x ∈ P, PElement p x → x ∉ frattini G → TwoPartners x) :
      ∃ d : {x : G // PElement p x ∧ x ∈ frattini G} → {x : G // PElement p x},
        Function.Injective d ∧ ∀ x, TwoPartners (d x : G) := by
    have hnle : ¬ (P : Set G) ⊆ F := fun h => (not_le_of_gt hFP) h
    obtain ⟨a, haP, haF⟩ := Set.not_subset.mp hnle
    have hbF (x : {x : G // PElement p x ∧ x ∈ frattini G}) : (x : G) ∈ F :=
      hbad x x.property.1 x.property.2
    have hdP (x : {x : G // PElement p x ∧ x ∈ frattini G}) : a * (x : G) ∈ P :=
      P.mul_mem haP (hFP.le (hbF x))
    have hdF (x : {x : G // PElement p x ∧ x ∈ frattini G}) : a * (x : G) ∉ F := by
      intro h
      exact haF (by simpa using F.mul_mem h (F.inv_mem (hbF x)))
    have hd (x : {x : G // PElement p x ∧ x ∈ frattini G}) : PElement p (a * (x : G)) :=
      pelement_of_mem hP (hdP x) (fun h => hdF x (h ▸ F.one_mem))
    refine ⟨fun x => ⟨a * (x : G), hd x⟩, ?_, ?_⟩
    · intro x y he
      exact Subtype.ext (mul_left_cancel (congrArg Subtype.val he))
    · intro x
      exact htwo _ (hdP x) (hd x) (fun h => hdF x (hbad _ (hd x) h))
  by_cases huniq : ∃ x : G, PElement p x ∧
      ∃ K, Partner x K ∧ ∀ L, Partner x L → L = K
  · obtain ⟨x, hx, K, hK, hu⟩ := huniq
    obtain ⟨hc, hn⟩ := unique_partner_coatom_normal hK hu
    have hno (L : Subgroup G) (hLK : L < K) : F ⊔ L ≠ K := by
      intro h
      have hle : K ≤ (L ⊔ zpowers x) ⊔ frattini G := by
        rw [← h]
        apply sup_le
        · exact hFT.trans le_sup_right
        · exact le_sup_left.trans le_sup_left
      have htop : (L ⊔ zpowers x) ⊔ frattini G = ⊤ :=
        top_unique (hK.1 ▸ sup_le hle (le_sup_right.trans le_sup_left))
      have hpartner : Partner x L :=
        ⟨frattini_nongenerating htop, fun hL => hK.2 (hLK.le hL)⟩
      exact hLK.ne (hu L hpartner)
    obtain ⟨P, hFP, hPK, hP⟩ :=
      larger_p_subgroup hF (hFT.trans (frattini_le_coatom hc)) hFne hno
    refine donor_in hFP hP (fun y hy hyp hyT => ?_)
    rcases two_or_unique hyT with h | ⟨L, hL, huL⟩
    · exact h
    · obtain ⟨hcL, hnL⟩ := unique_partner_coatom_normal hL huL
      have hLp := prime_card_normal_quotient hcL hyp hL.2
      exact False.elim (hL.2 ((unique_prime_index_coatom hx hK hc hu hcL hLp).symm ▸ hPK hy))
  · have hno (L : Subgroup G) (hLt : L < ⊤) : F ⊔ L ≠ ⊤ := by
      intro h
      have ht : L ⊔ frattini G = ⊤ := top_unique (h ▸ sup_le
        (hFT.trans le_sup_right) le_sup_left)
      exact hLt.ne (frattini_nongenerating ht)
    obtain ⟨P, hFP, _, hP⟩ := larger_p_subgroup hF le_top hFne hno
    refine donor_in hFP hP (fun y _ hy hyT => ?_)
    exact (two_or_unique hyT).resolve_right (fun h => huniq ⟨y, hy, h⟩)

private def PartnerPair (p : ℕ) (G : Type) [Group G] :=
  {a : G × Subgroup G // PElement p a.1 ∧ Partner a.1 a.2}

/-- Assign one partner to each element outside the Frattini subgroup, and use each
assigned element's second partner for the corresponding element in the Frattini subgroup. -/
private theorem local_partner_injection :
    ∃ f : {x : G // PElement p x} → PartnerPair p G, Function.Injective f := by
  classical
  let X := {x : G // PElement p x}
  let A := {x : G // PElement p x ∧ x ∉ frattini G}
  let B := {x : G // PElement p x ∧ x ∈ frattini G}
  choose first hfirst using fun x : A => partner_exists_iff.mpr x.property.2
  obtain ⟨d, hd, htwo⟩ := donor_assignment (G := G) (p := p)
  let g (b : B) : A := ⟨d b, (d b).property,
    partner_exists_iff.mp (by
      obtain ⟨K, _, hK, _, _⟩ := htwo b
      exact ⟨K, hK⟩)⟩
  have hsecond (b : B) : ∃ L : Subgroup G, Partner (g b : G) L ∧ L ≠ first (g b) := by
    obtain ⟨K, L, hK, hL, hne⟩ := htwo b
    by_cases h : K = first (g b)
    · exact ⟨L, hL, fun he => hne (h.trans he.symm)⟩
    · exact ⟨K, hK, h⟩
  choose second hsecond using hsecond
  let onGood (a : A) : PartnerPair p G :=
    ⟨⟨a, first a⟩, a.property.1, hfirst a⟩
  let onBad (b : B) : PartnerPair p G :=
    ⟨⟨g b, second b⟩, (g b).property.1, (hsecond b).1⟩
  have good_inj : Function.Injective onGood := by
    intro a a' h
    exact Subtype.ext (congrArg (fun z : PartnerPair p G => z.val.1) h)
  have bad_inj : Function.Injective onBad := by
    intro b b' h
    apply hd
    apply Subtype.ext
    exact congrArg (fun z : PartnerPair p G => z.val.1) h
  have disjoint_images (a : A) (b : B) : onGood a ≠ onBad b := by
    intro h
    have h₁ : a = g b := Subtype.ext (congrArg (fun z : PartnerPair p G => z.val.1) h)
    have h₂ : first a = second b := congrArg (fun z : PartnerPair p G => z.val.2) h
    exact (hsecond b).2 (h₂.symm.trans (congrArg first h₁))
  let f (x : X) : PartnerPair p G :=
    if hx : (x : G) ∈ frattini G then onBad ⟨x, x.property, hx⟩
    else onGood ⟨x, x.property, hx⟩
  refine ⟨f, ?_⟩
  intro x y h
  by_cases hx : (x : G) ∈ frattini G <;> by_cases hy : (y : G) ∈ frattini G
  · have he := bad_inj (by simpa only [f, dif_pos hx, dif_pos hy] using h)
    exact Subtype.ext (congrArg (fun b : B => (b : G)) he)
  · exact False.elim (disjoint_images ⟨y, y.property, hy⟩ ⟨x, x.property, hx⟩
      (by simpa only [f, dif_pos hx, dif_neg hy] using h.symm))
  · exact False.elim (disjoint_images ⟨x, x.property, hx⟩ ⟨y, y.property, hy⟩
      (by simpa only [f, dif_neg hx, dif_pos hy] using h))
  · have he := good_inj (by simpa only [f, dif_neg hx, dif_neg hy] using h)
    exact Subtype.ext (congrArg (fun a : A => (a : G)) he)

omit [Finite G] [Fact p.Prime] in
private theorem map_partner_sup (H : Subgroup G) (a : PartnerPair p H) :
    a.val.2.map H.subtype ⊔ zpowers (a.val.1 : G) = H := by
  change a.val.2.map H.subtype ⊔ zpowers (H.subtype a.val.1) = H
  rw [← MonoidHom.map_zpowers, ← Subgroup.map_sup, a.property.2.1]
  exact (MonoidHom.range_eq_map H.subtype).symm.trans H.range_subtype

/-- A partner and its element recover the original subgroup by taking their join. -/
private theorem card_containing_le_card_avoiding :
    Nat.card {a : G × Subgroup G // PElement p a.1 ∧ a.1 ∈ a.2} ≤
      Nat.card {a : G × Subgroup G // PElement p a.1 ∧ a.1 ∉ a.2} := by
  classical
  choose f hf using fun H : Subgroup G => local_partner_injection (G := H) (p := p)
  let source (H : Subgroup G) (x : G) (hp : PElement p x) (hx : x ∈ H) :
      {y : H // PElement p y} := ⟨⟨x, hx⟩, (pelement_subtype H ⟨x, hx⟩).mp hp⟩
  let image (H : Subgroup G) (a : PartnerPair p H) :
      {z : G × Subgroup G // PElement p z.1 ∧ z.1 ∉ z.2} :=
    ⟨⟨(a.val.1 : G), a.val.2.map H.subtype⟩,
      (pelement_subtype H a.val.1).mpr a.property.1, by
        rintro ⟨b, hb, he⟩
        exact a.property.2.2 (H.subtype_injective he ▸ hb)⟩
  let transfer (a : {z : G × Subgroup G // PElement p z.1 ∧ z.1 ∈ z.2}) :=
    image a.val.2 (f a.val.2 (source a.val.2 a.val.1 a.property.1 a.property.2))
  apply Nat.card_le_card_of_injective transfer
  rintro ⟨⟨x, H⟩, hx, hxH⟩ ⟨⟨y, K⟩, hy, hyK⟩ h
  have hr := congrArg (fun z : {z : G × Subgroup G // PElement p z.1 ∧ z.1 ∉ z.2} =>
    z.val.2 ⊔ zpowers z.val.1) h
  change (f H (source H x hx hxH)).val.2.map H.subtype ⊔
      zpowers ((f H (source H x hx hxH)).val.1 : G) =
    (f K (source K y hy hyK)).val.2.map K.subtype ⊔
      zpowers ((f K (source K y hy hyK)).val.1 : G) at hr
  rw [map_partner_sup, map_partner_sup] at hr
  subst K
  have hpair : f H (source H x hx hxH) = f H (source H y hy hyK) := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun z : {z : G × Subgroup G // PElement p z.1 ∧ z.1 ∉ z.2} =>
        z.val.1) h
    · apply Subgroup.map_subtype_inj.mp
      exact congrArg (fun z : {z : G × Subgroup G // PElement p z.1 ∧ z.1 ∉ z.2} =>
        z.val.2) h
  apply Subtype.ext
  exact Prod.ext (congrArg (fun z : {y : H // PElement p y} => (z.val : G)) (hf H hpair)) rfl

private def pairEquiv (r : G → Subgroup G → Prop) :
    {a : G × Subgroup G // PElement p a.1 ∧ r a.1 a.2} ≃
      (Σ x : {x : G // PElement p x}, {H : Subgroup G // r x H}) where
  toFun a := ⟨⟨a.val.1, a.property.1⟩, ⟨a.val.2, a.property.2⟩⟩
  invFun a := ⟨⟨a.1, a.2⟩, a.1.property, a.2.property⟩
  left_inv := by rintro ⟨⟨a, H⟩, ha, hH⟩; rfl
  right_inv := by rintro ⟨⟨a, ha⟩, ⟨H, hH⟩⟩; rfl

private theorem exists_rare_pelement (hnonempty : ∃ x : G, PElement p x) :
    ∃ x : G, PElement p x ∧
      2 * Nat.card {H : Subgroup G // x ∈ H} ≤ Nat.card (Subgroup G) := by
  classical
  let X := {x : G // PElement p x}
  let := Fintype.ofFinite X
  let inside (x : X) := Nat.card {H : Subgroup G // (x : G) ∈ H}
  let outside (x : X) := Nat.card {H : Subgroup G // (x : G) ∉ H}
  have hsum (r : G → Subgroup G → Prop) :
      Nat.card {a : G × Subgroup G // PElement p a.1 ∧ r a.1 a.2} =
        ∑ x : X, Nat.card {H : Subgroup G // r x H} :=
    (Nat.card_congr (pairEquiv (p := p) r)).trans Nat.card_sigma
  have htotal : ∑ x : X, inside x ≤ ∑ x : X, outside x := by
    rw [← hsum (fun x H => x ∈ H), ← hsum (fun x H => x ∉ H)]
    exact card_containing_le_card_avoiding (G := G) (p := p)
  by_contra h
  have hlt (x : X) : outside x < inside x := by
    have hn : ¬ 2 * inside x ≤ Nat.card (Subgroup G) := fun hl => h ⟨x, x.property, hl⟩
    have hc : inside x + outside x = Nat.card (Subgroup G) :=
      Nat.card_sum.symm.trans (Nat.card_congr (Equiv.sumCompl (fun H : Subgroup G => (x : G) ∈ H)))
    omega
  obtain ⟨x, hx⟩ := hnonempty
  have hlt' : ∑ x : X, outside x < ∑ x : X, inside x :=
    Finset.sum_lt_sum (fun y _ => (hlt y).le) ⟨⟨x, hx⟩, Finset.mem_univ _, hlt _⟩
  exact (not_lt_of_ge htotal) hlt'

private theorem frankl (G : Type) [Group G] [Finite G] [Nontrivial G] :
    ∃ x : G, (∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ orderOf x = p ^ k) ∧
      2 * Nat.card {H : Subgroup G // x ∈ H} ≤ Nat.card (Subgroup G) := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (Finite.one_lt_card (α := G)))
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card (G := G) p (by
    rwa [← Nat.card_eq_fintype_card])
  have ha' : a ≠ 1 := by
    intro he
    exact hp.ne_one (by simpa [he] using ha.symm)
  obtain ⟨x, hx, hcount⟩ := exists_rare_pelement (p := p)
    ⟨a, ha', 1, by simpa using ha⟩
  obtain ⟨k, hk⟩ := hx.2
  have hpos : 1 ≤ k := by
    by_contra! h
    have hzero : k = 0 := by omega
    exact hx.1 (orderOf_eq_one_iff.mp (by simpa [hzero] using hk))
  exact ⟨x, ⟨p, k, hp, hpos, hk⟩, hcount⟩

end OMAProof_S_mo_154025

theorem OMA.solution : type_of% @OMA.S_mo_154025.main := by
  intro G _ _ hG
  exact OMAProof_S_mo_154025.frankl G
