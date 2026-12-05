import OMAStatements.S_mo_504069

namespace Proof_S_mo_504069

open Finset

variable {S : Type} [CommSemigroup S]

private def ThreeMatches (S : Type) [CommSemigroup S] : Prop :=
  ∃ a b : S, a ≠ b ∧ ∃ x y : Fin 3 → S,
    Function.Injective x ∧ Function.Injective y ∧
      ∀ i, x i ≠ b ∧ y i ≠ a ∧ a * x i = b * y i

private theorem three_pairs {a b x₁ x₂ x₃ y₁ y₂ y₃ : S} (hab : a ≠ b)
    (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃) (hx₂₃ : x₂ ≠ x₃)
    (hy₁₂ : y₁ ≠ y₂) (hy₁₃ : y₁ ≠ y₃) (hy₂₃ : y₂ ≠ y₃)
    (hx₁ : x₁ ≠ b) (hx₂ : x₂ ≠ b) (hx₃ : x₃ ≠ b)
    (hy₁ : y₁ ≠ a) (hy₂ : y₂ ≠ a) (hy₃ : y₃ ≠ a)
    (h₁ : a * x₁ = b * y₁) (h₂ : a * x₂ = b * y₂) (h₃ : a * x₃ = b * y₃) :
    ThreeMatches S := by
  refine ⟨a, b, hab, ![x₁, x₂, x₃], ![y₁, y₂, y₃], ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [ne_comm]
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [ne_comm]
  · intro i
    fin_cases i <;> simp_all

private theorem matches_of_columns {a b : S} (hab : a ≠ b) {A : Finset S}
    (hA : 3 ≤ A.card) {x y : S → S} (hx : Set.InjOn x A) (hy : Set.InjOn y A)
    (h : ∀ z ∈ A, x z ≠ b ∧ y z ≠ a ∧ a * x z = b * y z) :
    ThreeMatches S := by
  let f : Fin 3 ↪ Fin A.card := Fin.castLEEmb hA
  let g : Fin 3 → A := fun i => A.equivFin.symm (f i)
  have hg : Function.Injective g := A.equivFin.symm.injective.comp f.injective
  refine ⟨a, b, hab, fun i => x (g i), fun i => y (g i), ?_, ?_, ?_⟩
  · intro i j hij
    exact hg (Subtype.ext (hx (g i).property (g j).property hij))
  · intro i j hij
    exact hg (Subtype.ext (hy (g i).property (g j).property hij))
  · intro i
    exact h (g i) (g i).property

private theorem diagonal_matches {a b : S} (hab : a ≠ b) {A : Finset S}
    (hA : 3 ≤ A.card) (h : ∀ z ∈ A, z ≠ a ∧ z ≠ b ∧ a * z = b * z) :
    ThreeMatches S :=
  matches_of_columns hab hA (x := id) (y := id) Function.injective_id.injOn Function.injective_id.injOn
    (fun z hz => ⟨(h z hz).2.1, (h z hz).1, (h z hz).2.2⟩)

private def LeftIdentity (e : S) : Prop := ∀ x : S, e * x = x

private theorem identity_unique {e f : S} (he : LeftIdentity e) (hf : LeftIdentity f) :
    e = f := (hf e).symm.trans ((mul_comm f e).trans (he f))

private noncomputable def nonidentities (A : Finset S) : Finset S := by
  classical
  exact A.filter (fun x => ¬ LeftIdentity x)

private theorem mem_nonidentities {x : S} {A : Finset S} :
    x ∈ nonidentities A ↔ x ∈ A ∧ ¬ LeftIdentity x := by
  classical
  exact mem_filter

private theorem card_nonidentities (A : Finset S) :
    A.card ≤ (nonidentities A).card + 1 := by
  classical
  have h := card_filter_add_card_filter_not (s := A) LeftIdentity
  have hle : (A.filter LeftIdentity).card ≤ 1 := by
    exact card_le_one.mpr (fun _ ha _ hb =>
      identity_unique (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  change (A.filter LeftIdentity).card + (nonidentities A).card = A.card at h
  omega

variable [DecidableEq S]

/-- Use the two square entries as one pair and two common columns as the other pairs. -/
private theorem matches_of_square {a b : S} (hab : a ≠ b) {A : Finset S}
    (hA : 4 ≤ A.card) (ha : a ∈ A) (hb : b ∈ A)
    (h : ∀ z ∈ A, a * z = b * z) (hsq : a * a = b * b) :
    ThreeMatches S := by
  have hb' : b ∈ A.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  have hcard : 1 < ((A.erase a).erase b).card := by
    rw [card_erase_of_mem hb', card_erase_of_mem ha]
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hcard
  obtain ⟨hub, hua, huA⟩ := by simpa only [mem_erase, and_assoc] using hu
  obtain ⟨hvb, hva, hvA⟩ := by simpa only [mem_erase, and_assoc] using hv
  exact three_pairs hab hua.symm hva.symm huv hub.symm hvb.symm huv
    hab hub hvb hab.symm hua hva hsq (h u huA) (h v hvA)

/-- The image of left multiplication on a finite set. -/
private def mulImage (a : S) (A : Finset S) : Finset S := A.image (a * ·)

private theorem mem_mulImage {a b : S} {A : Finset S} :
    b ∈ mulImage a A ↔ ∃ x ∈ A, a * x = b := mem_image

private theorem mulImage_mul_subset {A : Finset S}
    (hA : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A) {a b : S} (hb : b ∈ A) :
    mulImage (a * b) A ⊆ mulImage a A := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_mulImage.mp hz
  exact mem_mulImage.mpr ⟨b * x, hA b hb x hx, (mul_assoc a b x).symm⟩

/-- In a finite closed set, choose an element with smallest multiplication image. -/
private theorem exists_idempotent {A : Finset S} (hne : A.Nonempty)
    (hA : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A) :
    ∃ e ∈ A, e * e = e := by
  obtain ⟨a, ha, hmin⟩ := exists_min_image A (fun a => (mulImage a A).card) hne
  have heq (b : S) (hb : b ∈ A) : mulImage (a * b) A = mulImage a A :=
    eq_of_subset_of_card_le (mulImage_mul_subset hA hb) (hmin _ (hA a ha b hb))
  have haa : a * a ∈ mulImage (a * (a * a)) A := by
    rw [heq _ (hA a ha a ha)]
    exact mem_mulImage.mpr ⟨a, ha, rfl⟩
  obtain ⟨c, hc, hcprod⟩ := mem_mulImage.mp haa
  let e := a * c
  have he : e * (a * a) = a * a := by
    calc
      e * (a * a) = (a * (a * a)) * c := by simp [e, mul_right_comm]
      _ = a * a := hcprod
  have hemem : e ∈ mulImage (a * a) A := by
    rw [heq _ ha]
    exact mem_mulImage.mpr ⟨c, hc, rfl⟩
  obtain ⟨d, _, hd⟩ := mem_mulImage.mp hemem
  refine ⟨e, hA a ha c hc, ?_⟩
  calc
    e * e = e * ((a * a) * d) := congrArg (e * ·) hd.symm
    _ = (a * a) * d := by rw [← mul_assoc, he]
    _ = e := hd

/-- If the only idempotent of a finite closed set is absorbing, some other element
annihilates the whole set, provided the set has another element. -/
private theorem exists_annihilator {A : Finset S} {e : S}
    (hA : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A)
    (hzero : ∀ x ∈ A, e * x = e)
    (hidem : ∀ x ∈ A, x * x = x → x = e)
    (hne : (A.erase e).Nonempty) :
    ∃ a ∈ A, a ≠ e ∧ ∀ x ∈ A, a * x = e := by
  obtain ⟨a, ha, hmin⟩ := exists_min_image (A.erase e) (fun a => (mulImage a A).card) hne
  obtain ⟨hae, haA⟩ := mem_erase.mp ha
  refine ⟨a, haA, hae, fun x hx => ?_⟩
  by_contra hax
  have hmem : a * x ∈ A.erase e := mem_erase.mpr ⟨hax, hA a haA x hx⟩
  have heq : mulImage (a * x) A = mulImage a A :=
    eq_of_subset_of_card_le (mulImage_mul_subset hA hx) (hmin _ hmem)
  have hx' : a * x ∈ mulImage (a * x) A := by
    rw [heq]
    exact mem_mulImage.mpr ⟨x, hx, rfl⟩
  obtain ⟨t, htA, ht⟩ := mem_mulImage.mp hx'
  let B := A.filter (fun y => (a * x) * y = a * x)
  have hB : ∀ y ∈ B, ∀ z ∈ B, y * z ∈ B := by
    intro y hy z hz
    obtain ⟨hyA, hyfix⟩ := mem_filter.mp hy
    obtain ⟨hzA, hzfix⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hA y hyA z hzA, by rw [← mul_assoc, hyfix, hzfix]⟩
  obtain ⟨b, hb, hbidem⟩ := exists_idempotent (A := B) ⟨t, mem_filter.mpr ⟨htA, ht⟩⟩ hB
  obtain ⟨hbA, hbfix⟩ := mem_filter.mp hb
  rw [hidem b hbA hbidem, mul_comm, hzero _ (hA a haA x hx)] at hbfix
  exact hax hbfix.symm

variable [Fintype S]

private theorem identity_of_injective_mul (hn : 7 ≤ Fintype.card S) (hbad : ¬ ThreeMatches S)
    {a : S} (ha : Function.Injective (a * ·)) : LeftIdentity a := by
  obtain ⟨e, he⟩ := Finite.surjective_of_injective ha a
  have hId : LeftIdentity e := by
    intro x
    apply ha
    change a * (e * x) = a * x
    change a * e = a at he
    rw [← mul_assoc, he]
  by_contra h
  have hae : a ≠ e := fun heq => h (heq ▸ hId)
  have hcard : 3 ≤ ((univ : Finset S).erase e).card := by
    rw [card_erase_of_mem (mem_univ e), card_univ]
    omega
  apply hbad
  refine matches_of_columns hae hcard (x := id) (y := (a * ·))
    Function.injective_id.injOn ha.injOn ?_
  intro z hz
  have hze := (mem_erase.mp hz).1
  exact ⟨hze, fun hza => hze (ha (hza.trans he.symm)), (hId _).symm⟩

private theorem not_identity_mul (hn : 7 ≤ Fintype.card S) (hbad : ¬ ThreeMatches S)
    {x y : S} (hx : ¬ LeftIdentity x) : ¬ LeftIdentity (x * y) := by
  intro h
  apply hx (identity_of_injective_mul hn hbad (a := x) ?_)
  intro u v huv
  change x * u = x * v at huv
  have hu : (x * y) * u = y * (x * u) := by ac_rfl
  have hv : (x * y) * v = y * (x * v) := by ac_rfl
  rw [← h u, ← h v, hu, hv, huv]

private abbrev image (a : S) : Finset S := mulImage a univ

private theorem mem_image_mul (a x : S) : a * x ∈ image a :=
  mem_mulImage.mpr ⟨x, mem_univ x, rfl⟩

private theorem mem_image_iff_fixed {e z : S} (he : e * e = e) :
    z ∈ image e ↔ e * z = z := by
  constructor
  · intro hz
    obtain ⟨x, _, rfl⟩ := mem_mulImage.mp hz
    rw [← mul_assoc, he]
  · intro hz
    exact hz ▸ mem_image_mul e z

private theorem agree_on_image {e a b z : S} (he : e * e = e)
    (hab : e * a = e * b) (hz : z ∈ image e) : a * z = b * z := by
  calc
    a * z = (e * a) * z := by rw [mul_comm e a, mul_assoc, (mem_image_iff_fixed he).mp hz]
    _ = (e * b) * z := by rw [hab]
    _ = b * z := by rw [mul_comm e b, mul_assoc, (mem_image_iff_fixed he).mp hz]

/-- A proper idempotent image of size at least three gives a matching. -/
private theorem rank_le_two (hn : 7 ≤ Fintype.card S) (hbad : ¬ ThreeMatches S)
    {e : S} (he : e * e = e) (hproper : ¬ LeftIdentity e) :
    (image e).card ≤ 2 := by
  have hout : ∃ x : S, x ∉ image e := by
    by_contra! h
    exact hproper (fun z => (mem_image_iff_fixed he).mp (h z))
  by_contra! hrank
  apply hbad
  by_cases hlarge : 4 ≤ (image e).card
  · obtain ⟨x, hx⟩ := hout
    have hex := mem_image_mul e x
    have hneq : x ≠ e * x := fun h => hx (h.symm ▸ hex)
    have hcard : 3 ≤ ((image e).erase (e * x)).card := by
      rw [card_erase_of_mem hex]
      omega
    refine diagonal_matches hneq hcard (fun z hz => ?_)
    obtain ⟨hne, hz'⟩ := mem_erase.mp hz
    exact ⟨fun h => hx (h ▸ hz'), hne, agree_on_image he
      ((mem_image_iff_fixed he).mp hex).symm hz'⟩
  · have hcard : (image e).card < (image e)ᶜ.card := by
      rw [card_compl]
      omega
    obtain ⟨x, hx, y, hy, hxy, hprod⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := (e * ·))
        (fun z _ => mem_image_mul e z)
    exact diagonal_matches hxy hrank (fun z hz =>
      ⟨fun h => (mem_compl.mp hx) (h ▸ hz), fun h => (mem_compl.mp hy) (h ▸ hz),
        agree_on_image he hprod hz⟩)

private def fiber (e v : S) : Finset S := univ.filter (fun x => e * x = v)

private theorem mem_fiber {e v x : S} : x ∈ fiber e v ↔ e * x = v := by
  simp [fiber]

private theorem card_fibers {e t : S} (het : e ≠ t)
    (hsplit : ∀ x : S, e * x = e ∨ e * x = t) :
    (fiber e e).card + (fiber e t).card = Fintype.card S := by
  have heq : (univ.filter fun x : S => ¬ e * x = e) = fiber e t := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_fiber]
    exact ⟨fun h => (hsplit x).resolve_left h, fun h heq => het (heq.symm.trans h)⟩
  rw [← heq]
  exact (card_filter_add_card_filter_not (s := (univ : Finset S))
    (fun x => e * x = e)).trans card_univ

/-- Among proper idempotents, a largest image has only one proper idempotent
in the fiber over its identity. -/
private theorem fiber_unique_idempotent {e f : S} (he : e * e = e) (hf : f * f = f)
    (hmax : (image f).card ≤ (image e).card) (hef : e * f = e) : f = e := by
  have hsub : image e ⊆ image f := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_mulImage.mp hz
    apply (mem_image_iff_fixed hf).mpr
    rw [← mul_assoc, mul_comm f e, hef]
  have himage := eq_of_subset_of_card_le hsub hmax
  have hfmem : f ∈ image e := by
    rw [himage]
    exact (mem_image_iff_fixed hf).mpr hf
  exact ((mem_image_iff_fixed he).mp hfmem).symm.trans hef

private theorem fiber_annihilator (hn : 7 ≤ Fintype.card S) (hbad : ¬ ThreeMatches S)
    {e : S} (he : e * e = e)
    (hmax : ∀ f : S, f * f = f → ¬ LeftIdentity f → (image f).card ≤ (image e).card)
    (hcard : 2 ≤ (nonidentities (fiber e e)).card) :
    ∃ a ∈ nonidentities (fiber e e), a ≠ e ∧
      ∀ x ∈ nonidentities (fiber e e), a * x = e := by
  let A := nonidentities (fiber e e)
  have hA : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A := by
    intro x hx y hy
    obtain ⟨hx', hxId⟩ := mem_nonidentities.mp hx
    exact mem_nonidentities.mpr
      ⟨mem_fiber.mpr (by rw [← mul_assoc, mem_fiber.mp hx', mem_fiber.mp (mem_nonidentities.mp hy).1]),
        not_identity_mul hn hbad hxId⟩
  have hne : (A.erase e).Nonempty := by
    apply card_pos.mp
    by_cases hem : e ∈ A
    · rw [card_erase_of_mem hem]
      change 2 ≤ A.card at hcard
      omega
    · rw [erase_eq_of_notMem hem]
      exact lt_of_lt_of_le (by decide : 0 < 2) hcard
  refine exists_annihilator hA (fun _ hx => mem_fiber.mp (mem_nonidentities.mp hx).1)
    (fun f hf hfidem => ?_) hne
  obtain ⟨hfe, hfproper⟩ := mem_nonidentities.mp hf
  exact fiber_unique_idempotent he hfidem (hmax f hfidem hfproper) (mem_fiber.mp hfe)

private theorem matches_of_large_fiber (hn : 7 ≤ Fintype.card S) (hbad : ¬ ThreeMatches S)
    {e : S} (he : e * e = e) (hproper : ¬ LeftIdentity e)
    (hmax : ∀ f : S, f * f = f → ¬ LeftIdentity f → (image f).card ≤ (image e).card)
    (hcard : 5 ≤ (fiber e e).card) : ThreeMatches S := by
  have hcard' : 4 ≤ (nonidentities (fiber e e)).card := by
    have := card_nonidentities (fiber e e)
    omega
  obtain ⟨a, ha, hae, hann⟩ := fiber_annihilator hn hbad he hmax (by omega)
  have hem : e ∈ nonidentities (fiber e e) := mem_nonidentities.mpr ⟨mem_fiber.mpr he, hproper⟩
  exact matches_of_square hae.symm hcard' hem ha (fun z hz =>
    (mem_fiber.mp (mem_nonidentities.mp hz).1).trans (hann z hz).symm) (he.trans (hann a ha).symm)

/-- Use the absorbing fiber when it is large, and the idempotent's own fiber otherwise. -/
private theorem matches_of_absorbing (hn : 7 ≤ Fintype.card S) (hbad : ¬ ThreeMatches S)
    {e t : S} (he : e * e = e) (hproper : ¬ LeftIdentity e)
    (hmax : ∀ f : S, f * f = f → ¬ LeftIdentity f → (image f).card ≤ (image e).card)
    (het : e ≠ t) (hefix : e * t = t) (htzero : ∀ x : S, t * x = t)
    (hsum : (fiber e e).card + (fiber e t).card = Fintype.card S) :
    ThreeMatches S := by
  by_cases hz : 4 ≤ (fiber e t).card
  · have hcard : 3 ≤ ((fiber e t).erase t).card := by
      rw [card_erase_of_mem (mem_fiber.mpr hefix)]
      omega
    refine diagonal_matches het hcard (fun x hx => ?_)
    obtain ⟨hxt, hx⟩ := mem_erase.mp hx
    have hprod := mem_fiber.mp hx
    exact ⟨fun hxe => het (he.symm.trans (hxe ▸ hprod)), hxt, hprod.trans (htzero x).symm⟩
  · let A := nonidentities (fiber e e)
    have hcard : 3 ≤ A.card := by
      have := card_nonidentities (fiber e e)
      change (fiber e e).card ≤ A.card + 1 at this
      omega
    have hnontrivial : 2 ≤ (nonidentities (fiber e e)).card := by
      change 2 ≤ A.card
      omega
    obtain ⟨a, ha, hae, hann⟩ := fiber_annihilator hn hbad he hmax hnontrivial
    have hem : e ∈ A := mem_nonidentities.mpr ⟨mem_fiber.mpr he, hproper⟩
    have ht : t ∉ A := fun h => het ((mem_fiber.mp (mem_nonidentities.mp h).1).symm.trans hefix)
    have hcard' : 4 ≤ (insert t A).card := by
      rw [card_insert_of_notMem ht]
      omega
    refine matches_of_square hae.symm hcard' (mem_insert_of_mem hem) (mem_insert_of_mem ha)
      (fun x hx => ?_) (he.trans (hann a ha).symm)
    rcases mem_insert.mp hx with hxt | hx
    · subst x
      exact (mul_comm e t).trans ((htzero e).trans ((htzero a).symm.trans (mul_comm t a)))
    · exact (mem_fiber.mp (mem_nonidentities.mp hx).1).trans (hann x hx).symm

/-- A two-element group image gives matches across its fibers, or forces a large fiber. -/
private theorem matches_of_group_image (hn : 7 ≤ Fintype.card S) (hbad : ¬ ThreeMatches S)
    {e t : S} (he : e * e = e) (hproper : ¬ LeftIdentity e)
    (hmax : ∀ f : S, f * f = f → ¬ LeftIdentity f → (image f).card ≤ (image e).card)
    (het : e ≠ t) (hetprod : e * t = t) (htt : t * t = e)
    (hsplit : ∀ x : S, e * x = e ∨ e * x = t)
    (hsum : (fiber e e).card + (fiber e t).card = Fintype.card S) :
    ThreeMatches S := by
  have hee : e ∈ fiber e e := mem_fiber.mpr he
  have htt' : t ∈ fiber e t := mem_fiber.mpr hetprod
  have hfactor (x : S) : t * x = t * (e * x) := by
    rw [← mul_assoc, mul_comm t e, hetprod]
  by_cases hcardE : 1 < (fiber e e).card
  · by_cases hcardT : 1 < (fiber e t).card
    · have hu' : ((fiber e e).erase e).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem hee]
        omega
      have hv' : ((fiber e t).erase t).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem htt']
        omega
      obtain ⟨u, hu⟩ := hu'
      obtain ⟨v, hv⟩ := hv'
      obtain ⟨hue, hu⟩ := mem_erase.mp hu
      obtain ⟨hvt, hv⟩ := mem_erase.mp hv
      have heu := mem_fiber.mp hu
      have hev := mem_fiber.mp hv
      have hut : u ≠ t := fun h => het (heu.symm.trans (h ▸ hetprod))
      have hve : v ≠ e := fun h => het (he.symm.trans (h ▸ hev))
      have huv : u ≠ v := fun h => het (heu.symm.trans (h ▸ hev))
      have htu : t * u = t := by rw [hfactor, heu, mul_comm t e, hetprod]
      have htv : t * v = e := by rw [hfactor, hev, htt]
      exact three_pairs het hue.symm hve.symm huv hvt.symm hut.symm huv.symm
        het hut hvt het.symm hve hue (he.trans htt.symm) (heu.trans htv.symm) (hev.trans htu.symm)
    · exact matches_of_large_fiber hn hbad he hproper hmax (by omega)
  · have hsingle (x : S) (hx : e * x = e) : x = e :=
      card_le_one.mp (by omega : (fiber e e).card ≤ 1) x (mem_fiber.mpr hx) e hee
    have hcardT : ((fiber e t).erase t).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem htt']
      omega
    obtain ⟨a, ha⟩ := hcardT
    obtain ⟨hat, ha⟩ := mem_erase.mp ha
    have hprod (b x : S) (hb : e * b = t) : b * x = t * x := by
      rcases hsplit x with hx | hx
      · rw [hsingle x hx, mul_comm b e, hb, mul_comm t e, hetprod]
      · have hbproj : e * (b * x) = e := by
          calc
            e * (b * x) = (e * b) * (e * x) := by
              calc
                e * (b * x) = (e * e) * (b * x) := by rw [he]
                _ = (e * b) * (e * x) := by ac_rfl
            _ = e := by rw [hb, hx, htt]
        exact (hsingle _ hbproj).trans (by rw [hfactor, hx, htt])
    have hcard : 3 ≤ (((univ : Finset S).erase a).erase t).card := by
      have ht : t ∈ (univ : Finset S).erase a := mem_erase.mpr ⟨hat.symm, mem_univ t⟩
      rw [card_erase_of_mem ht, card_erase_of_mem (mem_univ a), card_univ]
      omega
    exact diagonal_matches hat hcard (fun x hx =>
      ⟨(mem_erase.mp (mem_erase.mp hx).2).1, (mem_erase.mp hx).1, hprod a x (mem_fiber.mp ha)⟩)

omit [DecidableEq S] in
private theorem three_matches_of_card (hn : 7 ≤ Fintype.card S) : ThreeMatches S := by
  classical
  by_contra hbad
  let E := (univ : Finset S).filter (fun e => e * e = e ∧ ¬ LeftIdentity e)
  have hE : E.Nonempty := by
    let A := nonidentities (univ : Finset S)
    have hcard := card_nonidentities (univ : Finset S)
    rw [card_univ] at hcard
    have hne : A.Nonempty := by
      apply card_pos.mp
      change Fintype.card S ≤ A.card + 1 at hcard
      omega
    have hclosed : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A := fun x hx y _ =>
      mem_nonidentities.mpr ⟨mem_univ (x * y), not_identity_mul hn hbad (mem_nonidentities.mp hx).2⟩
    obtain ⟨e, hae, he⟩ := exists_idempotent hne hclosed
    exact ⟨e, mem_filter.mpr ⟨mem_univ e, he, (mem_nonidentities.mp hae).2⟩⟩
  -- Use a proper idempotent with the largest image.
  obtain ⟨e, heMem, hmax⟩ := exists_max_image E (fun e => (image e).card) hE
  obtain ⟨_, he, hproper⟩ := mem_filter.mp heMem
  have hmax' (f : S) (hf : f * f = f) (hfproper : ¬ LeftIdentity f) :
      (image f).card ≤ (image e).card :=
    hmax f (mem_filter.mpr ⟨mem_univ f, hf, hfproper⟩)
  have hsmall := rank_le_two hn hbad he hproper
  have heIn : e ∈ image e := (mem_image_iff_fixed he).mpr he
  apply hbad
  by_cases hcard : (image e).card = 2
  · obtain ⟨u, v, huv, him⟩ := card_eq_two.mp hcard
    have heuv : e = u ∨ e = v := by simpa [him] using heIn
    have ht : ∃ t : S, e ≠ t ∧ image e = {e, t} := by
      rcases heuv with rfl | rfl
      · exact ⟨v, huv, him⟩
      · exact ⟨u, huv.symm, him.trans (by ext x; simp [or_comm])⟩
    obtain ⟨t, het, himage⟩ := ht
    have hsplit (x : S) : e * x = e ∨ e * x = t := by
      simpa [himage] using mem_image_mul e x
    have hetprod : e * t = t := (mem_image_iff_fixed he).mp (by simp [himage])
    have hsum := card_fibers het hsplit
    have htt : t * t = e ∨ t * t = t := by
      simpa only [← mul_assoc, hetprod] using hsplit (t * t)
    rcases htt with htt | htt
    · exact matches_of_group_image hn hbad he hproper hmax' het hetprod htt hsplit hsum
    · have hzero (x : S) : t * x = t := by
        have htx : t * x = t * (e * x) := by
          rw [← mul_assoc, mul_comm t e, hetprod]
        rcases hsplit x with hx | hx
        · rw [htx, hx, mul_comm t e, hetprod]
        · rw [htx, hx, htt]
      exact matches_of_absorbing hn hbad he hproper hmax' het hetprod hzero hsum
  · have hcard' : (image e).card ≤ 1 := by omega
    have hall : fiber e e = univ := by
      apply eq_univ_iff_forall.mpr
      intro x
      exact mem_fiber.mpr (card_le_one.mp hcard' (e * x) (mem_image_mul e x) e heIn)
    exact matches_of_large_fiber hn hbad he hproper hmax'
      (by rw [hall, card_univ]; omega)

end Proof_S_mo_504069

theorem OMA.solution : type_of% @OMA.S_mo_504069.main := by
  constructor
  · intro S _ _ hS
    obtain ⟨a, b, hab, x, y, hx, hy, h⟩ :=
      Proof_S_mo_504069.three_matches_of_card (S := S) (by omega)
    exact ⟨a, b, hab, 3, by decide, x, y, hx, hy, h⟩
  · intro S _ _ hS
    obtain ⟨a, b, hab, x, y, hx, hy, h⟩ :=
      Proof_S_mo_504069.three_matches_of_card (S := S) (by omega)
    exact ⟨a, b, hab, 3, by decide, x, y, hx, hy, h⟩
