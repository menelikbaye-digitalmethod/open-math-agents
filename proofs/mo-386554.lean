import OMAStatements.S_mo_386554

open CategoryTheory Opposite

namespace OMA.P_mo_386554

open OMA.S_mo_386554

universe u

section

variable (D : Finset ℕ → Subring ℚ) (hD : Monotone D)

/-- the ring `D s`, lifted to universe `u` -/
abbrev Rg (s : Finset ℕ) : CommRingCat.{u} := CommRingCat.of (ULift.{u} (D s))

/-- the inclusion `D s → ℚ` -/
def incl (s : Finset ℕ) : ULift.{u} (D s) →+* ℚ :=
  (D s).subtype.comp (ULift.ringEquiv : ULift.{u} (D s) ≃+* D s).toRingHom

lemma incl_injective (s : Finset ℕ) : Function.Injective (incl.{u} D s) := by
  intro x y h
  exact ULift.ext _ _ (Subtype.ext h)

/-- transition maps -/
def trans {s t : Finset ℕ} (h : s ≤ t) : ULift.{u} (D s) →+* ULift.{u} (D t) :=
  (ULift.ringEquiv : ULift.{u} (D t) ≃+* D t).symm.toRingHom.comp
    ((Subring.inclusion (hD h)).comp (ULift.ringEquiv : ULift.{u} (D s) ≃+* D s).toRingHom)

/-- transition maps in `CommRingCatᵒᵖ` -/
abbrev pm {s t : Finset ℕ} (h : s ≤ t) : op (Rg.{u} D t) ⟶ op (Rg.{u} D s) :=
  (CommRingCat.ofHom (trans.{u} D hD h)).op

lemma pm_comp {s t r : Finset ℕ} (h : s ≤ t) (h' : t ≤ r) :
    pm.{u} D hD h' ≫ pm D hD h = pm D hD (h.trans h') := by
  apply Quiver.Hom.unop_inj
  apply CommRingCat.hom_ext
  exact RingHom.ext fun _ => rfl

/-- the fiber functor: ring maps to `ℚ` landing in some `D s` -/
def fib : CommRingCat.{u}ᵒᵖ ⥤ Type u where
  obj X := {φ : X.unop →+* ℚ // ∃ s, ∀ a, φ a ∈ D s}
  map {X Y} f := TypeCat.ofHom fun φ => ⟨φ.1.comp f.unop.hom, φ.2.imp fun _ h _ => h _⟩
  map_id X := by ext φ; rfl
  map_comp f g := by ext φ; rfl

/-- corestriction -/
def corestr {A : CommRingCat.{u}} (φ : A →+* ℚ) {s : Finset ℕ} (hs : ∀ a, φ a ∈ D s) :
    A →+* ULift.{u} (D s) :=
  (ULift.ringEquiv : ULift.{u} (D s) ≃+* D s).symm.toRingHom.comp (φ.codRestrict (D s) hs)

/-- the canonical element -/
def gen (s : Finset ℕ) : (fib.{u} D).obj (op (Rg D s)) := ⟨incl D s, s, fun x => x.down.2⟩

lemma fib_map_pm {s t : Finset ℕ} (h : s ≤ t) :
    (fib.{u} D).map (pm D hD h) (gen D t) = gen D s :=
  Subtype.ext (RingHom.ext fun _ => rfl)

/-- the pro-system as a functor to the category of elements -/
def G : (Finset ℕ)ᵒᵖ ⥤ (fib.{u} D).Elements where
  obj s := (fib D).elementsMk (op (Rg D s.unop)) (gen D s.unop)
  map {s t} f := CategoryOfElements.homMk _ _ (pm D hD (leOfHom f.unop)) (fib_map_pm D hD _)
  map_id s := by
    apply Subtype.ext
    apply Quiver.Hom.unop_inj
    apply CommRingCat.hom_ext
    exact RingHom.ext fun _ => rfl
  map_comp f g := by
    apply Subtype.ext
    apply Quiver.Hom.unop_inj
    apply CommRingCat.hom_ext
    exact RingHom.ext fun _ => rfl

lemma G_initial : (G.{u} D hD).Initial := by
  apply Functor.initial_of_exists_of_isCofiltered
  · rintro ⟨X, φ, s, hs⟩
    exact ⟨op s, ⟨CategoryOfElements.homMk _ _ (CommRingCat.ofHom (corestr D φ hs)).op
      (Subtype.ext (RingHom.ext fun a => rfl))⟩⟩
  · intro d s u u'
    refine ⟨s, 𝟙 s, ?_⟩
    have : u = u' := by
      apply Subtype.ext
      apply Quiver.Hom.unop_inj
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      apply incl_injective D s.unop
      have h1 := congrArg (fun ψ => ψ.1 a) u.2
      have h2 := congrArg (fun ψ => ψ.1 a) u'.2
      exact h1.trans h2.symm
    rw [this]

include hD in
lemma isCofiltered_fib : IsCofiltered (fib.{u} D).Elements := by
  have := G_initial D hD
  exact IsCofiltered.of_initial (G D hD)

include hD in
lemma initiallySmall_fib : InitiallySmall.{u} (fib.{u} D).Elements := by
  have := G_initial D hD
  have : EssentiallySmall.{u} (Finset ℕ)ᵒᵖ := essentiallySmallSelf _
  exact initiallySmall_of_initial_of_essentiallySmall (G D hD)

/-- auxiliary topology: sieves which are covering for the pro-system -/
def Ktop : GrothendieckTopology CommRingCat.{u}ᵒᵖ where
  sieves X := {R | ∀ (s : Finset ℕ) (f : op (Rg.{u} D s) ⟶ X), ∃ (Y : CommRingCat.{u}ᵒᵖ)
    (g : Y ⟶ X) (_ : R g) (t : Finset ℕ) (h : s ≤ t) (a : op (Rg.{u} D t) ⟶ Y),
      a ≫ g = pm D hD h ≫ f}
  top_mem' X s f := ⟨_, f, trivial, s, le_rfl, pm D hD le_rfl, rfl⟩
  pullback_stable' X Y S h hS s f := by
    obtain ⟨Z, g, hg, t, hst, a, ha⟩ := hS s (f ≫ h)
    refine ⟨_, pm D hD hst ≫ f, ?_, t, hst, 𝟙 _, Category.id_comp _⟩
    show S ((pm D hD hst ≫ f) ≫ h)
    rw [Category.assoc, ← ha]
    exact S.downward_closed hg a
  transitive' X S hS R hR s f := by
    obtain ⟨Y, g, hg, t, hst, a, ha⟩ := hS s f
    obtain ⟨Z, k, hk, t', htt', b, hb⟩ := hR hg t a
    refine ⟨Z, k ≫ g, hk, t', hst.trans htt', b, ?_⟩
    rw [← Category.assoc, hb, Category.assoc, ha, ← Category.assoc, pm_comp]

lemma mem_Ktop {X : CommRingCat.{u}ᵒᵖ} (R : Sieve X) : R ∈ Ktop D hD X ↔
    ∀ (s : Finset ℕ) (f : op (Rg.{u} D s) ⟶ X), ∃ (Y : CommRingCat.{u}ᵒᵖ)
    (g : Y ⟶ X) (_ : R g) (t : Finset ℕ) (h : s ≤ t) (a : op (Rg.{u} D t) ⟶ Y),
      a ≫ g = pm D hD h ≫ f := Iff.rfl

variable (hI : ∀ s x, x ∈ D s → x ≠ 0 → ∃ t, s ≤ t ∧ x⁻¹ ∈ D t)

include hI in
lemma zariski_le : zariski.{u} ≤ Ktop D hD := by
  apply sInf_le
  intro A ι f hf
  rw [mem_Ktop]
  intro s f0
  have hex : ∃ i, incl D s (f0.unop.hom (f i)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hle : Ideal.span (Set.range f) ≤ RingHom.ker ((incl D s).comp f0.unop.hom) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hcon i
    rw [hf] at hle
    have h1 : (1 : A) ∈ RingHom.ker ((incl D s).comp f0.unop.hom) := hle Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨i, hi⟩ := hex
  obtain ⟨t, hst, hinv⟩ := hI s _ (f0.unop.hom (f i)).down.2 hi
  have hu : IsUnit (((trans D hD hst).comp f0.unop.hom) (f i)) := by
    refine IsUnit.of_mul_eq_one (ULift.up ⟨_, hinv⟩) ?_
    apply incl_injective D t
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ hi
  refine ⟨_, (CommRingCat.ofHom (algebraMap A (Localization.Away (f i)))).op,
    Sieve.ofArrows_mk _ _ i, t, hst,
    (CommRingCat.ofHom (IsLocalization.Away.lift (f i) hu)).op, ?_⟩
  apply Quiver.Hom.unop_inj
  apply CommRingCat.hom_ext
  exact IsLocalization.Away.lift_comp (f i) hu

include hD hI in
/-- the point of the big Zariski site attached to the pro-system `D` -/
noncomputable def mkPoint : GrothendieckTopology.Point.{u} zariski.{u} where
  fiber := fib D
  isCofiltered := isCofiltered_fib D hD
  initiallySmall := initiallySmall_fib D hD
  jointly_surjective {X} R hR x := by
    obtain ⟨φ, s, hs⟩ := x
    have hK : R ∈ Ktop D hD X := GrothendieckTopology.le_def.1 (zariski_le D hD hI) X hR
    obtain ⟨Y, g, hg, t, hst, a, ha⟩ := (mem_Ktop D hD R).1 hK s
      (CommRingCat.ofHom (corestr D φ hs)).op
    refine ⟨Y, g, hg, (fib D).map a (gen D t), ?_⟩
    rw [← Functor.map_comp_apply, ha]
    exact Subtype.ext (RingHom.ext fun _ => rfl)

end

/-- subrings `ℤ[1/n : n ∈ s]` -/
def Dsub (s : Finset ℕ) : Subring ℚ :=
  Subring.closure ((fun n : ℕ => ((n : ℚ))⁻¹) '' (s : Set ℕ))

lemma Dsub_mono : Monotone Dsub := fun _ _ h =>
  Subring.closure_mono (Set.image_mono (Finset.coe_subset.2 h))

lemma Dsub_bound (s : Finset ℕ) (M : ℕ) (hM : ∀ n ∈ s, 0 < n → n ∣ M) (x : ℚ)
    (hx : x ∈ Dsub s) : ∃ k : ℕ, ∃ z : ℤ, x * (M : ℚ) ^ k = z := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, rfl⟩ := hx
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; exact ⟨0, 0, by simp⟩
    · obtain ⟨c, hc⟩ := hM n (Finset.mem_coe.1 hn) hpos
      refine ⟨1, c, ?_⟩
      have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
      rw [pow_one, hc]
      push_cast
      field_simp
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨0, 1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, z, hz⟩ := hx
    obtain ⟨l, w, hw⟩ := hy
    refine ⟨k + l, z * M ^ l + w * M ^ k, ?_⟩
    push_cast
    rw [← hz, ← hw]
    ring
  | neg x _ hx =>
    obtain ⟨k, z, hz⟩ := hx
    exact ⟨k, -z, by push_cast; rw [← hz]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨k, z, hz⟩ := hx
    obtain ⟨l, w, hw⟩ := hy
    exact ⟨k + l, z * w, by push_cast; rw [← hz, ← hw]; ring⟩

lemma Dsub_inv (s : Finset ℕ) (x : ℚ) (_ : x ∈ Dsub s) (hx : x ≠ 0) :
    ∃ t, s ≤ t ∧ x⁻¹ ∈ Dsub t := by
  refine ⟨insert x.num.natAbs s, Finset.subset_insert _ _, ?_⟩
  have hmem : ((x.num.natAbs : ℕ) : ℚ)⁻¹ ∈ Dsub (insert x.num.natAbs s) :=
    Subring.subset_closure ⟨_, by simp, rfl⟩
  have hnum : (x.num : ℚ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.2 hx
  have habs : ((x.num.natAbs : ℕ) : ℚ) ^ 2 = (x.num : ℚ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have heq : x⁻¹ = ((x.den * x.num : ℤ) : ℚ) * (((x.num.natAbs : ℕ) : ℚ)⁻¹) ^ 2 := by
    rw [inv_pow, habs]
    conv_lhs => rw [← Rat.num_div_den x]
    have hden : (x.den : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [heq]
  exact Subring.mul_mem _ (intCast_mem _ _) (Subring.pow_mem _ hmem _)

lemma fp_bounded (A : CommRingCat.{u}) [Algebra.FiniteType ℤ A] (φ : A →+* ℚ) :
    ∃ s, ∀ a, φ a ∈ Dsub s := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := ℤ) (A := A)
  refine ⟨S.image (fun a => (φ a).den), fun a => ?_⟩
  have ha : a ∈ Algebra.adjoin ℤ (S : Set A) := by rw [hS]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    have hden : (((φ x).den : ℕ) : ℚ)⁻¹ ∈ Dsub (S.image fun a => (φ a).den) :=
      Subring.subset_closure ⟨(φ x).den,
        Finset.mem_coe.2 (Finset.mem_image_of_mem (fun a => (φ a).den) (Finset.mem_coe.1 hx)),
        rfl⟩
    rw [← Rat.num_div_den (φ x), div_eq_mul_inv]
    exact Subring.mul_mem _ (intCast_mem _ _) hden
  | algebraMap r =>
    rw [algebraMap_int_eq, eq_intCast, map_intCast]
    exact intCast_mem _ r
  | add x y _ _ hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact Subring.mul_mem _ hx hy

lemma not_bounded (φ : ULift.{u} ℚ →+* ℚ) : ¬ ∃ s, ∀ a, φ a ∈ Dsub s := by
  rintro ⟨s, hs⟩
  have hψ : φ.comp (ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ).symm.toRingHom = RingHom.id ℚ :=
    RingHom.ext_rat _ _
  set M := (s.sup id).factorial with hMdef
  have hMpos : 0 < M := Nat.factorial_pos _
  have hval : φ (ULift.up ((M + 1 : ℚ))⁻¹) = ((M + 1 : ℚ))⁻¹ :=
    RingHom.congr_fun hψ ((M + 1 : ℚ))⁻¹
  obtain ⟨k, z, hz⟩ := Dsub_bound s M
    (fun n hn hpos => Nat.dvd_factorial hpos (Finset.le_sup (f := id) hn)) _
    (hs (ULift.up ((M + 1 : ℚ))⁻¹))
  rw [hval] at hz
  have h1 : ((M : ℚ) + 1) ≠ 0 := by positivity
  have hq : ((M : ℚ)) ^ k = (z : ℚ) * (M + 1) := by
    rw [← hz]
    field_simp
  have hz' : (M : ℤ) ^ k = z * (M + 1) := by exact_mod_cast hq
  have hdvd : ((M : ℤ) + 1) ∣ (M : ℤ) ^ k := ⟨z, by rw [hz']; ring⟩
  have hcop : IsCoprime ((M : ℤ) + 1) ((M : ℤ) ^ k) := by
    apply IsCoprime.pow_right
    exact ⟨1, -1, by ring⟩
  have hunit := hcop.isUnit_of_dvd hdvd
  rcases Int.isUnit_iff.1 hunit with h | h <;> omega

theorem main' : ∃ Φ₁ Φ₂ : GrothendieckTopology.Point.{u} zariski.{u},
    Nonempty (IsFP.{u}.ι ⋙ Φ₁.fiber ≅ IsFP.{u}.ι ⋙ Φ₂.fiber) ∧ IsEmpty (Φ₁ ≅ Φ₂) := by
  refine ⟨mkPoint (fun _ => ⊤) (fun _ _ _ => le_rfl)
      (fun s _ _ _ => ⟨s, le_rfl, Subring.mem_top _⟩),
    mkPoint Dsub Dsub_mono Dsub_inv, ⟨NatIso.ofComponents (fun X => Equiv.toIso ?_) ?_⟩,
    ⟨fun e => ?_⟩⟩
  · haveI : Algebra.FinitePresentation ℤ X.obj.unop := X.property
    exact
      { toFun := fun φ => ⟨φ.1, fp_bounded X.obj.unop φ.1⟩
        invFun := fun φ => ⟨φ.1, ∅, fun _ => Subring.mem_top _⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · intro X Y f
    ext φ
    apply Subtype.ext
    rfl
  · let X : CommRingCat.{u}ᵒᵖ := op (CommRingCat.of (ULift.{u} ℚ))
    let x : (fib.{u} (fun _ => ⊤)).obj X :=
      ⟨(ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ).toRingHom, ∅, fun _ => Subring.mem_top _⟩
    obtain ⟨y, hy⟩ := e.inv.hom.app X x
    exact not_bounded y hy

end OMA.P_mo_386554

theorem OMA.solution : type_of% @OMA.S_mo_386554.main := OMA.P_mo_386554.main'
