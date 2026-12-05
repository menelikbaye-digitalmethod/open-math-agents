import OMAStatements.S_mo_456997

namespace OMA.S_mo_456997

open Finsupp

private theorem linear_ext_one {I M : Type} [AddCommGroup M]
    {f g : (I →₀ ℤ) →ₗ[ℤ] M} (h : ∀ i, f (single i 1) = g (single i 1)) : f = g := by
  apply Finsupp.lhom_ext
  intro i n
  have hn : single i n = n • (single i (1 : ℤ)) := by simp
  rw [hn, f.map_smul, g.map_smul, h]

private theorem lift_single_one {I M : Type} [AddCommGroup M]
    (f : I → M) (i : I) : Finsupp.lift M ℤ I f (single i 1) = f i := by
  rw [Finsupp.lift_apply, Finsupp.sum_single_index (zero_smul ℤ (f i))]
  exact one_smul ℤ (f i)

private theorem d_single {Q : Type} [Group Q] (g h : Q) :
    d (single (g, h) 1) = single h 1 - single (g * h) 1 + single g 1 := by
  change groupHomology.d₂₁ (trivialZ Q) _ = _
  exact groupHomology.d₂₁_single (A := trivialZ Q) (g, h) (1 : ℤ)

private theorem d_three {Q : Type} [Group Q] (g h j : Q) :
    groupHomology.d₃₂ (trivialZ Q) (single (g, h, j) 1) =
      single (h, j) 1 - single (g * h, j) 1 + single (g, h * j) 1 - single (g, h) 1 := by
  exact groupHomology.d₃₂_single (A := trivialZ Q) (g, h, j) (1 : ℤ)

private theorem bar_cocycle {Q : Type} [Group Q] (g h j : Q) :
    pairClass (g * h) j + pairClass g h = pairClass h j + pairClass g (h * j) := by
  have hzero : barClass Q (groupHomology.d₃₂ (trivialZ Q) (single (g, h, j) 1)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
  rw [d_three, map_sub, map_add, map_sub] at hzero
  dsimp only [pairClass]
  apply sub_eq_zero.mp
  convert neg_eq_zero.mpr hzero using 1; abel

private theorem pair_one_left {Q : Type} [Group Q] (g : Q) :
    pairClass (1 : Q) g = pairClass 1 1 := by
  have h := bar_cocycle (1 : Q) 1 g
  simpa only [one_mul, add_left_cancel_iff] using h.symm

private theorem pair_one_right {Q : Type} [Group Q] (g : Q) :
    pairClass g (1 : Q) = pairClass 1 1 := by
  have h := bar_cocycle g (1 : Q) 1
  simpa only [mul_one, add_right_cancel_iff] using h

private noncomputable def dbar {Q : Type} [Group Q] : Bar Q →ₗ[ℤ] C1 Q :=
  (B (Q := Q)).liftQ d (groupHomology.boundaries₂_le_cycles₂ (trivialZ Q))

private theorem dbar_class {Q : Type} [Group Q] (z : C2 Q) :
    dbar (barClass Q z) = d z := rfl

private theorem dbar_normal {Q : Type} [Group Q] (g h : Q) :
    dbar (pairClass g h - pairClass (1 : Q) 1) =
      (single g 1 - single 1 1) + (single h 1 - single 1 1) -
        (single (g * h) 1 - single 1 1) := by
  simp only [map_sub, pairClass, dbar_class, d_single, one_mul]
  abel

private noncomputable def barLift {Q M : Type} [Group Q] [AddCommGroup M]
    (c : Q × Q → M)
    (hc : ∀ g h j, c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j)) :
    Bar Q →ₗ[ℤ] M :=
  (B (Q := Q)).liftQ (Finsupp.lift M ℤ _ c) (by
    have hz : (Finsupp.lift M ℤ _ c).comp (groupHomology.d₃₂ (trivialZ Q)).hom = 0 := by
      apply linear_ext_one
      rintro ⟨g, h, j⟩
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      change Finsupp.lift M ℤ _ c (groupHomology.d₃₂ (trivialZ Q) _) = 0
      rw [d_three, map_sub, map_add, map_sub]
      simp only [lift_single_one]
      have h := hc g h j
      rw [← sub_eq_zero] at h
      convert neg_eq_zero.mpr h using 1; abel
    rintro _ ⟨z, rfl⟩
    exact LinearMap.congr_fun hz z)

private theorem barLift_class {Q M : Type} [Group Q] [AddCommGroup M]
    (c : Q × Q → M) (hc : ∀ g h j, c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j))
    (z : C2 Q) : barLift c hc (barClass Q z) = Finsupp.lift M ℤ _ c z := rfl

private theorem barLift_pair {Q M : Type} [Group Q] [AddCommGroup M]
    (c : Q × Q → M) (hc : ∀ g h j, c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j))
    (g h : Q) : barLift c hc (pairClass g h) = c (g, h) := by
  rw [pairClass, barLift_class, lift_single_one]

private theorem bar_ext {Q M : Type} [Group Q] [AddCommGroup M]
    {f g : Bar Q →ₗ[ℤ] M} (h : ∀ x y, f (pairClass x y) = g (pairClass x y)) : f = g := by
  apply LinearMap.ext
  intro b
  obtain ⟨z, rfl⟩ := (B (Q := Q)).mkQ_surjective b
  have he : f.comp (barClass Q) = g.comp (barClass Q) := by
    apply linear_ext_one
    rintro ⟨x, y⟩
    exact h x y
  exact LinearMap.congr_fun he z

end OMA.S_mo_456997

namespace OMA.S_mo_456997

open Finsupp

private noncomputable def normalizedPair {Q : Type} [Group Q] (g h : Q) : Bar Q :=
  pairClass g h - pairClass (1 : Q) 1

private theorem normalized_left {Q : Type} [Group Q] (g : Q) :
    normalizedPair 1 g = 0 := by
  simp [normalizedPair, pair_one_left]

private theorem normalized_right {Q : Type} [Group Q] (g : Q) :
    normalizedPair g 1 = 0 := by
  simp [normalizedPair, pair_one_right]

private theorem normalized_cocycle {Q : Type} [Group Q] (g h j : Q) :
    normalizedPair (g * h) j + normalizedPair g h =
      normalizedPair h j + normalizedPair g (h * j) := by
  unfold normalizedPair
  have hc := bar_cocycle g h j
  rw [← sub_eq_zero] at hc ⊢
  convert hc using 1; abel

/-- The twisted product for the normalized bar pair class with values in `C₂/B₂`. -/
private structure BarGroup (Q : Type) [Group Q] where
  value : Bar Q
  base : Q

private theorem barGroup_ext {Q : Type} [Group Q] {a b : BarGroup Q}
    (hv : a.value = b.value) (hb : a.base = b.base) : a = b := by
  cases a
  cases b
  cases hv
  cases hb
  rfl

private noncomputable instance {Q : Type} [Group Q] : Group (BarGroup Q) := by
  letI : One (BarGroup Q) := ⟨⟨0, 1⟩⟩
  letI : Mul (BarGroup Q) := ⟨fun a b =>
    ⟨a.value + b.value + normalizedPair a.base b.base, a.base * b.base⟩⟩
  letI : Inv (BarGroup Q) := ⟨fun a =>
    ⟨-a.value - normalizedPair a.base⁻¹ a.base, a.base⁻¹⟩⟩
  apply Group.ofLeftAxioms
  · intro a b c
    apply barGroup_ext
    · change a.value + b.value + normalizedPair a.base b.base + c.value +
        normalizedPair (a.base * b.base) c.base =
        a.value + (b.value + c.value + normalizedPair b.base c.base) +
          normalizedPair a.base (b.base * c.base)
      have h := normalized_cocycle a.base b.base c.base
      rw [← sub_eq_zero] at h ⊢
      convert h using 1; abel
    · exact mul_assoc _ _ _
  · intro a
    apply barGroup_ext
    · change (0 : Bar Q) + a.value + normalizedPair 1 a.base = a.value
      simp [normalized_left]
    · exact one_mul _
  · intro a
    apply barGroup_ext
    · change -a.value - normalizedPair a.base⁻¹ a.base + a.value +
        normalizedPair a.base⁻¹ a.base = 0
      abel
    · exact inv_mul_cancel _

private theorem barGroup_mul_value {Q : Type} [Group Q] (a b : BarGroup Q) :
    (a * b).value = a.value + b.value + normalizedPair a.base b.base := rfl

private theorem barGroup_mul_base {Q : Type} [Group Q] (a b : BarGroup Q) :
    (a * b).base = a.base * b.base := rfl

private noncomputable def barGroupBase {Q : Type} [Group Q] : BarGroup Q →* Q where
  toFun := BarGroup.base
  map_one' := rfl
  map_mul' := barGroup_mul_base

private theorem barGroup_central {Q : Type} [Group Q] (a b : BarGroup Q) (ha : a.base = 1) :
    Commute a b := by
  change a * b = b * a
  have hab : (a * b).value = (b * a).value := by
    rw [barGroup_mul_value, barGroup_mul_value, ha, normalized_left, normalized_right]
    abel
  have hbase : (a * b).base = (b * a).base := by
    simp [barGroup_mul_base, ha]
  exact barGroup_ext hab hbase

private noncomputable def barGroupBoundary {Q : Type} [Group Q] :
    BarGroup Q →* Multiplicative (C1 Q) where
  toFun a := Multiplicative.ofAdd (dbar a.value + (single a.base 1 - single 1 1))
  map_one' := by
    change Multiplicative.ofAdd (dbar (0 : Bar Q) + (single (1 : Q) 1 - single 1 1)) = 1
    simp
  map_mul' a b := by
    apply Multiplicative.ofAdd.injective
    change dbar (a * b).value + (single (a * b).base 1 - single 1 1) =
      dbar a.value + (single a.base 1 - single 1 1) +
        (dbar b.value + (single b.base 1 - single 1 1))
    rw [barGroup_mul_value, barGroup_mul_base, map_add, map_add, normalizedPair, dbar_normal]
    abel

section Presentation

variable {X : Type} (R : Subgroup (F X)) [R.Normal]

private noncomputable def freeBarLift : F X →* BarGroup (G X R) :=
  FreeGroup.lift (fun x => ⟨0, QuotientGroup.mk' R (FreeGroup.of x)⟩)

private theorem freeBarLift_base (w : F X) :
    (freeBarLift R w).base = QuotientGroup.mk' R w := by
  change (barGroupBase.comp (freeBarLift R)) w = _
  calc
    (barGroupBase.comp (freeBarLift R)) w =
        FreeGroup.lift (fun x => QuotientGroup.mk' R (FreeGroup.of x)) w :=
      FreeGroup.lift_unique _ (fun x => by
        change (freeBarLift R (FreeGroup.of x)).base = _
        rw [freeBarLift, FreeGroup.lift_apply_of])
    _ = _ := (FreeGroup.lift_unique (QuotientGroup.mk' R) (fun _ => rfl)).symm

/-- The free lift kills commutators with relators because the bar kernel is central. -/
private noncomputable def extensionBarLift : E X R →* BarGroup (G X R) :=
  QuotientGroup.lift _ (freeBarLift R) (by
    apply Subgroup.commutator_le.mpr
    intro r hr w _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact barGroup_central _ _ (by
      rw [freeBarLift_base]
      exact (QuotientGroup.eq_one_iff r).mpr hr))

private theorem extensionBarLift_base (e : E X R) :
    (extensionBarLift R e).base = step R e := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective ⁅R, (⊤ : Subgroup (F X))⁆ e
  exact freeBarLift_base R w

private noncomputable def fromKernel : letI := kernelAddCommGroup R
    KA R →ₗ[ℤ] Bar (G X R) :=
  letI := kernelAddCommGroup R
  AddMonoidHom.toIntLinearMap {
    toFun := fun t => (extensionBarLift R (t.toMul : E X R)).value
    map_zero' := by
      change (extensionBarLift R 1).value = 0
      rw [map_one]
      rfl
    map_add' := by
      intro a b
      change (extensionBarLift R ((a.toMul : E X R) * b.toMul)).value =
        (extensionBarLift R (a.toMul : E X R)).value +
          (extensionBarLift R (b.toMul : E X R)).value
      rw [map_mul, barGroup_mul_value, extensionBarLift_base, extensionBarLift_base]
      rw [show step R a.toMul = 1 from a.toMul.property, normalized_left, add_zero]
  }

private theorem fromKernel_boundary (hR : R ≤ commutator (F X)) (t : KA R) :
    dbar (fromKernel R t) = 0 := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective ⁅R, (⊤ : Subgroup (F X))⁆
    (t.toMul : E X R)
  have hr : w ∈ R := (QuotientGroup.eq_one_iff w).mp (by
    change step R (QuotientGroup.mk' ⁅R, (⊤ : Subgroup (F X))⁆ w) = 1
    rw [hw]
    exact t.toMul.property)
  have hwbase : (freeBarLift R w).base = 1 := by
    rw [freeBarLift_base]
    exact (QuotientGroup.eq_one_iff w).mpr hr
  have hz := Abelianization.commutator_subset_ker
    (barGroupBoundary.comp (freeBarLift R)) (hR hr)
  change Multiplicative.ofAdd
    (dbar (freeBarLift R w).value + (single (freeBarLift R w).base 1 - single 1 1)) = 1 at hz
  rw [hwbase, sub_self, add_zero] at hz
  apply Multiplicative.ofAdd.injective
  change Multiplicative.ofAdd (dbar (extensionBarLift R (t.toMul : E X R)).value) = 1
  rw [← hw]
  exact hz

end Presentation

end OMA.S_mo_456997

namespace OMA.S_mo_456997

open Finsupp

section Comparison

variable {X : Type} (R : Subgroup (F X)) [R.Normal]

local instance : AddCommGroup (KA R) := kernelAddCommGroup R

private theorem sectionF_one : sectionF R 1 = 1 := by
  classical
  simp [sectionF]

private theorem sectionE_one : sectionE R 1 = 1 := by
  change QuotientGroup.mk' _ (sectionF R 1) = 1
  rw [sectionF_one, map_one]

private theorem step_sectionE (g : G X R) : step R (sectionE R g) = g :=
  (sectionE R).rightInverse_rightHom g

private theorem factor_section (g h : G X R) :
    ((sectionFactor R g h).toMul : E X R) * sectionE R (g * h) =
      sectionE R g * sectionE R h := by
  change (_ * (sectionE R (g * h))⁻¹) * sectionE R (g * h) = _
  rw [inv_mul_cancel_right]

private theorem factor_one (g : G X R) : sectionFactor R 1 g = 0 := by
  apply Subtype.ext
  change sectionE R 1 * sectionE R g * (sectionE R (1 * g))⁻¹ = 1
  rw [sectionE_one, one_mul, one_mul, mul_inv_cancel]

private theorem factor_cocycle (g h j : G X R) :
    sectionFactor R (g * h) j + sectionFactor R g h =
      sectionFactor R h j + sectionFactor R g (h * j) := by
  apply Subtype.ext
  let i (a : KA R) : E X R := a.toMul
  change i (sectionFactor R (g * h) j) * i (sectionFactor R g h) =
    i (sectionFactor R h j) * i (sectionFactor R g (h * j))
  apply mul_right_cancel (b := sectionE R (g * (h * j)))
  rw [← mul_assoc g h j]
  calc
    (i (sectionFactor R (g * h) j) * i (sectionFactor R g h)) *
        sectionE R (g * h * j) =
        i (sectionFactor R g h) *
          (i (sectionFactor R (g * h) j) * sectionE R (g * h * j)) := by
      rw [(kernelCommute R (sectionFactor R (g * h) j).toMul _).eq, mul_assoc]
    _ = (sectionE R g * sectionE R h) * sectionE R j := by
      rw [show i (sectionFactor R (g * h) j) * sectionE R (g * h * j) =
        sectionE R (g * h) * sectionE R j from factor_section R (g * h) j,
        ← mul_assoc, show i (sectionFactor R g h) * sectionE R (g * h) =
          sectionE R g * sectionE R h from factor_section R g h]
    _ = sectionE R g * (sectionE R h * sectionE R j) := mul_assoc _ _ _
    _ = (i (sectionFactor R h j) * i (sectionFactor R g (h * j))) *
        sectionE R (g * h * j) := by
      rw [mul_assoc g h j, mul_assoc,
        show i (sectionFactor R g (h * j)) * sectionE R (g * (h * j)) =
          sectionE R g * sectionE R (h * j) from factor_section R g (h * j),
        ← factor_section R h j, ← mul_assoc (sectionE R g),
        ← mul_assoc (i (sectionFactor R h j))]
      rw [(kernelCommute R (sectionFactor R h j).toMul (sectionE R g)).eq]

private noncomputable def toKernel : Bar (G X R) →ₗ[ℤ] KA R :=
  barLift (fun p => sectionFactor R p.1 p.2) (factor_cocycle R)

private theorem toKernel_pair (g h : G X R) :
    toKernel R (pairClass g h) = sectionFactor R g h :=
  barLift_pair _ _ _ _

private theorem toKernel_normal (g h : G X R) :
    toKernel R (normalizedPair g h) = sectionFactor R g h := by
  rw [normalizedPair, map_sub, toKernel_pair, toKernel_pair, factor_one, sub_zero]

private noncomputable def barGroupToExtension : BarGroup (G X R) →* E X R where
  toFun a := (toKernel R a.value).toMul * sectionE R a.base
  map_one' := by
    change (toKernel R 0).toMul.val * sectionE R 1 = 1
    rw [map_zero, sectionE_one]
    rfl
  map_mul' a b := by
    rw [barGroup_mul_value, barGroup_mul_base, (toKernel R).map_add,
      (toKernel R).map_add, toKernel_normal]
    let s := sectionE R
    let i (t : KA R) : E X R := t.toMul
    let p := i (toKernel R a.value)
    let q := i (toKernel R b.value)
    change ((p * q) * i (sectionFactor R a.base b.base)) * s (a.base * b.base) =
      (p * s a.base) * (q * s b.base)
    calc
      _ = (p * q) * (s a.base * s b.base) := by
        rw [mul_assoc, show i (sectionFactor R a.base b.base) * s (a.base * b.base) =
          s a.base * s b.base from factor_section R a.base b.base]
      _ = p * (q * s a.base) * s b.base := by simp only [mul_assoc]
      _ = _ := by
        rw [(kernelCommute R (toKernel R b.value).toMul (s a.base)).eq]
        simp only [mul_assoc, q, i]

private theorem barGroupToExtension_base (b : BarGroup (G X R)) :
    step R (barGroupToExtension R b) = b.base := by
  change step R ((toKernel R b.value).toMul.val * sectionE R b.base) = _
  rw [map_mul, step_sectionE, show step R (toKernel R b.value).toMul = 1 from
    (toKernel R b.value).toMul.property, one_mul]

private noncomputable def freeLiftDifference : F X →* K R where
  toFun w := ⟨barGroupToExtension R (freeBarLift R w) *
      (QuotientGroup.mk' ⁅R, (⊤ : Subgroup (F X))⁆ w)⁻¹, by
    change step R (_ * _⁻¹) = 1
    rw [map_mul, map_inv, barGroupToExtension_base, freeBarLift_base]
    change QuotientGroup.mk' R w * (QuotientGroup.mk' R w)⁻¹ = 1
    simp⟩
  map_one' := by
    apply Subtype.ext
    change barGroupToExtension R (freeBarLift R 1) *
      (QuotientGroup.mk' ⁅R, (⊤ : Subgroup (F X))⁆ 1)⁻¹ = 1
    simp
  map_mul' x y := by
    apply Subtype.ext
    let p := QuotientGroup.mk' ⁅R, (⊤ : Subgroup (F X))⁆
    let f := (barGroupToExtension R).comp (freeBarLift R)
    change f (x * y) * (p (x * y))⁻¹ = (f x * (p x)⁻¹) * (f y * (p y)⁻¹)
    have h := kernelCommute R
      ⟨f y * (p y)⁻¹, by
        change step R (_ * _⁻¹) = 1
        rw [map_mul, map_inv]
        have he : step R (f y) = step R (p y) := by
          change step R (barGroupToExtension R (freeBarLift R y)) = QuotientGroup.mk' R y
          rw [barGroupToExtension_base, freeBarLift_base]
        rw [he, mul_inv_cancel]⟩ (p x)⁻¹
    change (f y * (p y)⁻¹) * (p x)⁻¹ = (p x)⁻¹ * (f y * (p y)⁻¹) at h
    rw [map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc (f y), h, ← mul_assoc]

/-- The two lifts to the given extension differ by a homomorphism into its central kernel.
It kills the relators since they lie in the commutator subgroup of the free group. -/
private theorem toKernel_fromKernel (hR : R ≤ commutator (F X)) (t : KA R) :
    toKernel R (fromKernel R t) = t := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective ⁅R, (⊤ : Subgroup (F X))⁆
    (t.toMul : E X R)
  have hr : w ∈ R := (QuotientGroup.eq_one_iff w).mp (by
    change step R (QuotientGroup.mk' ⁅R, (⊤ : Subgroup (F X))⁆ w) = 1
    rw [hw]
    exact t.toMul.property)
  letI := kernelCommGroup R
  have hz := Abelianization.commutator_subset_ker (freeLiftDifference R) (hR hr)
  change freeLiftDifference R w = 1 at hz
  have hz' := congrArg Subtype.val hz
  change barGroupToExtension R (freeBarLift R w) *
    (QuotientGroup.mk' ⁅R, (⊤ : Subgroup (F X))⁆ w)⁻¹ = 1 at hz'
  have hf := mul_inv_eq_one.mp hz'
  have ht : (extensionBarLift R (t.toMul : E X R)).base = 1 :=
    (extensionBarLift_base R _).trans t.toMul.property
  apply Subtype.ext
  change (toKernel R (extensionBarLift R (t.toMul : E X R)).value).toMul.val = _
  calc
    _ = barGroupToExtension R (extensionBarLift R (t.toMul : E X R)) := by
      change _ = _ * sectionE R (extensionBarLift R (t.toMul : E X R)).base
      rw [ht, sectionE_one, mul_one]
    _ = _ := by
      rw [← hw]
      exact hf.trans hw

private noncomputable def sectionCoordinate (g : G X R) : Bar (G X R) :=
  (extensionBarLift R (sectionE R g)).value

private theorem fromKernel_on_pair (g h : G X R) :
    fromKernel R (toKernel R (pairClass g h)) =
      pairClass g h - pairClass 1 1 +
        (sectionCoordinate R g + sectionCoordinate R h - sectionCoordinate R (g * h)) := by
  rw [toKernel_pair]
  have he := congrArg BarGroup.value (congrArg (extensionBarLift R) (factor_section R g h))
  simp only [map_mul, barGroup_mul_value, extensionBarLift_base, step_sectionE,
    show step R (sectionFactor R g h).toMul = 1 from (sectionFactor R g h).toMul.property,
    normalized_left, add_zero] at he
  change fromKernel R (sectionFactor R g h) + sectionCoordinate R (g * h) =
     sectionCoordinate R g + sectionCoordinate R h + normalizedPair g h at he
  rw [normalizedPair] at he
  have hh := congrArg (fun y => y - sectionCoordinate R (g * h)) he
  convert hh using 1 <;> first | rfl | abel

private noncomputable def coordinateCorrection : C1 (G X R) →ₗ[ℤ] Bar (G X R) :=
  Finsupp.lift _ ℤ _ (fun g => sectionCoordinate R g - pairClass 1 1)

/-- In the other order, the composite differs from the identity by a map through
the bar boundary. The correction records the coordinates of the chosen section. -/
private theorem fromKernel_toKernel_formula :
    (fromKernel R).comp (toKernel R) =
      LinearMap.id + (coordinateCorrection R).comp dbar := by
  apply bar_ext
  intro g h
  change fromKernel R (toKernel R (pairClass g h)) =
    pairClass g h + coordinateCorrection R (dbar (pairClass g h))
  rw [fromKernel_on_pair, pairClass, dbar_class, d_single, map_add, map_sub]
  simp only [coordinateCorrection, lift_single_one]
  abel

private theorem fromKernel_toKernel_cycle (z : cycles (G X R)) :
    fromKernel R (toKernel R (barClass _ z.val)) = barClass _ z.val := by
  have hz : d z.val = 0 := z.property
  have h := LinearMap.congr_fun (fromKernel_toKernel_formula R) (barClass _ z.val)
  change _ = barClass _ z.val + coordinateCorrection R (dbar (barClass _ z.val)) at h
  rwa [dbar_class, hz, map_zero, add_zero] at h

end Comparison

end OMA.S_mo_456997

namespace OMA.S_mo_456997

open Finsupp

private theorem map_eq_of_ker_le {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℤ U] [Module ℤ V] [Module ℤ W]
    (p : U →ₗ[ℤ] V) (f : U →ₗ[ℤ] W) (hf : LinearMap.ker p ≤ LinearMap.ker f)
    {a b : U} (hab : p a = p b) : f a = f b := by
  have hz : a - b ∈ LinearMap.ker p := by
    change p (a - b) = 0
    rw [p.map_sub, hab, sub_self]
  have h : f (a - b) = 0 := hf hz
  rw [f.map_sub, sub_eq_zero] at h
  exact h

private noncomputable def linearDesc {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℤ U] [Module ℤ V] [Module ℤ W]
    (p : U →ₗ[ℤ] V) (hp : Function.Surjective p)
    (f : U →ₗ[ℤ] W) (hf : LinearMap.ker p ≤ LinearMap.ker f) : V →ₗ[ℤ] W := by
  let s := Function.surjInv hp
  have hs (x : V) : p (s x) = x := Function.rightInverse_surjInv hp x
  refine { toFun := fun x => f (s x), map_add' := ?_, map_smul' := ?_ }
  · intro x y
    rw [← f.map_add]
    apply map_eq_of_ker_le p f hf
    rw [p.map_add, hs, hs, hs]
  · intro a x
    rw [← f.map_smulₛₗ]
    apply map_eq_of_ker_le p f hf
    rw [p.map_smulₛₗ, hs, hs, RingHom.id_apply]

private theorem linearDesc_apply {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℤ U] [Module ℤ V] [Module ℤ W]
    (p : U →ₗ[ℤ] V) (hp : Function.Surjective p)
    (f : U →ₗ[ℤ] W) (hf : LinearMap.ker p ≤ LinearMap.ker f) (u : U) :
    linearDesc p hp f hf (p u) = f u := by
  change f (Function.surjInv hp (p u)) = f u
  exact map_eq_of_ker_le p f hf (Function.rightInverse_surjInv hp (p u))

private theorem homologyClass_surj {Q : Type} [Group Q] :
    Function.Surjective (homologyClass (Q := Q)) := by
  intro x
  induction x using groupHomology.H2_induction_on
  exact ⟨_, rfl⟩

private noncomputable def homologyToBar {Q : Type} [Group Q] : H Q →ₗ[ℤ] Bar Q :=
  linearDesc homologyClass homologyClass_surj
    ((barClass Q).comp (cycles Q).subtype)
    (by
      intro z hz
      exact (Submodule.Quotient.mk_eq_zero _).mpr (groupHomology.H2π_eq_zero_iff z |>.mp hz))

private theorem homologyToBar_apply {Q : Type} [Group Q] (z : cycles Q) :
    homologyToBar (homologyClass z) = barClass Q z.val :=
  linearDesc_apply _ _ _ _ z

private theorem homologyToBar_injective {Q : Type} [Group Q] :
    Function.Injective (homologyToBar (Q := Q)) := by
  apply (LinearMap.ker_eq_bot.mp _)
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨z, rfl⟩ := homologyClass_surj x
  change homologyToBar (homologyClass z) = 0 at hx
  rw [homologyToBar_apply] at hx
  exact (groupHomology.H2π_eq_zero_iff z).mpr ((Submodule.Quotient.mk_eq_zero _).mp hx)

section Cohomology

variable {X : Type} (R : Subgroup (F X)) [R.Normal]

local instance : AddCommGroup (KA R) := kernelAddCommGroup R

private theorem cocycle_iff (c : G X R × G X R → KA R) :
    c ∈ groupCohomology.cocycles₂ (coeff R) ↔
      ∀ g h j : G X R, c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j) :=
  groupCohomology.mem_cocycles₂_iff (A := coeff R) c

private noncomputable def extensionCocycle : groupCohomology.cocycles₂ (coeff R) :=
  ⟨fun p => sectionFactor R p.1 p.2, (cocycle_iff R _).mpr (factor_cocycle R)⟩

private noncomputable def hopfMap : H (G X R) →ₗ[ℤ] KA R :=
  (toKernel R).comp homologyToBar

private theorem hopfMap_apply (z : cycles (G X R)) :
    hopfMap R (homologyClass z) = toKernel R (barClass _ z.val) := by
  rw [hopfMap, LinearMap.comp_apply, homologyToBar_apply]

private theorem fromKernel_cycleLift (hR : R ≤ commutator (F X)) (t : KA R) :
    ∃ z : cycles (G X R), barClass _ z.val = fromKernel R t := by
  obtain ⟨z, hz⟩ := (B (Q := G X R)).mkQ_surjective (fromKernel R t)
  refine ⟨⟨z, ?_⟩, hz⟩
  change d z = 0
  rw [← dbar_class, hz]
  exact fromKernel_boundary R hR t

private theorem hopfMap_bijective (hR : R ≤ commutator (F X)) :
    Function.Bijective (hopfMap R) := by
  constructor
  · intro x y h
    obtain ⟨zx, rfl⟩ := homologyClass_surj x
    obtain ⟨zy, rfl⟩ := homologyClass_surj y
    rw [hopfMap_apply, hopfMap_apply] at h
    apply homologyToBar_injective
    rw [homologyToBar_apply zx, homologyToBar_apply zy]
    have hh := congrArg (fromKernel R) h
    rwa [fromKernel_toKernel_cycle R zx, fromKernel_toKernel_cycle R zy] at hh
  · intro t
    obtain ⟨z, hz⟩ := fromKernel_cycleLift R hR t
    refine ⟨homologyClass z, ?_⟩
    rw [hopfMap_apply, hz, toKernel_fromKernel R hR]

private noncomputable def evaluateBar :
    groupCohomology.cocycles₂ (coeff R) →ₗ[ℤ] (Bar (G X R) →ₗ[ℤ] KA R) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun c => barLift c.val ((cocycle_iff R _).mp c.property)
    map_zero' := by
      apply bar_ext
      intros
      rw [barLift_pair]
      rfl
    map_add' := by
      intro a b
      apply bar_ext
      intro g h
      change barLift (a + b).val _ (pairClass g h) =
        barLift a.val _ (pairClass g h) + barLift b.val _ (pairClass g h)
      rw [barLift_pair, barLift_pair, barLift_pair]
      rfl
  }

private theorem evaluateBar_pair (c : groupCohomology.cocycles₂ (coeff R)) (g h : G X R) :
    evaluateBar R c (pairClass g h) = c.val (g, h) :=
  barLift_pair c.val ((cocycle_iff R _).mp c.property) g h

private theorem evaluateBar_class (c : groupCohomology.cocycles₂ (coeff R)) (z : C2 (G X R)) :
    evaluateBar R c (barClass _ z) = Finsupp.lift (KA R) ℤ _ c.val z := rfl

private noncomputable def evaluateCycles :
    groupCohomology.cocycles₂ (coeff R) →ₗ[ℤ] (H (G X R) →ₗ[ℤ] KA R) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun c => (evaluateBar R c).comp homologyToBar
    map_zero' := by simp
    map_add' := by
      intro a b
      simp [LinearMap.add_comp]
  }

private theorem coboundary_evaluateBar
    (c : groupCohomology.cocycles₂ (coeff R))
    (b : G X R → KA R) (hb : (groupCohomology.d₁₂ (coeff R)) b = c.val) :
    evaluateBar R c = (Finsupp.lift (KA R) ℤ _ b).comp dbar := by
  apply bar_ext
  intro g h
  rw [evaluateBar_pair, pairClass, LinearMap.comp_apply, dbar_class, d_single, map_add, map_sub]
  simp only [lift_single_one]
  exact (congrFun hb (g, h)).symm

private theorem cohomologyClass_surj :
    Function.Surjective (groupCohomology.H2π (coeff R)).hom := by
  intro x
  induction x using groupCohomology.H2_induction_on
  exact ⟨_, rfl⟩

private noncomputable def uctMap :
    groupCohomology.H2 (coeff R) →ₗ[ℤ] (H (G X R) →ₗ[ℤ] KA R) :=
  linearDesc (groupCohomology.H2π (coeff R)).hom (cohomologyClass_surj R)
    (evaluateCycles R) (by
      intro c hc
      obtain ⟨b, hb⟩ := (groupCohomology.H2π_eq_zero_iff c).mp hc
      change evaluateCycles R c = 0
      apply LinearMap.ext
      intro x
      obtain ⟨z, rfl⟩ := homologyClass_surj x
      change evaluateBar R c (homologyToBar (homologyClass z)) = 0
      rw [homologyToBar_apply, coboundary_evaluateBar R c b hb, LinearMap.comp_apply, dbar_class,
        show d z.val = 0 from z.property, map_zero])

private theorem uctMap_class (c : groupCohomology.cocycles₂ (coeff R)) :
    uctMap R (groupCohomology.H2π (coeff R) c) = evaluateCycles R c :=
  linearDesc_apply _ _ _ _ c

private theorem uctMap_on_cycle (c : groupCohomology.cocycles₂ (coeff R)) (z : cycles (G X R)) :
    uctMap R (groupCohomology.H2π (coeff R) c) (homologyClass z) =
      Finsupp.lift (KA R) ℤ _ c.val z.val := by
  rw [uctMap_class]
  change evaluateBar R c (homologyToBar (homologyClass z)) = _
  rw [homologyToBar_apply, evaluateBar_class]

private theorem evaluateCycles_eq_zero (hR : R ≤ commutator (F X))
    (c : groupCohomology.cocycles₂ (coeff R)) (hc : evaluateCycles R c = 0) :
    groupCohomology.H2π (coeff R) c = 0 := by
  have hkill (t : KA R) : evaluateBar R c (fromKernel R t) = 0 := by
    obtain ⟨z, hz⟩ := fromKernel_cycleLift R hR t
    rw [← hz, ← homologyToBar_apply]
    exact LinearMap.congr_fun hc (homologyClass z)
  let f := evaluateBar R c
  let b (g : G X R) := -f (sectionCoordinate R g - pairClass 1 1)
  apply (groupCohomology.H2π_eq_zero_iff c).mpr
  refine ⟨b, ?_⟩
  funext p
  rcases p with ⟨g, h⟩
  change b h - b (g * h) + b g = c.val (g, h)
  have he := LinearMap.congr_fun (fromKernel_toKernel_formula R) (pairClass g h)
  change fromKernel R (toKernel R (pairClass g h)) =
      pairClass g h + coordinateCorrection R (dbar (pairClass g h)) at he
  have hz := congrArg f he
  rw [hkill, map_add] at hz
  rw [show c.val (g, h) = f (pairClass g h) from (evaluateBar_pair R c g h).symm]
  rw [pairClass, dbar_class, d_single, map_add, map_sub] at hz
  simp only [coordinateCorrection, lift_single_one] at hz
  rw [map_add, map_sub] at hz
  dsimp only [b]
  have hh := (eq_neg_of_add_eq_zero_left hz.symm)
  convert hh.symm using 1 <;> first | rfl | abel

private theorem uctMap_bijective (hR : R ≤ commutator (F X)) :
    Function.Bijective (uctMap R) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨c, rfl⟩ := cohomologyClass_surj R x
    change uctMap R (groupCohomology.H2π (coeff R) c) = 0 at hx
    rw [uctMap_class] at hx
    exact evaluateCycles_eq_zero R hR c hx
  · intro l
    let h := LinearEquiv.ofBijective (hopfMap R) (hopfMap_bijective R hR)
    let f := l.comp (h.symm.toLinearMap.comp (toKernel R))
    let c : groupCohomology.cocycles₂ (coeff R) :=
      ⟨fun p => f (pairClass p.1 p.2), (cocycle_iff R _).mpr (fun g j t => by
        simpa only [map_add] using congrArg f (bar_cocycle g j t))⟩
    refine ⟨groupCohomology.H2π (coeff R) c, ?_⟩
    rw [uctMap_class]
    have hf : evaluateBar R c = f := by
      apply bar_ext
      exact fun g j => evaluateBar_pair R c g j
    apply LinearMap.ext
    intro x
    change evaluateBar R c (homologyToBar x) = l x
    rw [hf]
    change l (h.symm (hopfMap R x)) = l x
    exact congrArg l (h.symm_apply_apply x)

private noncomputable def lifts : LiftCoordinates R where
  value := fun w => (freeBarLift R w).value
  onGenerators x := by rw [freeBarLift, FreeGroup.lift_apply_of]
  onProduct x y := by
    rw [map_mul, barGroup_mul_value, freeBarLift_base, freeBarLift_base]
    rfl

private theorem hopf_coordinates (hR : R ≤ commutator (F X)) (r : R) :
    ∃ z : cycles (G X R),
      barClass _ z.val = (lifts R).value r ∧
      hopfMap R (homologyClass z) = relatorClass R r := by
  obtain ⟨z, hz⟩ := fromKernel_cycleLift R hR (relatorClass R r)
  refine ⟨z, hz, ?_⟩
  rw [hopfMap_apply, hz, toKernel_fromKernel R hR]

private theorem extension_evaluation :
    uctMap R (groupCohomology.H2π (coeff R) (extensionCocycle R)) = hopfMap R := by
  rw [uctMap_class]
  rfl

end Cohomology

end OMA.S_mo_456997

open OMA.S_mo_456997 in
theorem OMA.solution : type_of% @OMA.S_mo_456997.main := by
  intro n k hn hk
  dsimp only
  let R := relators n k
  letI := kernelAddCommGroup R
  have hR : R ≤ commutator (F (Fin n)) := by
    rw [← Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.lowerCentralSeries_antitone _ hk
  let h := LinearEquiv.ofBijective (hopfMap R) (hopfMap_bijective R hR)
  let u := LinearEquiv.ofBijective (uctMap R) (uctMap_bijective R hR)
  refine ⟨lifts R, extensionCocycle R, h, u, ?_, ?_, ?_, ?_⟩
  · intro g j
    rfl
  · exact hopf_coordinates R hR
  · exact uctMap_on_cycle R
  · apply LinearMap.ext
    intro t
    change uctMap R (groupCohomology.H2π (coeff R) (extensionCocycle R)) (h.symm t) = t
    rw [extension_evaluation]
    exact h.apply_symm_apply t
