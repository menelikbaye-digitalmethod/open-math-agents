import OMAStatements.S_mo_314606

namespace OMA.S_mo_314606

private abbrev Center (G : Type*) [Group G] := Subgroup.center G

section Baer

open scoped IsMulCommutative

variable {G : Type*} [Group G]


private theorem centralComm (c : Center G) (x : G) : Commute (c : G) x :=
  (Subgroup.mem_center_iff.mp c.property x).symm

variable (hc : ∀ x y : G, commutatorElement.bracket x y ∈ Subgroup.center G)

/-- The commutator with its centrality recorded. -/
private def pairing (x y : G) : Center G := ⟨commutatorElement.bracket x y, hc x y⟩

private theorem pair_swap (x y : G) : pairing hc y x = (pairing hc x y)⁻¹ :=
  Subtype.ext (commutatorElement_inv x y).symm

private theorem pair_mul_left (x y z : G) :
    pairing hc (x * y) z = pairing hc x z * pairing hc y z := by
  apply Subtype.ext
  change commutatorElement.bracket (x * y) z = commutatorElement.bracket x z * commutatorElement.bracket y z
  have hz : x * commutatorElement.bracket y z = commutatorElement.bracket y z * x :=
    (centralComm (pairing hc y z) x).symm.eq
  rw [commutatorElement_mul_left_eq_conj_mul, hz]
  simpa [mul_assoc, pairing] using (centralComm (pairing hc y z) (commutatorElement.bracket x z)).eq

private theorem pair_mul_right (x y z : G) :
    pairing hc x (y * z) = pairing hc x y * pairing hc x z := by
  rw [pair_swap hc (y * z) x, pair_mul_left,
    pair_swap hc x y, pair_swap hc x z, mul_inv_rev, inv_inv, inv_inv, mul_comm]

private theorem pair_central_left (c : Center G) (x : G) : pairing hc (c : G) x = 1 :=
  Subtype.ext (centralComm c x).commutator_eq

private theorem pair_central_right (x : G) (c : Center G) : pairing hc x (c : G) = 1 :=
  Subtype.ext (centralComm c x).symm.commutator_eq

include hc in
private theorem baer (hsq : Function.Bijective (fun c : Center G => c ^ 2)) : HasBaerLog G := by
  let square : Center G ≃* Center G := MulEquiv.ofBijective (powMonoidHom 2) hsq
  let t (x y : G) := square.symm (pairing hc y x)
  let sum (x y : G) := x * y * (t x y : G)
  have sum_central (x : G) (c : Center G) : sum x c = x * c := by
    simp [sum, t, pair_central_left]
  have pair_sum_left (x y z : G) :
      pairing hc (sum x y) z = pairing hc x z * pairing hc y z := by
    simp [sum, pair_mul_left, pair_central_left]
  have pair_sum_right (x y z : G) :
      pairing hc x (sum y z) = pairing hc x y * pairing hc x z := by
    simp [sum, pair_mul_right, pair_central_right]
  have sum_assoc (x y z : G) : sum (sum x y) z = sum x (sum y z) := by
    have ht₁ : t (sum x y) z = t x z * t y z := by simp [t, pair_sum_right]
    have ht₂ : t x (sum y z) = t x y * t x z := by simp [t, pair_sum_left]
    change x * y * (t x y : G) * z * ↑(t (sum x y) z) =
      x * (y * z * ↑(t y z)) * ↑(t x (sum y z))
    rw [ht₁, ht₂, (centralComm (t x y) z).right_comm (x * y)]
    simp only [mul_assoc, ← Subgroup.coe_mul]
    rw [mul_comm (t y z) (t x y * t x z), mul_assoc]
  have tsq (x y : G) : t y x ^ 2 = pairing hc x y := square.apply_symm_apply _
  have sum_comm (x y : G) : sum x y = sum y x := by
    have swap : x * y = y * x * (pairing hc x y : G) := by
      rw [(centralComm (pairing hc x y) (y * x)).symm.eq]
      change x * y = commutatorElement.bracket x y * (y * x)
      simp [commutatorElement_def, mul_assoc]
    have ht : t x y = (t y x)⁻¹ := by simp [t, pair_swap hc x y]
    change x * y * ↑(t x y) = y * x * ↑(t y x)
    rw [swap, ht, ← tsq x y, mul_assoc, ← Subgroup.coe_mul]
    simp [pow_two]
  have zero_sum (x : G) : sum 1 x = x := by
    have h : pairing hc x 1 = 1 := Subtype.ext (commutatorElement_one_right x)
    simp [sum, t, h]
  have neg_sum (x : G) : sum x⁻¹ x = 1 := by
    have h : pairing hc x x⁻¹ = 1 := Subtype.ext (Commute.refl x).inv_right.commutator_eq
    simp [sum, t, h]
  let lieRing : LieRing G :=
    { add := sum
      zero := 1
      neg := Inv.inv
      nsmul := @nsmulRec G ⟨1⟩ ⟨sum⟩
      zsmul := @zsmulRec G ⟨1⟩ ⟨sum⟩ ⟨Inv.inv⟩ (@nsmulRec G ⟨1⟩ ⟨sum⟩)
      add_assoc := sum_assoc
      add_comm := sum_comm
      zero_add := zero_sum
      add_zero := fun x => (sum_comm x 1).trans (zero_sum x)
      neg_add_cancel := neg_sum
      bracket := fun x y => (pairing hc x y : G)
      add_lie := fun x y z => (congrArg Subtype.val (pair_sum_left x y z)).trans
        (sum_central (pairing hc x z) (pairing hc y z)).symm
      lie_add := fun x y z => (congrArg Subtype.val (pair_sum_right x y z)).trans
        (sum_central (pairing hc x y) (pairing hc x z)).symm
      lie_self := commutatorElement_self
      leibniz_lie := fun x y z => by
        change (pairing hc x (pairing hc y z) : G) =
          sum (pairing hc (pairing hc x y) z) (pairing hc y (pairing hc x z))
        rw [pair_central_right, pair_central_left, pair_central_right]
        exact (zero_sum 1).symm }
  refine ⟨G, lieRing, Equiv.refl G, rfl, fun _ _ => rfl, ?_⟩
  intro x y c h
  have he : c = t y x := hsq.injective ((Subtype.ext h).trans (tsq x y).symm)
  have ht : t x y = c⁻¹ := by simp [he, t, pair_swap hc x y]
  change x * y = sum (sum x y) c
  rw [sum_central]
  simp [sum, ht, mul_assoc]

end Baer

section Automorphisms

open TrivSqZeroExt

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The shear in the infinitesimal coefficient, with inverse given by subtraction. -/
private def firstExp (D : Derivation k A A) : InfAut k A := by
  let f : DualNumber A ≃ₐ[k] DualNumber A :=
    { toFun := fun z => (z.fst, z.snd + D z.fst)
      invFun := fun z => (z.fst, z.snd - D z.fst)
      left_inv := fun z => TrivSqZeroExt.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun z => TrivSqZeroExt.ext rfl (sub_add_cancel _ _)
      map_mul' := fun x y => TrivSqZeroExt.ext rfl (by
        change x.fst * y.snd + x.snd * y.fst + D (x.fst * y.fst) =
          x.fst * (y.snd + D y.fst) + (x.snd + D x.fst) * y.fst
        rw [D.leibniz]
        simp only [smul_eq_mul]
        ring)
      map_add' := fun x y => TrivSqZeroExt.ext rfl (by
        change x.snd + y.snd + D (x.fst + y.fst) =
          (x.snd + D x.fst) + (y.snd + D y.fst)
        rw [map_add]
        abel)
      commutes' := fun r => TrivSqZeroExt.ext rfl (by
        simp [algebraMap_eq_inl', D.map_algebraMap]) }
  exact ⟨f, TrivSqZeroExt.ext rfl (by change 1 + D 0 = 1; simp), fun _ => rfl⟩

private def firstLog (f : InfAut k A) : Derivation k A A :=
  Derivation.mk'
    (((sndHom A A).restrictScalars k).comp
      (f.val.toLinearMap.comp (inlAlgHom k A A).toLinearMap)) (by
    intro x y
    change (f.val (inl (x * y))).snd =
      x * (f.val (inl y)).snd + y * (f.val (inl x)).snd
    rw [inl_mul, map_mul, DualNumber.snd_mul, f.property.2, f.property.2]
    simp [mul_comm])

private theorem firstLog_formula (f : InfAut k A) (z : DualNumber A) :
    (f.val z).snd = z.snd + firstLog f z.fst := by
  have h (a : A) : (f.val (inr a)).snd = a := by
    have ha : (inr a : DualNumber A) = inl a * DualNumber.eps := by
      apply TrivSqZeroExt.ext <;> simp
    rw [ha, map_mul, f.property.1, DualNumber.snd_mul, f.property.2]
    simp
  calc
    (f.val z).snd = (f.val (inl z.fst + inr z.snd)).snd :=
      congrArg (fun t => (f.val t).snd) z.inl_fst_add_inr_snd_eq.symm
    _ = _ := by rw [map_add, snd_add, h, add_comm]; rfl

private def infinitesimalExp : Derivation k A A ≃ InfAut k A where
  toFun := firstExp
  invFun := firstLog
  left_inv D := by
    ext a
    change 0 + D a = D a
    exact zero_add _
  right_inv f := by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro z
    exact TrivSqZeroExt.ext (f.property.2 z).symm (firstLog_formula f z).symm

private theorem infinitesimalExp_add (D E : Derivation k A A) :
    (infinitesimalExp (D + E)).val = (infinitesimalExp D).val * (infinitesimalExp E).val := by
  apply AlgEquiv.ext
  intro z
  refine TrivSqZeroExt.ext ?_ ?_
  · rfl
  change z.snd + (D z.fst + E z.fst) = (z.snd + E z.fst) + D z.fst
  abel

end Automorphisms

end OMA.S_mo_314606

open OMA.S_mo_314606 in
theorem OMA.solution : type_of% @OMA.S_mo_314606.main := by
  constructor
  · intro G _ hc hsq
    exact baer hc hsq
  · intro k A _ _ _
    exact ⟨infinitesimalExp, fun _ _ => rfl, infinitesimalExp_add⟩
