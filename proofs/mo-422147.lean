import OMAStatements.S_mo_422147

namespace ZetaCover

open RegularWreathProduct

variable {G : Type} [Group G] (H : Subgroup G)

noncomputable def rightRepresentative (g : G) : G :=
  (Quotient.mk (QuotientGroup.rightRel H) g).out

lemma rightRepresentative_mul (h : H) (g : G) :
    rightRepresentative H ((h : G) * g) = rightRepresentative H g := by
  unfold rightRepresentative
  congr 1
  apply Quotient.sound
  change (QuotientGroup.rightRel H) ((h : G) * g) g
  rw [QuotientGroup.rightRel_apply]
  simpa [mul_inv_rev, ← mul_assoc] using H.inv_mem h.property

noncomputable def address (g : G) : H :=
  ⟨g * (rightRepresentative H g)⁻¹,
    QuotientGroup.rightRel_apply.mp (Quotient.exact
      (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel H) g)))⟩

lemma address_mul (h : H) (g : G) :
    address H ((h : G) * g) = h * address H g := by
  apply Subtype.ext
  change (_ * g) * (rightRepresentative H (_ * g))⁻¹ = _ * (g * _)
  rw [rightRepresentative_mul H h, mul_assoc]

variable {E : Type} [Group E] (p : E →* H) (sectionMap : H → E)
  (hsection : ∀ h, p (sectionMap h) = h)

noncomputable def wreathLift : E →* RegularWreathProduct p.ker G where
  toFun x :=
    ⟨fun g =>
      ⟨(sectionMap (address H g))⁻¹ * x *
        sectionMap (address H ((↑(p x) : G)⁻¹ * g)), by
          rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hsection, hsection]
          have he := address_mul H (p x)⁻¹ g
          rw [Subgroup.coe_inv] at he
          rw [he]
          group⟩,
      p x⟩
  map_one' := by
    apply RegularWreathProduct.ext
    · funext g
      apply Subtype.ext
      change (sectionMap (address H g))⁻¹ * 1 *
        sectionMap (address H ((↑(p 1) : G)⁻¹ * g)) = 1
      simp
    · simp
  map_mul' x y := by
    apply RegularWreathProduct.ext
    · funext g
      apply Subtype.ext
      change (sectionMap (address H g))⁻¹ * (x * y) *
          sectionMap (address H ((↑(p (x * y)) : G)⁻¹ * g)) =
        ((sectionMap (address H g))⁻¹ * x *
          sectionMap (address H ((↑(p x) : G)⁻¹ * g))) *
        ((sectionMap (address H ((↑(p x) : G)⁻¹ * g)))⁻¹ * y *
          sectionMap (address H ((↑(p y) : G)⁻¹ * ((↑(p x) : G)⁻¹ * g))))
      simp only [map_mul, Subgroup.coe_mul, mul_inv_rev, mul_assoc]
      group
    · exact map_mul (H.subtype.comp p) x y

lemma wreathLift_injective : Function.Injective (wreathLift H p sectionMap hsection) := by
  intro x y h
  have hr : (↑(p x) : G) = ↑(p y) := congrArg RegularWreathProduct.right h
  have hl := congrArg (fun w : RegularWreathProduct p.ker G => (w.left 1 : E)) h
  change (sectionMap (address H 1))⁻¹ * x *
      sectionMap (address H ((↑(p x) : G)⁻¹ * 1)) =
    (sectionMap (address H 1))⁻¹ * y *
      sectionMap (address H ((↑(p y) : G)⁻¹ * 1)) at hl
  rw [hr] at hl
  exact mul_left_cancel (mul_right_cancel hl)

lemma solvable_kernel (hc : p.ker ≤ Subgroup.center E) :
    Group.IsSolvable (rightHom : RegularWreathProduct p.ker G →* G).ker := by
  apply Group.isSolvable_of_comm
  intro x y
  apply Subtype.ext
  have hx : (x : RegularWreathProduct p.ker G).right = 1 := x.property
  have hy : (y : RegularWreathProduct p.ker G).right = 1 := y.property
  change (x : RegularWreathProduct p.ker G) * y = y * x
  apply RegularWreathProduct.ext
  · funext g
    simp only [mul_left, hx, hy, inv_one, one_mul, Pi.mul_apply]
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp (hc ((y : RegularWreathProduct p.ker G).left g).property) _
  · simp [hx, hy]

end ZetaCover

open ZetaCover OMA.S_mo_422147

theorem OMA.solution : type_of% @OMA.S_mo_422147.main := by
  intro G _ _ H _ E _ _ p hp
  obtain ⟨sectionMap, hsection⟩ := hp.1.hasRightInverse
  refine ⟨RegularWreathProduct p.ker G, inferInstance, inferInstance, RegularWreathProduct.rightHom,
    wreathLift H p sectionMap hsection, ?_, solvable_kernel H p hp.2.1,
    wreathLift_injective H p sectionMap hsection⟩
  intro g
  exact ⟨⟨1, g⟩, rfl⟩
